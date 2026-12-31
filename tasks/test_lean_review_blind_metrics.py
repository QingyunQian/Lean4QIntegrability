"""Host observations must never alter the sandbox or decide mathematical acceptance."""

import json
import subprocess
from unittest import TestCase
from unittest.mock import patch

from lean_review import blind_metrics as metrics
from model_review import runner


class MetricsTests(TestCase):
    def test_only_host_wrapped_numerical_sources_receive_more_cpu_and_wall_time(self):
        source = runner.NumericalProgram("program", metrics.Observation)
        plain = json.loads(json.dumps(source))
        self.assertEqual(plain, "program")
        for code, cpu, wall in ((source, "30:40", 90), (plain, "8:10", 45)):
            with (
                patch.object(metrics, "sample"),
                patch.object(metrics, "inspect_exit"),
                patch.object(metrics, "docker") as clean,
                patch.object(
                    subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "{}", "")
                ) as run,
            ):
                runner.execute(code, {"cpu": "30:40", "numerical": True})
            cmd = run.call_args.args[0]
            self.assertIn("cpu=" + cpu, cmd)
            self.assertEqual(run.call_args.kwargs["timeout"], wall)
            self.assertEqual(clean.call_count, int(code is source))
            for flag in (
                "--cpus=1",
                "--memory=192m",
                "--network=none",
                "--read-only",
                "--cap-drop=ALL",
                "--security-opt=no-new-privileges",
                "--pids-limit=24",
                "--user=65534:65534",
                runner.IMAGE,
            ):
                self.assertIn(flag, cmd)

    def test_platform_from_container_and_exit_status_is_not_a_diagnosis(self):
        for oom, exit_code, expected in (
            (True, 137, "docker-oom"),
            (False, 137, "nonzero-unknown"),
            (False, 152, "nonzero-unknown"),
            (False, 0, "completed"),
        ):
            state = {
                "State": {"ExitCode": exit_code, "OOMKilled": oom},
                "ImageManifestDescriptor": {
                    "platform": {"os": "linux", "architecture": "amd64"},
                    "digest": "test-manifest",
                },
            }
            obs = metrics.Observation()
            with patch.object(metrics, "docker", return_value=json.dumps([state])):
                metrics.inspect_exit("container", obs.data)
            self.assertEqual(obs.data["platform"], "linux/amd64")
            self.assertEqual(obs.data["manifest"], "test-manifest")
            self.assertEqual(obs.data["termination"], expected)

    def test_monitor_reports_counters_separately(self):
        class Stop:
            n = 0

            def wait(self, _):
                self.n += 1
                return self.n > 2

        obs = metrics.Observation()
        points = [
            {"cpu_stats": {"cpu_usage": {"total_usage": 17}}, "memory_stats": {"usage": 20}},
            {
                "cpu_stats": {"cpu_usage": {"total_usage": 22}},
                "memory_stats": {"usage": 12, "max_usage": 74},
            },
        ]
        with (
            patch.object(metrics, "engine_socket", return_value="local"),
            patch.object(metrics, "stats", side_effect=points),
        ):
            metrics.sample("example", obs.data, Stop())
        self.assertEqual(obs.data["cpu_ns_observed"], 22)
        self.assertEqual(obs.data["memory_sample_max_bytes"], 20)
        self.assertEqual(obs.data["memory_peak_bytes"], 74)

    def test_no_socket_or_inspect_never_infers_usage(self):
        obs = metrics.Observation()
        with (
            patch.object(metrics, "engine_socket", return_value=None),
            patch.object(metrics, "stats") as stats,
        ):
            metrics.sample("example", obs.data, None)
        stats.assert_not_called()
        self.assertIsNone(obs.data["memory_peak_bytes"])
        self.assertIsNone(obs.data["cpu_ns_observed"])

    def test_sandbox_unchanged_and_observed_container_removed_on_failure(self):
        for exit_code in (0, 1, 125, 137):
            obs = metrics.Observation()
            result = subprocess.CompletedProcess([], exit_code, "{}", "private")
            with (
                patch.object(metrics, "sample"),
                patch.object(metrics, "inspect_exit", side_effect=OSError),
                patch.object(metrics, "docker") as clean,
                patch.object(subprocess, "run", return_value=result) as run,
            ):
                if exit_code:
                    with self.assertRaises(ValueError) as error:
                        runner.execute("program", {"secret": 1}, observer=obs)
                    self.assertEqual(
                        isinstance(error.exception, runner.ResourceLimit), exit_code == 137
                    )
                else:
                    self.assertEqual(runner.execute("program", {"secret": 1}, observer=obs), {})
                cmd = run.call_args.args[0]
                self.assertNotIn("--rm", cmd)
                for flag in [
                    "--read-only",
                    "--network=none",
                    "--cap-drop=ALL",
                    "--security-opt=no-new-privileges",
                    "--user=65534:65534",
                    "--cpus=1",
                    "--memory=192m",
                    "--pids-limit=24",
                    "cpu=8:10",
                    runner.IMAGE,
                ]:
                    self.assertIn(flag, cmd)
                self.assertEqual(run.call_args.kwargs["timeout"], 45)
                clean.assert_called_once_with("rm", "-f", cmd[cmd.index("--name") + 1])
                self.assertNotIn("private", str(obs.data))
                self.assertNotIn("secret", str(obs.data))

    def test_wall_timeout_is_reported_and_cleaned_up(self):
        obs = metrics.Observation()
        state = {
            "State": {"ExitCode": 137, "OOMKilled": False},
            "ImageManifestDescriptor": {"platform": {"os": "linux", "architecture": "arm64"}},
        }
        with (
            patch.object(metrics, "sample"),
            patch.object(metrics, "docker", side_effect=["", json.dumps([state]), ""]) as docker,
            patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("docker", 45)),
            self.assertRaises(runner.ResourceLimit),
        ):
            runner.execute("program", {}, observer=obs)
        self.assertEqual(obs.data["termination"], "wall-timeout")
        self.assertEqual(obs.data["platform"], "linux/arm64")
        self.assertEqual([c.args[0] for c in docker.call_args_list], ["kill", "inspect", "rm"])
        self.assertEqual(len({c.args[-1] for c in docker.call_args_list}), 1)

    def test_running_container_has_no_final_exit_or_oom_status(self):
        obs = metrics.Observation()
        state = {
            "State": {"Running": True, "Status": "running", "ExitCode": 0, "OOMKilled": False},
            "ImageManifestDescriptor": {"digest": "test-manifest"},
        }
        with (
            patch.object(metrics, "sample"),
            patch.object(
                metrics, "docker", side_effect=[OSError(), json.dumps([state]), ""]
            ) as docker,
            patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("docker", 45)),
            self.assertRaises(runner.ResourceLimit),
        ):
            runner.execute("program", {}, observer=obs)
        self.assertEqual(obs.data["termination"], "wall-timeout")
        self.assertIsNone(obs.data["exit"])
        self.assertIsNone(obs.data["oom_killed"])
        self.assertEqual(obs.data["manifest"], "test-manifest")
        self.assertEqual(docker.call_args.args[:2], ("rm", "-f"))

    def test_failed_cleanup_is_not_a_repairable_error(self):
        with (
            patch.object(metrics, "sample"),
            patch.object(
                metrics, "docker", side_effect=[OSError(), OSError(), OSError("cleanup failed")]
            ),
            patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("docker", 45)),
            self.assertRaisesRegex(OSError, "cleanup failed"),
        ):
            runner.execute("program", {}, observer=metrics.Observation())

    def test_unobserved_timeout_still_removes_container(self):
        with (
            patch.object(
                subprocess, "run", side_effect=[subprocess.TimeoutExpired("docker", 45), None]
            ) as run,
            self.assertRaises(runner.ResourceLimit),
        ):
            runner.execute("program", {})
        self.assertIn("--rm", run.call_args_list[0].args[0])
        self.assertEqual(run.call_args_list[-1].args[0][:3], ["docker", "rm", "-f"])
