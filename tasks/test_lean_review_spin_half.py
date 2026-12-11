"""Regression cases for site profiles and the two formats returned by independent reviewers."""

import math
import unittest

from lean_review.checks import exact_cases
from lean_review.discrepancy import upstream_integer
from lean_review.pipeline import audit_fields
from lean_review.registry import settings
from registered import needs


class SpinHalfReviewTests(unittest.TestCase):
    def test_frozen_mutation_baselines_and_roundoff_bounds(self):
        def compare(a, b):
            outputs = [{"basis": ["0"], "matrix": [[v]]} for v in (a, b)]
            return upstream_integer(outputs, "0", "0", allow_roundoff=True)

        for approx, expected in ((1.9999999999999996, 2), (1.9999999999999991, 2),
                                 (0.9999999999999996, 1)):
            self.assertEqual(compare(approx, expected), (expected, False))
        large = 2 ** 53
        self.assertEqual(compare(large, float(large)), (large, True))
        for a, b in ((math.nextafter(1.9999999999999991, 0), 2), (3.25, 3),
                     (10**15 + 1, 10**15), (float(large + 1), large + 1),
                     (math.nextafter(10**6, 0), 10**6)):
            self.assertEqual(compare(a, b), (None, False))
        for invalid in (math.inf, math.nan, True):
            with self.assertRaises(ValueError):
                compare(invalid, 0)

    @needs("spin_half_nearest_neighbor")
    def test_exact_case_accepts_integer_matrix_parameters(self):
        params = {"J": [[1, 0, 0], [0, 0, 0], [0, 0, 0]], "b": [0, 0, 0]}
        case = {
            "kind": "exact",
            "line": 2,
            "input": {"n": 2, "boundary": "periodic", "parameters": params},
            "basis": ["00", "01", "10", "11"],
            "select": ["11", "00"],
            "expected": 2,
        }
        source, evidence = exact_cases("spin_half_nearest_neighbor", [case])
        self.assertIn("J := !![1, 0, 0; 0, 0, 0; 0, 0, 0]", source[0])
        self.assertEqual(evidence[0]["expected"], 2)
        params["J"][0][0] = 1.5
        self.assertEqual(exact_cases("spin_half_nearest_neighbor", [case]), ([], []))

    @needs("xxz")
    def test_exact_xxz_case_requires_a_complete_integral_profile(self):
        case = {
            "kind": "exact",
            "line": 50,
            "basis": ["00", "01", "10", "11"],
            "select": ["01"],
            "expected": [0, -2, 4, 0],
            "input": {
                "n": 2,
                "boundary": "periodic",
                "parameters": {"Delta": 1, "h": [0, 0]},
            },
        }

        def render(field):
            req = {**case["input"], "parameters": {"Delta": 1, "h": field}}
            return exact_cases("xxz", [{**case, "input": req}], entry="XXZ.periodic")

        _, cells = render([0, 0])
        self.assertEqual(
            [(cell["row"], cell["expected"]) for cell in cells],
            list(zip(case["basis"], case["expected"], strict=True)),
        )
        self.assertEqual(render([0.0, 0]), ([], []))
        with self.assertRaises(ValueError):
            render([0])

    @needs("xx_dzyaloshinskii_moriya")
    def test_dm_review_proves_the_ring_size_and_states_a_nonreal_amplitude(self):
        name = "xx_dzyaloshinskii_moriya"
        req = {"boundary": "periodic", "n": 3, "parameters": {"D": 1}}
        case = {
            "kind": "exact", "line": 42, "input": req,
            "basis": ["010", "100"], "select": ["010", "100"], "expected": [2, 2],
        }  # fmt: skip
        statements, rows = exact_cases(name, [case])
        # The smallest ring has two sites, so the check file proves each size itself.
        self.assertIn("hamiltonian 3 (by allowed_size)", statements[0])
        self.assertIn("(2 : ℂ) + (2 : ℂ) * Complex.I", statements[0])
        self.assertEqual(rows[0]["expected"], [2, 2])
        with self.assertRaisesRegex(ValueError, "at least two"):
            settings(name).parameters({**req, "n": 1})

    @needs("xyz_longitudinal_field")
    def test_xyz_parameters_preserve_coupling_order(self):
        params = settings("xyz_longitudinal_field").parameters(
            {
                "n": 1,
                "boundary": "periodic",
                "parameters": {"h_z": -3, "J_z": 7, "J_y": 2, "J_x": -4},
            }
        )
        self.assertIn("⟨-4, 2, 7, -3⟩", params)

    def test_audit_list_keeps_extra_findings_and_rejects_duplicate_ids(self):
        extra = {"id": "helper_domain", "status": "extension"}
        data = {"checks": [{"id": "sizes", "status": "match"}, extra]}
        self.assertEqual(audit_fields(data)["checks"]["helper_domain"], extra)
        self.assertIsInstance(data["checks"], list)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            audit_fields({"checks": [extra, extra]})
