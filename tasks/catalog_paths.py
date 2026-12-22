"""Paths shared by the Markdown catalog, its Lean mappings and review tools."""

import re
import tomllib

# `lake build` compiles this module, every module under GENERATED and under PROOFS,
# which lakefile.toml lists through globs, and whatever those import. Nothing else.
ROOT_MODULE = "Lean4QIntegrability"
GENERATED = "Lean4QIntegrability/Tasks"
PROOFS = "Lean4QIntegrability/Results"
# One file per verification target, named after it, so that two submissions never
# edit the same file.
TARGETS = "verifier/targets"
# All that such a file may say of a generated target, whose proposition and module the
# generator states. verifier/check.py keeps its own copy: it imports nothing from here.
REGISTERED_FIELDS = ("proof", "proof_module")
# The single table that held every target. tasks/lean_review/impact.py still opens
# it, and a signed Lean review binds that file, so the table stays and stays empty.
RETIRED_TARGETS = "verifier/targets.toml"
IMPORT = re.compile(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)\s*$")


def english_path(path):
    if path.name.endswith(".zh.md"):
        return path.with_name(path.name.removesuffix(".zh.md") + ".md")
    return path


def specification(path):
    """The English page is the mathematical input for either member of a pair."""
    return english_path(path)


# A specification directory also holds its contribution guide and the overview
# that tasks/status.py generates.  Neither is a specification.
GUIDE = "README.md"
INDEX = "INDEX.md"
# The directories that hold a generated overview: the two kinds of specification
# and the literature library.
OVERVIEWS = ("models", "criteria", "references")


def overview_paths(root):
    return {root / "catalog" / kind / INDEX for kind in OVERVIEWS}


def is_spec(path):
    return english_path(path).name not in (GUIDE, INDEX)


def specs(folder):
    defaults = {specification(path) for path in folder.glob("*.md")}
    return sorted(path for path in defaults if is_spec(path))


def mappings(folder):
    return sorted(
        path for path in folder.glob("*.toml") if not path.name.endswith(".i18n.toml")
    )


def system_type(mapping, where):
    """The Lean family constructor shared by all boundaries of one registration."""
    system = mapping.get("system", "ChainFamily")
    if system not in ("ChainFamily", "PhysicalChainFamily"):
        raise ValueError(
            f"{where} 的 `system` 须为 `ChainFamily` 或 `PhysicalChainFamily`，"
            "省略时采用 `ChainFamily`。"
        )
    if system == "PhysicalChainFamily" and mapping.get("sizes"):
        raise ValueError(
            f"{where} 的 `[sizes]` 需要 `Model.restrictSizes`，"
            "它目前只接受 `ChainFamily`，不能用于 `PhysicalChainFamily`。"
        )
    return system


def check_systems(boundary, *entries):
    """Reject incompatible Lean declarations before building a proposition."""
    known = [
        (entry["id"], system_type(entry, entry["id"]))
        for entry in entries if entry is not None and boundary in entry["boundaries"]
    ]
    if len({system for _, system in known}) > 1:
        types = ", ".join(f"{key} ({system} .{boundary})" for key, system in known)
        raise ValueError(f"incompatible Lean systems: {types}")


def declarations(mapping, where):
    """The Lean declaration of each boundary that a model or criterion mapping covers.

    A model and a criterion are formalized one boundary at a time.  The mapping
    therefore holds a `[boundaries]` table from boundary ID to Lean declaration,
    and a boundary without a row is not formalized yet.
    """
    row = '每行写成 `边界 ID = "Lean 声明"`'
    if "declaration" in mapping or "boundary" in mapping:
        raise ValueError(
            f"{where} 仍在使用 `declaration` 或 `boundary`。请改写成 `[boundaries]` 表，{row}。"
        )
    table = mapping.get("boundaries")
    if (
        not isinstance(table, dict)
        or not table
        or not all(isinstance(value, str) and value for value in table.values())
    ):
        raise ValueError(f"{where} 需要 `[boundaries]` 表，{row}，至少一行。")
    return dict(table)


# The Core module of `Model.restrictSizes`. A proposition on a subdomain that admits
# some chain lengths only is stated on the model restricted to those sizes.
SIZE_RESTRICTION = "Lean4QIntegrability.Core.Catalog.SizeRestriction"
RESTRICT = "Model.restrictSizes"


def size_sets(mapping, where):
    """The Lean size set of each subdomain that admits some chain lengths only.

    The mapping of a model holds a `[sizes]` table from subdomain ID to a declaration
    of type `Set ℕ`. The subdomain then reads the chain family of every boundary at
    those of its sizes that lie in the set. A subdomain without a row reads every
    size of the model.
    """
    table = mapping.get("sizes", {})
    row = '每行写成 `子域 ID = "Lean 声明"`，声明的类型是 `Set ℕ`'
    if not isinstance(table, dict) or not all(
        isinstance(value, str) and value for value in table.values()
    ):
        raise ValueError(f"{where} 的 `[sizes]` 表{row}。")
    extra = sorted(set(table) - set(mapping.get("conditions", {})))
    if extra:
        raise ValueError(
            f"{where} 的 `[sizes]` 表为 {'、'.join(f'`{key}`' for key in extra)} 登记了"
            "尺寸集合，而 `[conditions]` 表中没有这个子域的谓词。尺寸集合属于一个"
            "登记了谓词的子域。"
        )
    return dict(table)


def whole_subdomain(mapping, where):
    """The subdomain that a model registers as holding at every parameter, or None.

    The mapping of a model may name it as `whole = "subdomain ID"`. A relation on that
    subdomain then reaches every other subdomain of the model without a registered
    specialization. The claim is a verification target of its own, so it counts
    as evidence only once the verifier has accepted it.
    """
    key = mapping.get("whole")
    if key is None:
        return None
    if not isinstance(key, str) or key not in mapping.get("conditions", {}):
        raise ValueError(
            f"{where} 的 `whole` 须写成 `[conditions]` 表中的一个子域 ID，"
            "即在每组参数下都成立的那个子域。"
        )
    return key


def model_term(declaration, sizes=None):
    """The model that a proposition about one subdomain is stated on.

    `declaration` is the model on one boundary and `sizes` the size set of the
    subdomain, if it has one.
    """
    return declaration if sizes is None else f"({RESTRICT} {declaration} {sizes})"


def lean_file(root, module):
    return root.joinpath(*module.split(".")).with_suffix(".lean")


def imports(source):
    """The modules that a Lean source imports.

    The import lines open a file. Only `module`, blank lines and comments can stand
    before or between them.
    """
    found, comment = [], False
    for line in source.splitlines():
        text = line.strip()
        if comment or text.startswith("/-"):
            comment = "-/" not in text
        elif match := IMPORT.fullmatch(text):
            found.append(match[1])
        elif text and text != "module" and not text.startswith("--"):
            break
    return found


def generated_modules(root):
    """The modules of the generated propositions.  The root module imports none of them."""
    return [
        ".".join(path.relative_to(root).with_suffix("").parts)
        for path in sorted((root / GENERATED).rglob("*.lean"))
    ]


def proof_modules(root):
    """The modules under Results/.  The root module imports none of them."""
    return [
        ".".join(path.relative_to(root).with_suffix("").parts)
        for path in sorted((root / PROOFS).rglob("*.lean"))
    ]


def proof_targets(root):
    """{target: its registration} for every file of verifier/targets/."""
    retired = root / RETIRED_TARGETS
    if retired.exists() and tomllib.loads(retired.read_text(encoding="utf-8")):
        raise ValueError(
            f"{RETIRED_TARGETS} is no longer read: move each target to {TARGETS}/<target>.toml"
        )
    return {
        path.stem: tomllib.loads(path.read_text(encoding="utf-8"))
        for path in sorted((root / TARGETS).glob("*.toml"))
    }


def selected_proof(registration, generated):
    """Proof fields in verifier form. Hand-written terms take precedence.

    A corollary can have an origin even when it has no composed proof.
    Only a selected composition supplies proof dependencies.
    """
    if "proof" in registration:
        return {
            "proof": registration["proof"],
            "proof_module": registration.get("proof_module"),
        }
    if "proof" in generated:
        return {
            "proof": generated["proof"],
            "proof_module": generated.get("proof_modules"),
            "derived": generated.get("derived"),
        }
    return {}


def built_modules(root):
    """Every module of this library that `lake build` compiles.

    They are the root module, the generated propositions, the proofs, and what
    those import, directly or through others.
    """
    found, pending = set(), [ROOT_MODULE, *generated_modules(root), *proof_modules(root)]
    while pending:
        module = pending.pop()
        path = lean_file(root, module)
        # A module of another library has no source here and imports none of ours.
        if module in found or not path.is_file():
            continue
        found.add(module)
        pending.extend(imports(path.read_text(encoding="utf-8")))
    return found


def unbuilt(root, mapping):
    """Why `lake build` does not compile the module of a mapping, or None when it does.

    A module that neither the root module nor a generated proposition imports,
    directly or through other modules, is never compiled, and the build then
    passes without having read it.
    """
    module = mapping.get("module")
    if not isinstance(module, str):
        return None
    if not lean_file(root, module).is_file():
        return f"`module` 指向的 `{module}` 没有源文件 `{module.replace('.', '/')}.lean`。"
    if module in built_modules(root):
        return None
    return (
        f"`{module}` 没有被根模块 `{ROOT_MODULE}.lean` 直接或间接导入，`lake build` "
        f"不会编译它。请在 `{ROOT_MODULE}.lean` 中加一行 `public import {module}`。"
    )
