#!/usr/bin/env python3
"""Inspect, draft, or verify registered Lean deliveries.

TASKS.md registers tasks and numerical slices; the G6 manifest registers leaf boxes.
A check accepts a registered closed or conditional type by kernel definitional
equality and audits the declaration's transitive axioms. Existing C entries
may register an axioms-only check.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from g6.batch_manifest import BATCH_DIRECTORY, BATCH_PREFIX, batch_base, read_batch
from g6.shard_manifest import LEAF_DIRECTORY, POTENTIALS, ROOT_NAMES, SHARD_TASKS, UnretainedShardError, shard_by_id

ROOT = Path(__file__).resolve().parents[1]
TASK_ROW = re.compile(r"^\|\s*(?P<task>(?:G[0-6]|C)-[A-Z0-9-]+)\s*\|")
SLICE_ROW = re.compile(
    r"^\|\s*`(?P<task>G[0-6]-[A-Z0-9-]+) · (?P<scope>[^`]+)`\s*\|"
    r"\s*\[`(?P<slice>[A-Za-z][A-Za-z0-9_]*)`\]\([^)]+\)\s*\|"
    r"\s*(?P<dependencies>[^|]+?)\s*\|"
)
MARKER = re.compile(r"<!--\s*verify-task\s*:\s*(\{.*?\})\s*-->")
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
G6_SOURCE_DIRECTORIES = (
    BATCH_DIRECTORY,
    LEAF_DIRECTORY,
    "FivePointEnergy/Tasks/G6/PairBatches/",
)
LEAN_IMPORT = re.compile(
    rf"(?m)^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+({LEAN_NAME.pattern})"
)


class RegistryError(ValueError):
    """The task registration cannot be used."""


@dataclass(frozen=True)
class Check:
    module: str
    declaration: str
    type_modules: tuple[str, ...]
    types: tuple[str, ...]
    conditional_types: tuple[str, ...]
    universes: tuple[str, ...] = ()

    def signatures(self) -> list[tuple[str, str]]:
        return [("closed", t) for t in self.types] + [
            ("conditional", t) for t in self.conditional_types
        ]


@dataclass(frozen=True)
class Slice:
    scope: str
    dependencies: str
    check: Check


def name(value: object, field: str) -> str:
    if not isinstance(value, str) or not LEAN_NAME.fullmatch(value):
        raise RegistryError(f"{field} must be a qualified Lean name")
    return value


def nonempty_list(value: object, field: str) -> list:
    if not isinstance(value, list) or not value:
        raise RegistryError(f"{field} must be a nonempty JSON array")
    return value


def read_types(data: dict, field: str) -> tuple[str, ...]:
    if field not in data:
        return ()
    types = nonempty_list(data[field], field)
    for expected in types:
        if not isinstance(expected, str) or not expected.strip() or "\r" in expected or "\n" in expected:
            raise RegistryError("each expected type must be a nonempty, single-line Lean expression")
    return tuple(types)


def task_module(task: str) -> str:
    prefix = task.split("-", 1)[0]
    group = prefix if prefix.startswith("G") else "Shared"
    return f"FivePointEnergy.Tasks.{group}.Task_{task.replace('-', '_')}"


def decode_check(task: str, data: dict) -> Check:
    extra = data.keys() - {
        "module", "declaration", "type_module", "type_modules", "types", "conditional_types", "universes"
    }
    if extra:
        raise RegistryError(f"unknown verification fields: {', '.join(sorted(extra))}")
    prefix = task.split("-", 1)[0]
    module = name(data.get("module", task_module(task)), "module")
    declaration = name(data.get("declaration", f"{module}.proof"), "declaration")

    if "type_modules" in data:
        if "type_module" in data:
            raise RegistryError("use either type_module or type_modules")
        type_modules = nonempty_list(data["type_modules"], "type_modules")
    elif "type_module" in data:
        type_modules = [data["type_module"]]
    elif prefix.startswith("G"):
        type_modules = [f"FivePointEnergy.TaskStatements.{prefix}"]
    else:
        type_modules = []

    types = read_types(data, "types")
    conditional_types = read_types(data, "conditional_types")
    if not (types or conditional_types) and prefix != "C":
        raise RegistryError("types or conditional_types is required for this task")
    if set(types) & set(conditional_types):
        raise RegistryError("a signature must have exactly one classification")
    universes = ()
    if "universes" in data:
        universe_list = nonempty_list(data["universes"], "universes")
        universes = tuple(name(u, "universe") for u in universe_list)
        if any("." in u for u in universes) or len(set(universes)) != len(universes):
            raise RegistryError("universes must contain distinct, unqualified Lean names")
    return Check(
        module, declaration, tuple(name(m, "type module") for m in type_modules),
        types, conditional_types, universes,
    )


def read_checks(registry: Path, task: str) -> list[Check]:
    matches = []
    for line_num, line in enumerate(registry.read_text(encoding="utf-8-sig").splitlines(), 1):
        row = TASK_ROW.match(line)
        if row and row["task"] == task:
            matches.append((line_num, line))
    if not matches:
        raise RegistryError(f"unknown task {task}")
    if len(matches) != 1:
        raise RegistryError(f"multiple rows for {task}")
    line_num, line = matches[0]
    matches = MARKER.findall(line)
    if len(matches) != 1:
        raise RegistryError(f"{registry.name}:{line_num} must contain one verify-task comment")
    try:
        data = json.loads(matches[0])
    except json.JSONDecodeError as error:
        raise RegistryError(f"{registry.name}:{line_num} contains invalid verification JSON: {error}") from error
    if "checks" not in data:
        return [decode_check(task, data)]

    defaults = dict(data)
    checks = nonempty_list(defaults.pop("checks"), "checks")
    if not all(isinstance(check, dict) for check in checks):
        raise RegistryError("each check must be a JSON object")
    return [decode_check(task, defaults | check) for check in checks]


def read_slice(registry: Path, task: str, key: str) -> Slice:
    rows = (SLICE_ROW.match(line) for line in registry.read_text(encoding="utf-8-sig").splitlines())
    matches = [row for row in rows if row and row["task"] == task and row["slice"] == key]
    if len(matches) != 1:
        problem = "not registered" if not matches else "registered more than once"
        raise RegistryError(f"slice {key!r} is {problem} for {task}")
    row = matches[0]
    group = task.split("-", 1)[0]
    module = f"{task_module(task)}.{key}"
    spec = f"FivePointEnergy.TaskStatements.Numerics.{group}"
    dependencies, separator, tail = row["dependencies"].partition("<!-- conditional-slice -->")
    if tail.strip():
        raise RegistryError(f"unexpected text after the conditional marker for {task} / {key}")
    classification = "conditional_types" if separator else "types"
    check = decode_check(task, {"module": module, "type_module": spec, classification: [f"{spec}.{key}"]})
    return Slice(row["scope"], dependencies.strip(), check)


def read_g6_shard(key: str) -> dict:
    try:
        return shard_by_id(key)
    except ValueError as error:
        raise RegistryError(str(error)) from error


def g6_shard_checks(task: str, key: str) -> list[Check]:
    shard = read_g6_shard(key)
    if task != shard["task_id"]:
        raise RegistryError(f"shard {key!r} belongs to {shard['task_id']}, not {task}")
    return [
        decode_check(task, {
            "module": shard["delivery_module"],
            "declaration": shard[decl],
            "types": [shard[statement]],
        })
        for decl, statement in (
            ("decode_declaration", "lean_root"),
            ("replay_declaration", "replay_type"),
            ("acceptance_declaration", "acceptance_type"),
        )
    ]


def g6_batch_checks(task: str, key: str) -> list[Check]:
    try:
        potential, root, _, paths, _ = read_batch(ROOT, key)
    except ValueError as error:
        raise RegistryError(str(error)) from error
    owner = POTENTIALS[potential][0]
    if task != owner:
        raise RegistryError(f"batch {key!r} belongs to {owner}, not {task}")
    module = batch_base(ROOT, key).relative_to(ROOT).as_posix().replace("/", ".")
    path_list = ", ".join("[" + ", ".join(path) + "]" for path in paths)
    expected = (f"FivePointEnergy.Tasks.G6.BatchComparison .{potential} "
                f"FivePointEnergy.G6.{ROOT_NAMES[root]} [{path_list}]")
    return [decode_check(task, {
        "module": module, "declaration": f"{module}.proof",
        "type_module": "FivePointEnergy.Tasks.G6.Batch", "types": [expected],
    })]


def g6_slice_checks(task: str, key: str) -> list[Check]:
    return g6_batch_checks(task, key) if key.startswith(BATCH_PREFIX) else g6_shard_checks(task, key)


LEAN_CHECKER = """\
open Lean Elab Command

namespace FivePointEnergyTaskAudit

private def matchesType (env : Environment) (actual : ConstantInfo) (expect : DefinitionVal) : Bool :=
  if actual.levelParams.length == expect.levelParams.length then
    let expectedType := expect.value.instantiateLevelParams
      expect.levelParams (actual.levelParams.map Level.param)
    Kernel.isDefEqGuarded env {} actual.type expectedType
  else
    false

private def verifyType (decl : Name) (closed conditional : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let some actual := env.find? decl
    | throwError m!"Delivery declaration '{decl}' is missing."
  let closedTypes ← closed.mapM getConstInfoDefn
  let conditionalTypes ← conditional.mapM getConstInfoDefn
  match closedTypes.find? (matchesType env actual), conditionalTypes.find? (matchesType env actual) with
  | some _, some _ => throwError m!"The type of '{decl}' matches both registry classifications."
  | some matched, none => logInfo m!"Verified closed type of '{decl}': {matched.value}"
  | none, some matched => logInfo m!"Verified conditional type of '{decl}': {matched.value}"
  | none, none =>
    let options := MessageData.joinSep ((closedTypes ++ conditionalTypes).map (fun d => m!"{d.value}")) (m!"\\n")
    throwError m!"Wrong type for '{decl}'.\\nActual: {actual.type}\\nExpected one of:\\n{options}"
"""


def required_modules(checks: list[Check]) -> list[str]:
    modules = ["Verification.AxiomAudit"]
    for check in checks:
        modules.extend(check.type_modules)
        modules.append(check.module)
    return list(dict.fromkeys(modules))


def universe_suffix(check: Check) -> str:
    return ".{" + ", ".join(check.universes) + "}" if check.universes else ""


def lean_source(checks: list[Check]) -> str:
    lines = [f"import {module}" for module in required_modules(checks)]
    lines += ["", "set_option autoImplicit false", "noncomputable section", "", LEAN_CHECKER]
    for index, check in enumerate(checks):
        signatures = check.signatures()
        if not signatures:
            lines.append(f"#audit_axioms {check.declaration}")
            continue
        type_names: dict[str, list[str]] = {"closed": [], "conditional": []}
        for alt, (kind, type_expr) in enumerate(signatures):
            type_name = f"expected_{index}_{alt}"
            lines.append(f"def {type_name}{universe_suffix(check)} : Sort _ := ({type_expr})")
            type_names[kind].append(f"``{type_name}")
        closed = ", ".join(type_names["closed"])
        conditional = ", ".join(type_names["conditional"])
        lines += [
            "run_cmd do",
            f"  verifyType `{check.declaration} [{closed}] [{conditional}]",
            f"  elabCommand (← `(command| #audit_axioms {check.declaration}))",
            "",
        ]
    lines.append("end FivePointEnergyTaskAudit")
    return "\n".join(lines) + "\n"


def slice_statement_source(check: Check) -> str:
    lines = [f"import {module}" for module in required_modules([check])]
    statement = f"{check.module}.Statement"
    _, expected = check.signatures()[0]
    lines += [
        "",
        f"example : {statement} = {expected} := rfl",
        f"#audit_axioms {statement} {expected}",
    ]
    return "\n".join(lines) + "\n"


def delivery_source(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def affected_g6_sources(paths: set[str]) -> set[str]:
    """Find batch and individual leaf consumers of changed G6 proof modules."""
    affected = {path for path in paths if path.startswith(G6_SOURCE_DIRECTORIES) and path.endswith(".lean")}
    if not affected:
        return set()
    consumers: dict[str, set[str]] = {}
    for directory in G6_SOURCE_DIRECTORIES:
        for source in (ROOT / directory).rglob("*.lean"):
            path = source.relative_to(ROOT).as_posix()
            for module in LEAN_IMPORT.findall(source.read_text(encoding="utf-8-sig")):
                dependency = delivery_source(module).as_posix()
                consumers.setdefault(dependency, set()).add(path)
    pending = list(affected)
    while pending:
        dependency = pending.pop()
        new = consumers.get(dependency, set()) - affected
        pending.extend(new)
        affected.update(new)
    return affected


def changed_deliveries(registry: Path, paths: list[str]) -> tuple[list[tuple[str, str | None]], list[str]]:
    """Select registered proofs and changed support modules from git's paths."""
    lines = registry.read_text(encoding="utf-8-sig").splitlines()
    whole = {
        delivery_source(task_module(row["task"])).as_posix().removesuffix(".lean"): row["task"]
        for line in lines if (row := TASK_ROW.match(line)) and row["task"].startswith("G")
    }
    slices = {
        delivery_source(f"{task_module(row['task'])}.{row['slice']}").as_posix().removesuffix(".lean"):
        (row["task"], row["slice"])
        for line in lines if (row := SLICE_ROW.match(line))
    }
    # Sibling support files such as Task_G4_5_Data share the whole proof's
    # prefix. Prefer the longest match (e.g. Task_G0_N_A over Task_G0_N).
    sibling_owners = sorted(
        (stem for stem, task in whole.items() if not task.startswith("G6-")),
        key=len, reverse=True,
    )
    selected: dict[tuple[str, str | None], None] = {}
    support: list[str] = []
    changes = set(paths)
    for path in sorted(changes | affected_g6_sources(changes)):
        if path.startswith(BATCH_DIRECTORY) and path.endswith((".lean", ".json")):
            relative = path.removeprefix(BATCH_DIRECTORY)
            stem = relative.split("/", 1)[0]
            batch = BATCH_DIRECTORY + Path(stem).stem
            pair = {batch + ".lean", batch + ".json"}
            if pair <= changes and not any((ROOT / member).exists() for member in pair):
                continue  # The retired delivery and its roster were removed together.
            key = BATCH_PREFIX + Path(stem).stem.replace("_", "-")
            try:
                potential = read_batch(ROOT, key).potential
            except (OSError, ValueError) as error:
                raise RegistryError(str(error)) from error
            selected[(POTENTIALS[potential][0], key)] = None
            if "/" in relative and path.endswith(".lean") and (ROOT / path).is_file():
                support.append(name(path.removesuffix(".lean").replace("/", "."), "changed Lean module"))
            continue
        if not path.startswith("FivePointEnergy/Tasks/") or not path.endswith(".lean"):
            continue
        if path.startswith(LEAF_DIRECTORY):
            component = path.removeprefix(LEAF_DIRECTORY).split("/", 1)[0].removesuffix(".lean")
            key = component.replace("_", "-")
            try:
                shard = read_g6_shard(key)
            except RegistryError as error:
                if isinstance(error.__cause__, UnretainedShardError) and not (ROOT / path).is_file():
                    continue
                raise
            selected[(shard["task_id"], key)] = None
            if path != shard["delivery_file"] and (ROOT / path).is_file():
                support.append(name(path.removesuffix(".lean").replace("/", "."), "changed Lean module"))
            continue
        stem = path.removesuffix(".lean")
        if key := slices.get(stem):
            selected[key] = None
        elif task := whole.get(stem):
            selected[(task, None)] = None
        elif key := next((key for owner, key in slices.items() if stem.startswith(owner + "/")), None):
            selected[key] = None
        elif owner := next((owner for owner in sibling_owners if stem.startswith(owner + "_")
                            and "/" not in stem[len(owner):]), None):
            selected[(whole[owner], None)] = None
        # Registered proof files are built by their checks. Other changed
        # Task-library sources still get a local build.
        if stem not in slices and stem not in whole and (ROOT / path).is_file():
            support.append(name(stem.replace("/", "."), "changed Lean module"))
    return list(selected), support


def build_delivery_modules(checks: list[Check], support: list[str] | None = None) -> str:
    for check in checks:
        path = delivery_source(check.module)
        if not (ROOT / path).is_file():
            raise RegistryError(f"delivery file missing: {path.as_posix()} (expected {check.declaration})")
    lake = find_lake()
    modules = dict.fromkeys([*(required_modules(checks) if checks else ()), *(support or ())])
    subprocess.run([lake, "build", *(f"+{module}" for module in modules)], cwd=ROOT, check=True)
    return lake


def verify_changes(registry: Path, paths: list[str]) -> None:
    deliveries, support = changed_deliveries(registry, paths)
    checks = []
    for task, key in deliveries:
        if key is not None:
            print(f"Selected {task} --slice {key}", flush=True)
            if task in SHARD_TASKS:
                checks.extend(g6_slice_checks(task, key))
            else:
                checks.append(read_slice(registry, task, key).check)
        else:
            registered = read_checks(registry, task)
            if all(check.module != task_module(task) for check in registered):
                raise RegistryError(f"{task}: register the delivered proof in {task_module(task)} "
                                    "before submitting it for whole-task verification")
            print(f"Selected {task} (whole task)", flush=True)
            checks.extend(registered)
    if not checks and not support:
        print("No changed task deliveries or support modules.")
        return
    if support:
        print(f"Changed support modules: {', '.join(support)}", flush=True)
    lake = build_delivery_modules(checks, support)
    if checks:
        run_lean(lake, lean_source(checks))
        print(f"Verified {len(checks)} changed proof declaration(s).")


def show(task: str, checks: list[Check], *, slice_record: Slice | None = None) -> None:
    print(task)
    if slice_record:
        print(f"  Claim: {slice_record.scope}")
        print(f"  Direct dependencies: {slice_record.dependencies}")
    number = 1
    for check in checks:
        path = delivery_source(check.module)
        status = "present" if (ROOT / path).is_file() else "missing"
        print(f"  Delivery: {path.as_posix()} ({status})")
        print(f"  Declaration: {check.declaration}")
        if check.type_modules:
            print(f"  Specification modules: {', '.join(check.type_modules)}")
        if signatures := check.signatures():
            print("  Registered signatures:")
            if check.universes:
                print(f"    Universes: {', '.join(check.universes)}")
            for kind, expected in signatures:
                print(f"    [{number}] {kind}: {expected}")
                number += 1
        else:
            print("  Existing shared declaration: axiom audit only.")


def find_lake() -> str:
    lake = shutil.which("lake")
    if lake is None:
        raise RegistryError("Lake was not found on PATH. Install Lean via Elan and retry.")
    return lake


def run_lean(lake: str, source: str, *, capture: bool = False) -> str:
    with TemporaryDirectory(prefix="fivepoint-verify-task-") as folder:
        audit = Path(folder) / "VerifyTask.lean"
        audit.write_text(source, encoding="utf-8")
        result = subprocess.run(
            [lake, "env", "lean", "-j", "1", f"--root={folder}", str(audit)],
            cwd=ROOT, capture_output=capture, encoding="utf-8", errors="replace",
        )
        if capture and result.returncode:
            print(result.stdout, end="", file=sys.stderr)
            print(result.stderr, end="", file=sys.stderr)
        result.check_returncode()
        return result.stdout or ""


def draft_kind(lake: str, check: Check, type_expr: str) -> str:
    if check.type_modules:
        targets = [f"+{module}" for module in dict.fromkeys(check.type_modules)]
        subprocess.run([lake, "build", *targets], cwd=ROOT, check=True)
    source = ["import Lean.Elab.Command", "import Lean.Meta.InferType"]
    source += [f"import {module}" for module in check.type_modules]
    source += [
        "", "set_option autoImplicit false", "noncomputable section",
        f"def draftSpecification{universe_suffix(check)} : Sort _ := ({type_expr})",
        "run_cmd Lean.Elab.Command.liftTermElabM do",
        "  let spec ← Lean.getConstInfoDefn ``draftSpecification",
        '  let kind := if ← Lean.Meta.isProp spec.value then "theorem" else "def"',
        '  Lean.logInfo m!"DRAFT_DECLARATION_KIND {kind}"',
    ]
    result = run_lean(lake, "\n".join(source) + "\n", capture=True)
    if match := re.search(r"DRAFT_DECLARATION_KIND (theorem|def)\b", result):
        return match[1]
    raise RegistryError("Lean did not report whether the draft is a theorem or a definition")


def draft_source(task: str, check: Check, type_expr: str, kind: str) -> str:
    target = delivery_source(check.module).as_posix()
    namespace, _, local_name = check.declaration.rpartition(".")
    source = [
        f"-- Draft for {task}. Complete the declaration before moving this file to {target}.",
        "", "module", "",
    ]
    source += [f"public import {module}" for module in check.type_modules]
    source += ["", "@[expose] public section", ""]
    if namespace:
        source += [f"namespace {namespace}", ""]
    source += [f"{kind} {local_name}{universe_suffix(check)} :", f"    {type_expr} := by", "  sorry"]
    if namespace:
        source += ["", f"end {namespace}"]
    return "\n".join(source) + "\n"


def initialize(task: str, checks: list[Check], number: int) -> None:
    choices = [(check, label, ty) for check in checks for label, ty in check.signatures()]
    if not choices:
        raise RegistryError("this task has only registered axiom checks")
    if not 1 <= number <= len(choices):
        raise RegistryError(f"select a signature from 1 to {len(choices)} as listed by --show")
    check, label, type_expr = choices[number - 1]
    target = delivery_source(check.module)
    if (ROOT / target).exists():
        raise RegistryError(f"delivery file already exists: {target.as_posix()}")
    drafts = ROOT / ".task-drafts"
    draft = drafts / task / target.name
    if not draft.resolve().is_relative_to(drafts):
        raise RegistryError("the draft path must stay inside .task-drafts")
    if draft.exists():
        raise RegistryError(f"draft already exists: {draft.relative_to(ROOT).as_posix()}")

    kind = draft_kind(find_lake(), check, type_expr)
    draft.parent.mkdir(parents=True, exist_ok=True)
    with draft.open("x", encoding="utf-8") as file:
        file.write(draft_source(task, check, type_expr, kind))
    print(f"{task}: wrote {label} {kind} draft to {draft.relative_to(ROOT).as_posix()}")
    print(f"  Delivery after completing the draft: {target.as_posix()}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", nargs="?", help="a registered task ID, for example G6-5")
    parser.add_argument("--slice", metavar="MODULE", help="module name from the numerical slice table")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--changed", action="store_true",
                      help="verify the deliveries selected by NUL-delimited Git paths on standard input")
    mode.add_argument("--statement", action="store_true",
                      help="check a slice scaffold and its trusted statement before writing the proof")
    mode.add_argument("--show", action="store_true", help="list the registered delivery and types without building")
    mode.add_argument("--init", metavar="NUMBER", nargs="?", type=int, const=1,
                      help="create an isolated draft for a numbered signature from --show (default 1)")
    args = parser.parse_args()
    registry = ROOT / "TASKS.md"
    if args.changed:
        if args.task is not None or args.slice is not None:
            parser.error("--changed cannot be combined with a task or --slice")
        try:
            paths = sys.stdin.buffer.read().decode("utf-8", errors="surrogateescape").split("\0")
            verify_changes(registry, paths)
            return 0
        except (OSError, RegistryError) as error:
            print(f"Changed delivery verification failed: {error}", file=sys.stderr)
            return 1
        except subprocess.CalledProcessError as error:
            return error.returncode or 1

    if args.task is None:
        parser.error("supply a task ID or use --changed")
    task = args.task.strip().upper()

    if args.statement and args.slice is None:
        parser.error("--statement requires --slice")
    if args.init is not None and args.slice is not None:
        parser.error("use --show to find the slice delivery file and its declarations")

    try:
        slice_record = None
        if args.slice is None:
            checks = read_checks(registry, task)
        elif task in SHARD_TASKS:
            if args.statement:
                parser.error("use --show to see the fixed G6 delivery type")
            checks = g6_slice_checks(task, args.slice)
        else:
            slice_record = read_slice(registry, task, args.slice)
            checks = [slice_record.check]
        if args.show:
            show(task, checks, slice_record=slice_record)
            return 0
        if args.init is not None:
            initialize(task, checks, args.init)
            return 0
        print(f"{task}: building {', '.join(dict.fromkeys(check.module for check in checks))}", flush=True)
        lake = build_delivery_modules(checks)
        if args.statement:
            run_lean(lake, slice_statement_source(checks[0]))
            print(f"{task}: verified the scaffold statement for {args.slice}.")
            return 0
        run_lean(lake, lean_source(checks))
        typed = sum(bool(check.signatures()) for check in checks)
        print(f"{task}: verified {typed} typed delivery check(s) and {len(checks)} transitive axiom check(s).")
        return 0
    except subprocess.CalledProcessError as error:
        operation = "draft generation" if args.init is not None else "verification"
        print(f"{task}: {operation} failed (exit {error.returncode}).", file=sys.stderr)
        return error.returncode or 1
    except (OSError, RegistryError) as error:
        print(f"{task}: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())

