#!/usr/bin/env python3
"""Export and query the fixed G6 paths retained by the Lean coverage theorems."""

import argparse
from functools import cache
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess

PROJECT = Path(__file__).resolve().parents[2]
DIRECTORY = Path(__file__).parent
MANIFEST = DIRECTORY / "retained-shards-v1.json.gz"
REVISION = 1
POTENTIALS = {
    "g3": ("G6-N", ["root0", "root1"]),
    "g4": ("G6-6", ["root0"]),
    "g5Flat": ("G6-7", ["root0"]),
    "g6": ("G6-8", ["root0"]),
    "g10Sharp": ("G6-9", ["root0"]),
    "g10SharpSharp": ("G6-10", ["root0"]),
}
ROOT_NAMES = {"root0": "initial", "root1": "extendedInitial"}
SHARD_TASKS = frozenset(task for task, _ in POTENTIALS.values())
LEAF_DIRECTORY = "FivePointEnergy/Tasks/G6/Leaves/"
SHARD_ID = re.compile(r"([A-Za-z][A-Za-z0-9]*)-(root[01])-([0-3]+)")
REGIONS = {"root0": ("A", "B-", "B+"), "root1": ("C-", "C+")}


class UnretainedShardError(ValueError):
    pass


def canonical_json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def lean_manifest():
    subprocess.run(
        ["lake", "build", "+FivePointEnergy.Tasks.G6.AnalyticBatch",
         "+FivePointEnergy.Tasks.G6.Task_G6_10",
         "+FivePointEnergy.Tasks.G6.Task_G6_10.CompetitionBox", "+Verification.AxiomAudit"],
        cwd=PROJECT, check=True,
    )
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/g6/ShardLayout.lean"],
        cwd=PROJECT, check=True, capture_output=True, encoding="utf-8",
    )
    return manifest_from_layout(json.loads(result.stdout.splitlines()[-1]))


def manifest_from_layout(layout):
    regions = layout["retained_regions"]
    roots = {}
    for root_id, root in layout["roots"].items():
        names = (*REGIONS[root_id], "competition") if root_id == "root0" else REGIONS[root_id]
        retained = {path for name in names for path in regions[name]}
        leaves = dict(root["leaves"])
        roots[root_id] = {
            "bounds": root["bounds"],
            "skeleton_hash": hashlib.sha256(
                canonical_json({"revision": REVISION, **root})
            ).hexdigest(),
            "leaves": {path: leaves[path] for path in retained},
        }
    return {
        "domain_revision": REVISION,
        "endpoint_order": ["xmin", "xmax", "ymin", "ymax"],
        "potentials": {p: {"task_id": data[0], "root_ids": data[1]}
                       for p, data in POTENTIALS.items()},
        "roots": roots,
        "retained_regions": regions,
        "analytic_roots": layout["analytic_roots"],
        "certified_roots": layout.get("certified_roots", {}),
        "analytic_paths": layout["analytic_paths"],
        "analytic_cutoffs": layout["analytic_cutoffs"],
        "competition_boxes": layout["competition_boxes"],
    }


def generate():
    manifest = lean_manifest()
    with MANIFEST.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", mtime=0, fileobj=raw) as output:
            output.write(canonical_json(manifest) + b"\n")
    print(f"Wrote {MANIFEST.name}.")


@cache
def read_manifest():
    with gzip.open(MANIFEST, "rt", encoding="ascii") as source:
        return json.load(source)


def retained_paths(manifest, potential, root, region=None):
    metadata = manifest["potentials"].get(potential)
    if metadata is None:
        raise ValueError(f"Unknown G6 potential {potential!r}.")
    if root not in metadata["root_ids"]:
        raise ValueError(f"{root} is outside the selected potential's mother roots.")
    regions = ("competition",) if potential == "g10SharpSharp" else REGIONS[root]
    if region is not None:
        if region not in regions:
            raise ValueError(f"Use one of these regions for {potential} {root}: {', '.join(regions)}.")
        regions = (region,)
    return [path for name in regions for path in manifest["retained_regions"][name]]


def covered_analytically(manifest, potential, root, path=None):
    return (root in manifest.get("analytic_roots", {}).get(potential, ())
            or path in manifest.get("analytic_paths", {}).get(potential, {}).get(root, ()))


def covered_by_certificate(manifest, potential, root):
    return root in manifest.get("certified_roots", {}).get(potential, ())


def numerical_paths(manifest, potential, root, region=None):
    paths = retained_paths(manifest, potential, root, region)
    if covered_by_certificate(manifest, potential, root):
        return []
    return [path for path in paths
            if not covered_analytically(manifest, potential, root, path)]


def require_numerical_paths(potential, root, paths):
    require_numerical_root(potential, root)
    for path in paths:
        if covered_analytically(read_manifest(), potential, root, path):
            raise ValueError(f"{potential}-{root}-{path} 已有整盒解析证明。请从 retained 输出选择数值范围。")



def require_numerical_root(potential, root):
    if covered_by_certificate(read_manifest(), potential, root):
        raise ValueError(f"{potential}/{root} 的全部登记路径已由整势共用证书覆盖。")
    if covered_analytically(read_manifest(), potential, root):
        raise ValueError(f"{potential}/{root} 已有整根解析证明。G6-N 数值认领使用 g3/root0。")


def retained_ids(potential, root, region=None, *, project=PROJECT):
    if __package__:
        from .batch_manifest import local_adopted_paths
    else:
        from batch_manifest import local_adopted_paths

    manifest = read_manifest()
    paths = numerical_paths(manifest, potential, root, region)
    adopted = local_adopted_paths(project, manifest, potential, root) if paths else set()
    return [f"{potential}-{root}-{path}" for path in paths if path not in adopted]


@cache
def retained_path_set(potential, root):
    return frozenset(retained_paths(read_manifest(), potential, root))


def check_retained():
    actual = lean_manifest()
    if actual != read_manifest():
        raise ValueError("The committed manifest differs from Lean. Run shard_manifest.py generate.")
    print("Verified the Lean axiom allowlist, retained paths and exact bounds: "
          + ", ".join(f"{r}={len(paths)}" for r, paths in actual["retained_regions"].items()) + ".")


def shard_details(potential, root_id, path):
    manifest = read_manifest()
    if path not in retained_path_set(potential, root_id):
        raise UnretainedShardError(f"{potential}-{root_id}-{path} is outside the retained G6 paths. "
                                  "Run shard_manifest.py retained to list the allowed paths.")
    metadata = manifest["potentials"][potential]
    root = manifest["roots"][root_id]
    lean_path = ", ".join(path)
    namespace = "FivePointEnergy.G6"
    specification = "FivePointEnergy.TaskStatements.G6"
    module = f"{LEAF_DIRECTORY.replace('/', '.')}{potential}_{root_id}_{path}"
    shard_root = f"{module}.shardRoot"
    shard_id = f"{potential}-{root_id}-{path}"
    return {
        "task_id": metadata["task_id"],
        "potential_id": potential,
        "domain_revision": manifest["domain_revision"],
        "root_id": root_id,
        "skeleton_hash": root["skeleton_hash"],
        "path": path,
        "shard_id": shard_id,
        "bounds": root["leaves"][path],
        "replay_bounds": (manifest["competition_boxes"][path] if potential == "g10SharpSharp"
                          else root["leaves"][path]),
        "analytic_cutoff": manifest["analytic_cutoffs"].get(potential),
        "covered_analytically": covered_analytically(manifest, potential, root_id, path),
        "covered_by_certificate": covered_by_certificate(manifest, potential, root_id),
        "candidate_nodes": None,
        "estimated_seconds": None,
        "delivery_file": module.replace(".", "/") + ".lean",
        "delivery_module": module,
        "acceptance_command": f"python scripts/verify_task.py {metadata['task_id']} --slice {shard_id}",
        "decode_declaration": f"{module}.leaf_decoded",
        "lean_root": (
            f"{namespace}.preliminaryPartition.leafBlock "
            f"{namespace}.{ROOT_NAMES[root_id]} [{lean_path}] = some {shard_root}"
        ),
        "replay_declaration": f"{module}.replayed",
        "replay_type": f"{specification}.PackedShardReplay .{potential} {shard_root}",
        "acceptance_declaration": f"{module}.proof",
        "acceptance_type": f"{specification}.StrictOnBlock .{potential} {shard_root}",
    }


def shard_by_id(shard_id):
    match = SHARD_ID.fullmatch(shard_id)
    if match is None:
        raise ValueError(f"Invalid G6 shard ID {shard_id!r}. Use <potential>-<root>-<leaf path>.")
    return shard_details(*match.groups())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("generate", help="regenerate the portable data from Lean")
    commands.add_parser("check-retained", help="audit the covered domains and compare retained paths with Lean")
    retained = commands.add_parser("retained", help="list numerical paths still open after analytic and adopted proofs")
    retained.add_argument("potential", choices=POTENTIALS)
    retained.add_argument("root", choices=ROOT_NAMES)
    retained.add_argument("--region", choices=("A", "B-", "B+", "C-", "C+", "competition"))
    retained.add_argument("--json", action="store_true", help="emit exact bounds and delivery declarations")
    query = commands.add_parser("show", help="display a retained leaf box and its acceptance target")
    query.add_argument("potential", choices=POTENTIALS)
    query.add_argument("root", choices=ROOT_NAMES)
    query.add_argument("path")
    args = parser.parse_args()
    try:
        if args.command == "generate":
            generate()
        elif args.command == "check-retained":
            check_retained()
        elif args.command == "retained":
            ids = retained_ids(args.potential, args.root, args.region)
            if args.json:
                print(json.dumps([shard_by_id(key) for key in ids], indent=2))
            else:
                print("\n".join(ids))
        else:
            print(json.dumps(shard_details(args.potential, args.root, args.path), indent=2))
    except subprocess.CalledProcessError as error:
        parser.exit(error.returncode or 1, error.stderr or error.stdout or str(error))
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
