#!/usr/bin/env python3
"""Generate or query the initial G6 shard manifest."""

import argparse
from fractions import Fraction
from functools import cache
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess

PROJECT = Path(__file__).resolve().parents[2]
DIRECTORY = Path(__file__).parent
MANIFEST = DIRECTORY / "preliminary-shards-v1.json.gz"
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
COMPETITION_PATHS = ("0023120", "0023131", "0133120", "0133131")


def canonical_json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def lean_layout(*args):
    subprocess.run(
        ["lake", "build", "+FivePointEnergy.Tasks.G6.ReducedCoverage",
         "+FivePointEnergy.Tasks.G6.Task_G6_10.Coverage", "+Verification.AxiomAudit"],
        cwd=PROJECT, check=True,
    )
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/g6/ShardLayout.lean", *args],
        cwd=PROJECT, check=True, capture_output=True, encoding="utf-8",
    )
    return json.loads(result.stdout.splitlines()[-1])


def generate():
    roots = lean_layout()
    for root in roots.values():
        root["skeleton_hash"] = hashlib.sha256(
            canonical_json({"revision": REVISION, **root})
        ).hexdigest()
    manifest = {
        "domain_revision": REVISION,
        "endpoint_order": ["xmin", "xmax", "ymin", "ymax"],
        "potentials": {p: {"task_id": data[0], "root_ids": data[1]}
                       for p, data in POTENTIALS.items()},
        "roots": roots,
    }
    with MANIFEST.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", mtime=0, fileobj=raw) as output:
            output.write(canonical_json(manifest) + b"\n")
    print(f"Wrote {MANIFEST.name} with {sum(len(r['leaves']) for r in roots.values())} root boxes.")


@cache
def read_manifest():
    with gzip.open(MANIFEST, "rt", encoding="ascii") as source:
        return json.load(source)


def classify_retained_regions(manifest):
    """Classify the supplied manifest using ReducedCoverage.Region.retainBox."""
    ranges = {r: [] for names in REGIONS.values() for r in names}
    root0_paths = {path for path, _ in manifest["roots"]["root0"]["leaves"]}
    if not root0_paths.issuperset(COMPETITION_PATHS):
        raise ValueError("A G6-10 competition path is absent from the fixed mother tree.")
    ranges["competition"] = list(COMPETITION_PATHS)
    for root, data in manifest["roots"].items():
        for path, bounds in data["leaves"]:
            block = [tuple(map(Fraction, rect)) for rect in bounds]
            y1, y2, y3 = (r[2] for r in block[1:])
            if y2 < 0 or not y1 <= y2 <= y3:
                continue
            if root == "root0" and block[0][1] <= 1:
                if all(-1 <= a and b <= 1 and -1 <= c and d <= 1 for a, b, c, d in block[1:]):
                    ranges["A"].append(path)
                continue
            prefix = "B" if root == "root0" else "C"
            if block[1][3] <= 0:
                ranges[prefix + "-"].append(path)
            elif y1 >= 0:
                ranges[prefix + "+"].append(path)
    return ranges


@cache
def retained_regions():
    return classify_retained_regions(read_manifest())


def retained_paths(potential, root, ranges, region=None):
    if root not in POTENTIALS[potential][1]:
        raise ValueError(f"{root} is outside the selected potential's mother roots.")
    regions = ("competition",) if potential == "g10SharpSharp" else REGIONS[root]
    if region is not None:
        if region not in regions:
            raise ValueError(f"Use one of these regions for {potential} {root}: {', '.join(regions)}.")
        regions = (region,)
    return [path for r in regions for path in ranges[r]]


def retained_ids(potential, root, region=None):
    return [f"{potential}-{root}-{path}" for path in retained_paths(potential, root, retained_regions(), region)]


def check_retained():
    actual = lean_layout("--retained")
    expected = retained_regions()
    if actual != expected:
        raise ValueError("The retained path lists differ between Lean and the fixed manifest.")
    print("Verified the Lean axiom allowlist and retained paths: "
          + ", ".join(f"{r}={len(paths)}" for r, paths in expected.items()) + ".")


def shard_details(potential, root_id, path):
    manifest = read_manifest()
    metadata = manifest["potentials"].get(potential)
    if metadata is None:
        raise ValueError(f"Unknown G6 potential {potential!r}.")
    if root_id not in metadata["root_ids"]:
        raise ValueError(f"{root_id} is outside the selected potential's mother roots.")
    root = manifest["roots"][root_id]
    bounds = next((b for key, b in root["leaves"] if key == path), None)
    if bounds is None:
        raise ValueError(f"Path {path!r} is not a leaf of the fixed mother tree {root_id}.")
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
        "bounds": bounds,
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
    retained = commands.add_parser("retained", help="list the only shard IDs scheduled for new certificates")
    retained.add_argument("potential", choices=POTENTIALS)
    retained.add_argument("root", choices=ROOT_NAMES)
    retained.add_argument("--region", choices=("A", "B-", "B+", "C-", "C+", "competition"))
    query = commands.add_parser("show", help="display an exact leaf box and its acceptance target")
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
            print("\n".join(retained_ids(args.potential, args.root, args.region)))
        else:
            print(json.dumps(shard_details(args.potential, args.root, args.path), indent=2))
    except subprocess.CalledProcessError as error:
        parser.exit(error.returncode or 1, error.stderr or error.stdout or str(error))
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
