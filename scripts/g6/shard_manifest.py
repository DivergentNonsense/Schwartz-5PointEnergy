#!/usr/bin/env python3
"""Generate or query the initial G6 shard manifest."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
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


def canonical_json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def generate():
    subprocess.run(["lake", "build", "+FivePointEnergy.G6.Partition"],
                   cwd=PROJECT, check=True)
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/g6/ShardLayout.lean"],
        cwd=PROJECT, check=True, capture_output=True, encoding="utf-8",
    )
    roots = json.loads(result.stdout)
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


def show(potential, root_id, path):
    with gzip.open(MANIFEST, "rt", encoding="ascii") as source:
        manifest = json.load(source)
    if root_id not in manifest["potentials"][potential]["root_ids"]:
        raise ValueError(f"{root_id} is outside the selected potential's mother roots.")
    root = manifest["roots"][root_id]
    bounds = next((b for key, b in root["leaves"] if key == path), None)
    if bounds is None:
        raise ValueError("The requested path is not a leaf of this mother tree.")
    lean_path = ", ".join(path)
    namespace = "FivePointEnergy.G6"
    declaration_namespace = f"G6Certificates.{potential}"
    result = {
        "task_id": manifest["potentials"][potential]["task_id"],
        "potential_id": potential,
        "domain_revision": manifest["domain_revision"],
        "root_id": root_id,
        "skeleton_hash": root["skeleton_hash"],
        "path": path,
        "shard_id": f"{potential}-{root_id}-{path}",
        "bounds": bounds,
        "candidate_nodes": None,
        "estimated_seconds": None,
        "acceptance_declaration": f"{declaration_namespace}.{root_id}_{path}",
        "acceptance_type": (
            f"FivePointEnergy.TaskStatements.G6.StrictOnBlock .{potential} shardRoot"
        ),
        "lean_root": (
            f"{namespace}.preliminaryPartition.leafBlock "
            f"{namespace}.{ROOT_NAMES[root_id]} [{lean_path}] = some shardRoot"
        ),
    }
    print(json.dumps(result, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("generate", help="regenerate the portable data from Lean")
    query = commands.add_parser("show", help="display an exact leaf box and its acceptance target")
    query.add_argument("potential", choices=POTENTIALS)
    query.add_argument("root", choices=ROOT_NAMES)
    query.add_argument("path")
    args = parser.parse_args()
    try:
        if args.command == "generate":
            generate()
        else:
            show(args.potential, args.root, args.path)
    except subprocess.CalledProcessError as error:
        parser.exit(error.returncode or 1, error.stderr or str(error))
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
