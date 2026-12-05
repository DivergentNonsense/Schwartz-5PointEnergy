"""Read the roster for one delivery using the same retained paths as single shards."""

import json
import re
import subprocess
from typing import NamedTuple

if __package__:
    from .shard_manifest import LEAF_DIRECTORY, SHARD_ID, read_manifest, retained_paths
else:  # shard_manifest.py and the certificate tools also run as standalone scripts.
    from shard_manifest import LEAF_DIRECTORY, SHARD_ID, read_manifest, retained_paths

BATCH_DIRECTORY = "FivePointEnergy/Tasks/G6/Batches/"
BATCH_PREFIX = "batch-"
LEAF_FILE = re.compile(r"([A-Za-z][A-Za-z0-9]*)_(root[01])_([0-3]+)\.lean")


class BatchRegistration(NamedTuple):
    potential: str
    root: str
    kind: str
    paths: list[str]
    leaf_counts: list[int]


def parse_batch(manifest, key, source):
    match = SHARD_ID.fullmatch(key.removeprefix(BATCH_PREFIX))
    if not key.startswith(BATCH_PREFIX) or match is None:
        raise ValueError(f"Invalid G6 batch ID {key!r}. Use batch-<potential>-<root>-<first path>.")
    potential, root, first = match.groups()
    allowed = set(retained_paths(manifest, potential, root))
    data = json.loads(source)
    if (not isinstance(data, dict) or data.keys() - {"kind", "paths", "leaf_counts"}
            or data.get("kind") not in ("region", "energy")):
        raise ValueError(f"{key}: supply kind (region or energy) and paths in the batch roster.")
    paths = data.get("paths")
    if not isinstance(paths, list) or not paths or any(not isinstance(path, str) for path in paths):
        raise ValueError(f"{key}: supply a nonempty list of retained path strings.")
    if paths[0] != first or any(left >= right for left, right in zip(paths, paths[1:])):
        raise ValueError(f"{key}: list paths once in ascending order, starting with {first}.")
    if invalid := set(paths) - allowed:
        raise ValueError(f"{key}: {min(invalid)!r} is outside the retained G6 paths.")
    counts = data.get("leaf_counts", [1] * len(paths))
    if (not isinstance(counts, list) or len(counts) != len(paths)
            or any(type(count) is not int or count < 1 for count in counts)):
        raise ValueError(f"{key}: leaf_counts must contain one positive terminal leaf count per path.")
    return BatchRegistration(potential, root, data["kind"], paths, counts)


def batch_base(project, key):
    shard = key.removeprefix(BATCH_PREFIX)
    if not key.startswith(BATCH_PREFIX) or not SHARD_ID.fullmatch(shard):
        raise ValueError(f"Invalid G6 batch ID {key!r}. Use batch-<potential>-<root>-<first path>.")
    return project / (BATCH_DIRECTORY + shard.replace("-", "_"))


def read_batch(project, key):
    roster = batch_base(project, key).with_suffix(".json")
    return parse_batch(read_manifest(), key, roster.read_text(encoding="utf-8"))


def adopted_shards(manifest, leaves, batches, roster_source):
    """Top-level single-shard proofs and batch rosters paired with a proof module."""
    accepted = {}
    for file in leaves:
        if match := LEAF_FILE.fullmatch(file):
            potential, root, path = match.groups()
            accepted.setdefault(potential, set()).add((root, path))
    for file in batches:
        if "/" in file or not file.endswith(".json") or file[:-5] + ".lean" not in batches:
            continue
        key = BATCH_PREFIX + file[:-5].replace("_", "-")
        potential, root, _, paths, _ = parse_batch(manifest, key, roster_source(file))
        accepted.setdefault(potential, set()).update((root, path) for path in paths)
    return accepted


def local_adopted_paths(project, manifest, potential, root):
    """Use the checked-out commit, or the release files in an extracted archive."""
    prefix = f"{potential}_{root}_"
    if (project / ".git").exists():
        def git(*args):
            return subprocess.check_output(["git", "-C", str(project), *args], encoding="utf-8")

        revision = git("rev-parse", "HEAD").strip()
        files = git("ls-tree", "-z", "-r", "--name-only", revision, "--",
                    LEAF_DIRECTORY, BATCH_DIRECTORY).split("\0")
        leaves = {p[len(LEAF_DIRECTORY):] for p in files if p.startswith(LEAF_DIRECTORY + prefix)}
        batches = {p[len(BATCH_DIRECTORY):] for p in files if p.startswith(BATCH_DIRECTORY + prefix)}

        def roster_source(name):
            return git("show", f"{revision}:{BATCH_DIRECTORY}{name}")
    else:
        leaves = {p.name for p in (project / LEAF_DIRECTORY).glob(prefix + "*.lean") if p.is_file()}
        batches = {p.name for p in (project / BATCH_DIRECTORY).glob(prefix + "*") if p.is_file()}

        def roster_source(name):
            return (project / BATCH_DIRECTORY / name).read_text(encoding="utf-8")

    accepted = adopted_shards(manifest, leaves, batches, roster_source)
    return {path for root_id, path in accepted.get(potential, ()) if root_id == root}
