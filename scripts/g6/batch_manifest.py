"""Read the roster for one delivery using the same retained paths as single shards."""

import json

from .shard_manifest import SHARD_ID, read_manifest, retained_paths

BATCH_DIRECTORY = "FivePointEnergy/Tasks/G6/Batches/"
BATCH_PREFIX = "batch-"


def parse_batch(manifest, key, source):
    match = SHARD_ID.fullmatch(key.removeprefix(BATCH_PREFIX))
    if not key.startswith(BATCH_PREFIX) or match is None:
        raise ValueError(f"Invalid G6 batch ID {key!r}. Use batch-<potential>-<root>-<first path>.")
    potential, root, first = match.groups()
    allowed = set(retained_paths(manifest, potential, root))
    data = json.loads(source)
    if not isinstance(data, dict) or set(data) != {"kind", "paths"} or data["kind"] not in ("region", "energy"):
        raise ValueError(f"{key}: supply kind (region or energy) and paths in the batch roster.")
    paths = data["paths"]
    if not isinstance(paths, list) or not paths or any(not isinstance(path, str) for path in paths):
        raise ValueError(f"{key}: supply a nonempty list of retained path strings.")
    if paths[0] != first or any(left >= right for left, right in zip(paths, paths[1:])):
        raise ValueError(f"{key}: list paths once in ascending order, starting with {first}.")
    if invalid := set(paths) - allowed:
        raise ValueError(f"{key}: {min(invalid)!r} is outside the retained G6 paths.")
    return potential, root, data["kind"], paths


def batch_base(project, key):
    shard = key.removeprefix(BATCH_PREFIX)
    if not key.startswith(BATCH_PREFIX) or not SHARD_ID.fullmatch(shard):
        raise ValueError(f"Invalid G6 batch ID {key!r}. Use batch-<potential>-<root>-<first path>.")
    return project / (BATCH_DIRECTORY + shard.replace("-", "_"))


def read_batch(project, key):
    roster = batch_base(project, key).with_suffix(".json")
    return parse_batch(read_manifest(), key, roster.read_text(encoding="utf-8"))
