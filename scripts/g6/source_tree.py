"""Read the split axes, terminal opcodes and leaf counts from one packed Lean root."""

from ast import literal_eval
from pathlib import Path
import re

from certificate_g4_a_pair import Tree


CHUNK = re.compile(
    r"\((?:subBox|boxAt) (\[[^\]]*\])\) :=\s+"
    r"(?:\w+\.)?(?:replay_sound|replay_four) [^\n]*?\b(\d+) "
    r"\[((?:0x[\da-fA-F]+(?:,\s*)?)+)\]"
)


def load_source_tree(path: Path, *, coordinate_splits=False) -> Tree:
    folder = path if path.is_dir() else path.with_suffix("")
    parts = sorted(folder.glob("Part[0-9]*.lean"))
    text = "\n".join(part.read_text(encoding="utf-8-sig") for part in parts) if parts else path.read_text(encoding="utf-8-sig")
    return load_source_text(text, coordinate_splits=coordinate_splits)


def load_source_text(text: str, *, coordinate_splits=False) -> Tree:
    """Read one root. Every prefix and packed instruction must occur exactly once."""
    chunks = {}
    split_axes = {}
    axis_count = 7 if coordinate_splits else 4

    def side_count(axis):
        return 2 if coordinate_splits or axis == 0 else 4

    def node(op, children):
        return Tree(op, sum(child.leaves for child in children), children)

    def decode(codes):
        op = next(codes, None)
        if op is None:
            raise ValueError("Truncated packed subtree")
        if op >= axis_count:
            return Tree(op, 1)
        return node(op, tuple(decode(codes) for _ in range(side_count(op))))

    for prefix, length, literal in CHUNK.findall(text):
        if coordinate_splits:
            prefix = prefix.replace("false", "0").replace("true", "1")
        address = tuple(literal_eval(prefix))
        for i, (axis, side) in enumerate(address):
            if axis not in range(axis_count) or side not in range(side_count(axis)):
                raise ValueError(f"Invalid branch at {address}")
            if split_axes.setdefault(address[:i], axis) != axis:
                raise ValueError(f"Inconsistent source split at {address[:i]}")
        if address in chunks:
            raise ValueError(f"Repeated chunk at {address}; select a single source root")
        n = int(length)
        data = [int(word, 16) for word in literal.split(",")]
        if not n or len(data) != (n + 15) // 16 or any(w >= 2**64 for w in data):
            raise ValueError(f"Invalid packed word count or width at {address}")
        if data[-1] >> (4 * ((n - 1) % 16 + 1)):
            raise ValueError(f"Nonzero packed padding at {address}")
        codes = iter((data[i // 16] >> (4 * (i % 16))) & 15 for i in range(n))
        chunks[address] = decode(codes)
        if next(codes, None) is not None:
            raise ValueError(f"Trailing instructions at {address}")

    def join(address):
        if address in chunks:
            if address in split_axes:
                raise ValueError(f"Overlapping source chunks at {address}")
            return chunks.pop(address)
        if address not in split_axes:
            raise ValueError(f"Missing source chunk at {address}")
        axis = split_axes[address]
        children = tuple(join(address + ((axis, i),)) for i in range(side_count(axis)))
        return node(axis, children)

    tree = join(())
    if chunks:
        raise ValueError("Unreachable source chunks")
    return tree
