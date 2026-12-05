"""Choose small complete subtrees using the v4 comparison rules with exact rationals."""
from fractions import Fraction as Q
from itertools import combinations, product

CUSHION = Q(1, 2**50)
BASIS = ((0, 2, 0, 0),) + ((-2, 2, -2, 2),) * 3
BASIS = tuple(tuple(map(Q, b)) for b in BASIS)
UPSILON = tuple(tuple(Q(v, 512) for v in b) for b in (
    (433, 498, 0, 0), (-16, 16, -464, -349),
    (-498, -400, -24, 24), (-16, 16, 349, 464)))
OMEGA0 = tuple(tuple(Q(v, 2**30) for v in b) for b in (
    (2**30-8192, 2**30+8192, 0, 0), (-8192, 8192, -619933323, -619916940),
    (-2**30-8192, -2**30+8192, -8192, 8192), (-8192, 8192, 619916940, 619933323)))
POTENTIALS = {
    "g3": ((3, 1),),
    "g4": ((4, 1),),
    "g5flat": ((1, -25), (5, 1)),
    "g6": ((6, 1),),
    "g10sharp": ((10, 1), (5, 13), (2, 68)),
    "g10sharpsharp": ((10, 1), (5, 28), (2, 102)),
}


def vertices(box):
    a, b, c, d = box
    return ((a, c), (b, d)) if c == d else ((a, c), (b, c), (b, d), (a, d))


def contained(box, region):
    return all(a <= x and y <= b and c <= z and t <= d
               for (x, y, z, t), (a, b, c, d) in zip(box, region))


def bisect(box, index):
    a, b, c, d = box[index]
    x, y = (a + b) / 2, (c + d) / 2
    components = ((a, x, c, d), (x, b, c, d)) if index == 0 else (
        (a, x, c, y), (x, b, c, y), (x, b, y, d), (a, x, y, d))
    return [(*box[:index], child, *box[index + 1:]) for child in components]


def sqnorm(point):
    return sum(x*x for x in point)


def stereo(point):
    x, y = point
    denom = 1 + x*x + y*y
    return 2*x/denom, 2*y/denom, 1 - 2/denom


def dist(p, q):
    return sqnorm(tuple(a-b for a, b in zip(p, q)))


def target(terms):
    return sum(c*(6*2**k+3) for k, c in terms)


def schwartz_bound(box, terms, reuse_pairs=True):
    groups = [list(map(stereo, vertices(r))) for r in box] + [[(Q(0), Q(0), Q(1))]]
    pair_indices = tuple(combinations(range(5), 2))
    base = {(i, j): [[4-dist(p, q) for q in groups[j]] for p in groups[i]]
            for i, j in pair_indices}
    def point_pair_energy(value):
        return sum(c*value**k for k, c in terms)

    if reuse_pairs:
        pair_energy = {(i, j): [[point_pair_energy(v) for v in row] for row in grid]
                       for (i, j), grid in base.items()}

        def vertex_energy(indices):
            return sum(pair_energy[i, j][indices[i]][indices[j]] for i, j in pair_indices)
    else:
        def vertex_energy(indices):
            return sum(point_pair_energy(4-dist(groups[i][indices[i]], groups[j][indices[j]]))
                       for i, j in pair_indices)

    minimum = min(vertex_energy(indices)
                  for indices in product(*(range(len(row)) for row in groups)))
    diameters, deltas = [], []
    for points in groups[:4]:
        diameter = max(dist(p, q) for p, q in combinations(points, 2))
        diameters.append(diameter)
        if len(points) == 2:
            deltas.append(diameter/8 + diameter**2/32)
        else:
            edges = [dist(points[i], points[(i+1) % 4]) for i in range(4)]
            chi = [(d + d*d)/4 for d in edges]
            deltas.append(max(chi[0], chi[2]) + max(chi[1], chi[3]))
    errors = []
    for i in range(4):
        total = 0
        for j in range(5):
            if i == j:
                continue
            maximum = max(v for row in base[min(i, j), max(i, j)] for v in row)
            if j < 4:
                maximum += 2*(deltas[i] + deltas[j] + deltas[i]*deltas[j])
            for k, c in terms:
                if k == 1:
                    total += 2 * abs(c) * deltas[i]
                else:
                    total += abs(c)*(Q(k*(k-1), 2)*diameters[i]*maximum**(k-2)
                                     + 2*k*deltas[i]*maximum**(k-1))
        errors.append(total)
    return minimum - sum(errors) - target(terms) - CUSHION, errors


def decision(box, name, rounding_guard=0):
    for index, (x0, x1, _, _) in enumerate(box):
        if x1-x0 > 1:
            return index
    norms = [list(map(sqnorm, vertices(r))) for r in box]
    inner = sum(max(vals) < Q(1, 4) for vals in norms)
    outer = sum(min(vals) > Q(1, 4) for vals in norms)
    if inner % 2 and inner + outer == 4:
        return "parity"
    if any(min(vals) > box[0][1]**2 for vals in norms[1:]):
        return "normOrder"
    if any(min(vals) >= Q(9, 4) for vals in norms[1:]):
        return "normTooBig"
    if (box[2][3] < 0 or box[2][2] > box[3][3]
            or box[1][2] > box[3][3] or box[1][2] > box[2][3]):
        return "height"
    if contained(box, OMEGA0):
        return "omega0"
    if name == "g10sharp" and contained(box, UPSILON):
        return "upsilon"
    if name == "g10sharpsharp" and any(
            b < x or y < a or d < z or t < c
            for (a, b, c, d), (x, y, z, t) in zip(box, UPSILON, strict=True)):
        return "outsideSpecial"
    for index in range(1, 4):
        if max(map(abs, box[index])) > Q(3, 2):
            return index
    margin, errors = schwartz_bound(box, POTENTIALS[name])
    return "energy" if margin >= rounding_guard else max(range(4), key=lambda i: (errors[i], i))


def inside(point, box):
    return all(a <= x <= b and c <= y <= d for (x, y), (a, b, c, d) in zip(point, box))


def trace(name, point):
    box, path = BASIS, []
    for _ in range(150):
        action = decision(box, name)
        if isinstance(action, str):
            return path, box, action
        choices = bisect(box, action)
        index = next(i for i, child in enumerate(choices) if inside(point, child))
        path.append((action, index, box))
        box = choices[index]
    raise RuntimeError("path too deep")


def collect(box, name, depth=0):
    if depth >= 8:
        raise RuntimeError("subtree exceeds exploratory budget")
    action = decision(box, name)
    if isinstance(action, str):
        return action
    return (action, *(collect(b, name, depth+1) for b in bisect(box, action)))


def encode(box):
    from math import lcm
    den = lcm(*(v.denominator for row in box for v in row))
    return den, [[int(v*den) for v in row] for row in box]


def sample_records():
    inputs = [
        ("g4", 32, ((41, 0), (5, -23), (-23, 5), (5, 25))),
        ("g10sharp", 1024, ((961, 0), (9, -823), (-945, 49), (9, 825))),
    ]
    for name, denominator, coordinates in inputs:
        point = tuple(tuple(Q(x, denominator) for x in p) for p in coordinates)
        path, _, ending = trace(name, point)
        if ending != "energy":
            raise ValueError(f"unexpected endpoint: {ending}")
        box = path[-2][2]
        yield name, [(i, j) for i,j,_ in path[:-2]], box, collect(box, name)


def leaves(box, tree):
    if isinstance(tree, str):
        yield box, tree
    else:
        for child, cert in zip(bisect(box, tree[0]), tree[1:], strict=True):
            yield from leaves(child, cert)


def counts(tree):
    if isinstance(tree, str):
        return 1, int(tree == "energy"), int(tree == "upsilon"), 0, 0
    parts = tuple(sum(v) for v in zip(*(counts(child) for child in tree[1:]), strict=True))
    return (parts[0]+1, *parts[1:3], parts[3]+int(tree[0] == 0), parts[4]+int(tree[0] != 0))


def main():
    import argparse
    from time import perf_counter
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true", help="also check direct vertex evaluation")
    args = parser.parse_args()
    for name, path, box, tree in sample_records():
        energy_leaves = [b for b, tag in leaves(box, tree) if tag == "energy"]
        start = perf_counter()
        margins = [schwartz_bound(b, POTENTIALS[name])[0] for b in energy_leaves]
        reuse_seconds = perf_counter() - start
        print(name, "path", path)
        print("root", encode(box), "tree", tree)
        print("counts (nodes, energy, upsilon, bisect, quarter)", counts(tree))
        print("Schwartz exact minimum excess after cushion", f"{float(min(margins)):.12g}")
        if args.benchmark:
            start = perf_counter()
            direct = [schwartz_bound(b, POTENTIALS[name], reuse_pairs=False)[0] for b in energy_leaves]
            direct_seconds = perf_counter() - start
            if margins != direct:
                raise ValueError(f"point pair reuse changed energy evaluation for {name}")
            print(f"exact evaluation, reuse {reuse_seconds:.4f}s, direct {direct_seconds:.4f}s")


if __name__ == "__main__":
    main()
