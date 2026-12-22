"""Check the finite claims in the paper. Only the Python standard library is used."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import re


COLOURS = "abc"
LABELS = (0, 1, 2, 3)
TABLE = Path(__file__).with_name("patterns.tex")


def require(condition, details):
    if not condition:
        raise ValueError(details)


def read_table():
    """Read the same rows that XeLaTeX typesets, preserving order within each row."""
    rows = {}
    for line in TABLE.read_text(encoding="utf-8").splitlines():
        line = line.split("%")[0].strip()
        if not line:
            continue
        match = re.fullmatch(r"\\Pattern\{(\d+)\}\{([012|]+)\}\{([abc |]+)\}", line)
        require(match, f"Malformed row: {line}")
        number, key, text = match.groups()
        groups = key.split("|")
        lengths = [4] if int(number) <= 4 else [3, 3]
        words = [group.split() for group in text.split("|")]
        require(list(map(len, groups)) == list(map(len, words)) == lengths, line)
        colours = [word for group in words for word in group]
        require(all(len(word) == 2 for word in colours), line)
        require(int(number) == len(rows) + 1 and key not in rows, line)
        rows[key] = colours
    require(len(rows) == 7, "Expected seven rows")
    return rows


def arc(order, gaps, a, b):
    """Residue from visit a up to visit b in the given cyclic order."""
    i, j = order.index(a), order.index(b)
    if j < i:
        j += len(order)
    return sum((gaps + gaps)[i:j]) % 3


def cuts(order, gaps):
    pairs = {}
    for a, b in combinations(LABELS, 2):
        pairs[a, b] = (arc(order, gaps, a, b), arc(order, gaps, b, a))

    # Read A=0, B=1, C=3 in that order, reversing the walk if necessary.
    reverse = order.index(1) > order.index(3)
    triple = ""
    for a, b in [(0, 1), (1, 3), (3, 0)]:
        if reverse:
            a, b = b, a
        triple += str(arc(order, gaps, a, b))
    return pairs, triple


def check_coverage(rows):
    """Test existence of a good cut, independently of the case split in Lemma 2."""
    counts = Counter()
    for p in range(3):
        qp, qt = cuts(LABELS, (1, 1, 1, p))
        for tail in permutations((1, 2, 3)):
            order = (0,) + tail
            for gaps in product(range(3), repeat=4):
                q = sum(gaps) % 3
                if (p + q) % 3 == 0:
                    continue
                wp, wt = cuts(order, gaps)
                keys = {qt + "|" + wt}
                for pair in qp:
                    # Sorting all four residues makes the roles of Q and W symmetric.
                    keys.add("".join(map(str, sorted(qp[pair] + wp[pair]))))
                require(keys.intersection(rows), f"Uncovered: {p}, {order}, {gaps}")
                counts[p, q] += 1
    require(len(counts) == 6 and set(counts.values()) == {162}, counts)
    return sum(counts.values())


def extend(ends, colours, length):
    """Implement the three period choices from Section 5."""
    s, t = ends
    x, last = colours
    r = length % 3
    if r == 0:
        require(set(colours) == set(ends), (ends, colours, length))
        period = x + next(c for c in COLOURS if c not in colours) + last
    elif r == 1:
        require(x == last, (ends, colours, length))
        # Choose y=t when x=s or x is the third colour. If x=t, put z=s.
        other = next(c for c in COLOURS if c not in ends)
        period = x + (other if x == t else t) + (other if x == s else s)
    else:
        require(x != last and last != s and x != t, (ends, colours, length))
        period = x + last + next(c for c in COLOURS if c not in colours)
    require(set(period) == set(COLOURS), period)
    word = (period * (length // 3 + 1))[:length]
    require(word[0] + word[-1] == colours, (word, colours))
    if length >= 2:
        require(word[1] != s and word[-2] != t, (ends, word))
    return word


def check_graph(edges, check_stars=True):
    """Count neighbours directly. An edge is never its own neighbour."""
    incident = defaultdict(set)
    for edge in edges:
        require(len(edge) == 2, f"Loop: {edge}")
        for v in edge:
            incident[v].add(edge)

    def balanced(block):
        return all(2 * k <= len(block) for k in Counter(edges[e] for e in block).values())

    if check_stars:
        for v, star in incident.items():
            require(balanced(star), f"Unbalanced copy at {v}: {edges}")
    for edge in edges:
        u, v = edge
        neighbours = (incident[u] | incident[v]) - {edge}
        require(balanced(neighbours), f"Edge {edge} violates the bound: {edges}")


def colour_paths(paths, ends, colours):
    edges = {}
    for path, ab, xy in zip(paths, ends, colours):
        word = extend(ab, xy, len(path) - 1)
        for start, stop, colour in zip(path, path[1:], word):
            edge = frozenset((start, stop))
            require(edge not in edges, f"Repeated edge {edge}")
            edges[edge] = colour
    return edges


def check_templates(rows):
    segments = graphs = 0
    for key, colours in rows.items():
        residues = list(map(int, key.replace("|", "")))
        ends = ["ab", "bc", "ca"] * 2 if "|" in key else ["ab"] * 4
        stars = defaultdict(Counter)
        choices = []
        for ab, xy, r in zip(ends, colours, residues):
            for v, c in zip(ab, xy):
                stars[v][c] += 1
            lengths = [n for n in range(1, 8) if n % 3 == r]
            for n in lengths:
                extend(ab, xy, n)
            choices.append(lengths)
            segments += 1
        for v, counts in stars.items():
            require(counts == Counter(COLOURS + v), (key, v, counts))

        for lengths in product(*choices):
            # Two length-one segments with the same ends would be parallel edges.
            direct = [ab for ab, n in zip(ends, lengths) if n == 1]
            if len(set(direct)) < len(direct):
                continue
            paths = [
                [a] + [(i, j) for j in range(1, n)] + [b]
                for i, ((a, b), n) in enumerate(zip(ends, lengths))
            ]
            check_graph(colour_paths(paths, ends, colours))
            graphs += 1
    return segments, graphs


def check_reversed_pair(rows):
    """Q gives 22 and W gives 01. Check the colouring after merging copies."""
    # Q = 0 1 2 3 0, W = 0 2 4 5 1 6 4 3 5 6 0. Cut at 1 and 3.
    q = [[1, 2, 3], [1, 0, 3]]
    w = [[1, 6, 4, 3], [1, 5, 4, 2, 0, 6, 5, 3]]
    paths = sorted(q + w, key=lambda path: (len(path) - 1) % 3)
    key = "".join(str((len(path) - 1) % 3) for path in paths)
    require(key == "0122", key)
    edges = colour_paths(paths, ["ab"] * 4, rows[key])
    require(len(edges) == 14, "Expected a 4-regular graph on 7 vertices")
    check_graph(edges)


if __name__ == "__main__":
    table = read_table()
    states = check_coverage(table)
    segments, graphs = check_templates(table)
    check_reversed_pair(table)
    print(f"Coverage: {states} abstract states")
    print(f"Templates: {len(table)} rows, {segments} segments")
    print(f"Neighbour counts: {graphs} split graphs (segment lengths 1 to 7)")
    print("Reversed pair and merged 7-vertex example: OK")
