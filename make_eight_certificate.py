"""Generate the DIMACS instance for two disjoint homogeneous triples on eight vertices."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path


def main() -> None:
    parser = ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()

    vertices = range(8)
    edge_number = {edge: i for i, edge in enumerate(combinations(vertices, 2), 1)}
    triples = tuple(combinations(vertices, 3))
    first_triple_variable = len(edge_number) + 1
    clauses = []

    for i, v in enumerate(triples, first_triple_variable):
        edges = tuple(edge_number[edge] for edge in combinations(v, 2))
        # Homogeneity in either color implies the corresponding indicator.
        clauses.append(edges + (i,))
        clauses.append(tuple(-edge for edge in edges) + (i,))

    for (i, left), (j, right) in combinations(enumerate(triples, first_triple_variable), 2):
        if set(left).isdisjoint(right):
            clauses.append((-i, -j))

    with args.output.open("w", encoding="ascii", newline="\n") as file:
        file.write(f"p cnf {len(edge_number) + len(triples)} {len(clauses)}\n")
        for clause in clauses:
            file.write(" ".join(str(literal) for literal in clause) + " 0\n")


if __name__ == "__main__":
    main()
