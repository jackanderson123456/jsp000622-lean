# Exact cochromatic numbers at orders 21, 22, 25 and 26

Write $z(n)$ for the largest cochromatic number of a simple graph on $n$ vertices. A cochromatic partition divides the vertices into classes, with each class forming a clique or an independent set. We prove $z(21)=z(22)=7$ and $z(25)=z(26)=8$ using an eight-vertex certificate and elementary Ramsey arguments. See [Frontier.md](Frontier.md) for the extensions to orders 23, 24, 27 and 28. [Erdős Problem 758](https://www.erdosproblems.com/latex/758) · [JSP-000622](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0601-0700.md#JSP-000622)

## Lower bounds

In the Paley graph on $\mathbb Z/17\mathbb Z$, two different residues are adjacent when their difference lies in

$$
Q=\{1,2,4,8,9,13,15,16\}.
$$

Every homogeneous subset of this graph has size at most three. To check the clique assertion, translate a vertex of a proposed four-clique to zero and multiply by the inverse of a second vertex. The second vertex maps to one and multiplication preserves $Q$. The common neighbors of zero and one are $2,9,16$, no two of which are adjacent. Multiplication by 3 interchanges squares and nonsquares, establishing the same bound in the complement.

Replace zero by a five-cycle $D$, retaining the adjacencies of zero to the 16 other vertices for each vertex of $D$. The resulting graph has 21 vertices. Projecting a homogeneous class back to the Paley graph gives at most three vertices. A class that meets $D$ contains at most two vertices outside $D$ and at most two inside $D$. Thus every class has size at most four. Every class of size four uses two vertices of $D$, so at most two classes in a partition can have size four. Six classes cover at most $2\cdot4+4\cdot3=20$ vertices. This gives $z(21)\ge7$ and, by restriction of any partition after adding one vertex, $z(22)\ge7$.

For 25 vertices use the lexicographic product $C_5[C_5]$. Its five blocks are copies of $C_5$. Between two distinct blocks all edges are present or absent according to the edge in the outer $C_5$. Each block needs at least three classes since its homogeneous sets have size at most two. A homogeneous class meets at most two blocks since its projection is homogeneous in the outer $C_5$. Seven classes give at most $7\cdot2=14$ incidences of classes with blocks, while the five blocks need at least $5\cdot3=15$. Hence $z(25)\ge8$ and $z(26)\ge8$.

## Upper bounds

Every graph on six vertices contains a homogeneous triple by $R(3,3)\le6$. At a chosen vertex, three incident pairs have the same color. If an edge within those three vertices has that color, it forms a monochromatic triangle with the chosen vertex. Otherwise the three vertices form a triangle in the second color.

Every graph on 18 vertices contains a homogeneous four-set. First consider a triangle-free graph on nine vertices. A vertex of degree at least four gives four independent neighbors. Otherwise the maximum degree is three, and some vertex has degree at most two because the sum of the nine degrees is even. The graph on its nonneighbors other than itself has at least six vertices, so it contains an independent triple by $R(3,3)\le6$. That triple and the chosen vertex form an independent four-set. This shows $R(3,4)\le9$. At any vertex of an 18-vertex graph, choose nine neighbors or nine nonneighbors and apply this last bound in the graph or in the complement, respectively.

Every graph on eight vertices contains two disjoint homogeneous triples. A pair gives one more homogeneous class, so eight vertices need at most three classes. For the upper bound at 14 vertices, remove two triples to leave eight vertices. At 17 vertices, remove three triples to leave eight vertices. At 18 vertices, remove a homogeneous four-set to leave 14 vertices. The resulting bounds are $z(14)\le5$, $z(17)\le6$ and $z(18)\le6$. Removing a homogeneous four-set from a graph on 21 or 22 vertices now gives the required seven-class upper bounds. Removing a four-set at order 25 or 26 gives the eight-class upper bounds.

## The eight-vertex certificate

The classical two-triple packing at order eight is a case of J. W. Moon's 1966 result on disjoint monochromatic triangles. The local [DIMACS generator](make_eight_certificate.py) verifies that case by encoding a coloring with no two disjoint monochromatic triangles. Its 28 edge variables correspond to the unordered pairs in lexicographic order on $0,\ldots,7$, and its next 56 variables mark the triples in lexicographic order. For a triple with edge variables $a,b,c$ and marker $T$, the two clauses

$$
(a\lor b\lor c\lor T),\qquad
(\neg a\lor\neg b\lor\neg c\lor T)
$$

require $T$ to be true when the three edge colors agree. For each pair of disjoint triples with markers $T,U$ the clause is $(\neg T\lor\neg U)$. There are 392 clauses in total. [Moon's result](https://erdosproblems.ai/wiki/library/ramsey_theory/moon_1966_disjoint_triangles_chromatic_graphs)

The checked-in [formula](eight.cnf) and [LRAT refutation](eight.lrat) are generated with the following commands. CaDiCaL reports unsatisfiable with exit code 20. It supplies the certificate, which Lean checks using Mathlib's `lrat_proof`. The Lean proof specializes the edge propositions to the given graph and each marker proposition to actual homogeneity of its triple. It discharges each of the 112 triangle-marker cases using the marker definition. In each of the remaining 280 cases, it explicitly builds three classes from the certified pair of triples and the two remaining vertices. [Certificate import](EightCertificate.lean) · [Statement and graph interpretation](Eight.lean)

```sh
python make_eight_certificate.py eight.cnf
cadical --lrat --no-binary -q eight.cnf eight.lrat
```

The four endpoints are `SmallCover.exact_twentyone`, `SmallCover.exact_twentytwo`, `SmallCover.exact_twentyfive`, and `SmallCover.exact_twentysix`. They express a uniform upper bound and a graph that requires that many classes in the same definition of cochromatic partition. [Formal statements](Independent.lean)
