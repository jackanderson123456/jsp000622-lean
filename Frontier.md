# Further small-order values of the cochromatic number

Let \(z(n)\) be the maximum, over simple graphs on \(n\) vertices, of the least number of classes in a partition into cliques and independent sets. The upper bounds at orders 23, 24, 27 and 28 use the earlier values at orders 19 and 20.

## Lower bound at order 25

Take the lexicographic product \(C_5[C_5]\). Its five blocks are indexed by the vertices of an outer 5-cycle. Each block is an inner 5-cycle. Between distinct blocks put all edges or no edges according to the corresponding outer edge.

For a partition into homogeneous classes, count incidences between classes and blocks. A class meets at most two blocks, since the projection to the outer cycle is homogeneous. A class contains at most two vertices in each block, since the inner cycle has no homogeneous triple. Each block therefore meets at least three classes. This requires at least \(5\cdot3=15\) incidences, while seven classes give at most \(7\cdot2=14\). The graph requires at least eight classes. The cochromatic number of this graph was previously computed in Proposition 5.2.21 of *Graph Partitions and the Bichromatic Number*. [Prior lower bound](https://central.bac-lac.canada.ca/.item?app=Library&id=NR82419&oclc_number=1019467326&op=pdf#page=170)

## Upper bounds and the transition to eight

Every graph on at least 18 vertices has a homogeneous four-set, by \(R(4,4)=18\). Removing such a set costs one class. Since \(z(19)=6\), removing one four-set at order 23 gives \(z(23)\le7\). Pitchford's reported value \(z(20)=6\) gives \(z(24)\le7\) by the same argument. Removing a four-set from orders 25 through 28 leaves orders 21 through 24, giving upper bounds of eight. For the lower bounds, adjoin isolated vertices to the order 21 and 25 constructions and restrict any proposed partition to the original graph. This gives

\[
z(21)=z(22)=z(23)=z(24)=7,\qquad z(25)=z(26)=z(27)=z(28)=8.
\]

The upper proofs at orders 21 and 22 are given in [PROOF.md](PROOF.md). Monotonicity and the earlier table show that seven occurs exactly at orders 21 through 24. The previously published certificate for order 20 has [an accompanying proof description](https://github.com/ipitchford/z20-cochromatic). A prior submission records Lean formalization for that value and the earlier table. [Pinned submission record](https://github.com/TheJustinSunPrize/awards/pull/332)
