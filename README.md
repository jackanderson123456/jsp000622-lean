# The cochromatic extremum from order 21 to 28

For each \(n\), let \(z(n)\) be the maximum cochromatic number of a simple graph on \(n\) vertices. A cochromatic partition uses classes that each induce a clique or an independent set. We obtain the following values for [Erd艖s problem 758](https://www.erdosproblems.com/latex/758), recorded as [JSP-000622](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0601-0700.md#JSP-000622).

| Graph order \(n\) | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(z(n)\) | 7 | 7 | 7 | 7 | 8 | 8 | 8 | 8 |

The new lower construction at 21 substitutes a 5-cycle for one vertex of the Paley graph on 17 vertices. This gives the first order at which value seven occurs, using the previous result at order 20. At order 25, the lexicographic square of the 5-cycle gives the transition to eight. Dennis D. A. Epple previously determined the cochromatic number of this graph. [Proof at orders 21 and 22](PROOF.md) 路 [Proof of the extended table](Frontier.md) 路 [Sources and priority](PRIORITY.md)

## Lean verification

The independent Lean development verifies the exact values at orders 21, 22, 25 and 26. The other four orders in the table are derived in the written proof from the previously established values at orders 19 and 20. [Verified Lean statements](Independent.lean) · [Written derivation](Frontier.md)

Use the toolchain and dependency revisions in `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env leanchecker --verbose Independent
```

The eight-vertex packing certificate is checked through Mathlib's LRAT soundness theorem. [Encoding, regeneration and graph interpretation](PROOF.md#the-eight-vertex-certificate)

## Attribution

OpenAI Codex developed the proof, English exposition and Lean code for the table extension at the direction of GitHub user `jackanderson123456`. The submission credits the prior computational work of Ian Pitchford at order 20, its earlier Lean formalization by Collin Yuanjie Ren, and the previously known order-25 witness by Dennis D. A. Epple. [Detailed attribution](PRIORITY.md)
