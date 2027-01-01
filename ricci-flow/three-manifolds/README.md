[GAT Stacks Lean](../../README.md) · [Ricci Flow](../README.md) · [Three-manifolds in Stacks](https://ricciflow.org/sitemap/#flow-three-manifolds) · [Acknowledgments](https://ricciflow.org/acknowledgments/#geometry)

# Three-manifolds

In three dimensions the Ricci tensor determines the full curvature tensor. When the Ricci eigenvalues become equal at a point, all sectional curvatures there agree.

[Hamilton–Ivey pinching](../theorems.md#ivey-bound) · [Canonical neighborhoods](../theorems.md#smooth-neighborhoods) · [Surgery](../theorems.md#long-surgery) · [Finite extinction](../theorems.md#simply-connected-extinction) · [Poincaré by the Morgan–Tian route](../theorems.md#poincare-morgan-tian)

## Hamilton’s three-manifold theorem

Suppose a closed connected smooth three-manifold admits a metric of strictly positive Ricci curvature. It admits a metric of constant positive sectional curvature and is diffeomorphic to a quotient of the round three-sphere by a finite group of isometries acting freely.

**Complete Lean formalization**\
Bennett Chow, Yuan Liao and Ziyang Qin

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/8bd406e35c33a200e9b88895cf11ee8429194e15) · [Paper](https://arxiv.org/abs/2608.21502) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/8bd406e35c33a200e9b88895cf11ee8429194e15/DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Hamilton.lean#L29-L43) · [Proof guide](#the-blow-up-proof) · [Verify locally](https://github.com/qinz1yang/differential-geometry/tree/8bd406e35c33a200e9b88895cf11ee8429194e15#verification)

Chow, Liao and Qin [thank Jack McCarthy](https://arxiv.org/pdf/2608.21502v1#page=67) for earlier work on tensors and bundles and Scott Armstrong and Julia Kempe for Euclidean Sobolev theory.

### The blow-up proof

Magnify the solution at successive curvature maxima so the scalar curvature at each chosen point becomes one. Pinching makes the differences of the Ricci eigenvalues small relative to that scale. In the limit the eigenvalues coincide, and the normalization excludes a flat limit. The resulting round limit is compact. Smooth convergence on that whole limit identifies it with the original connected manifold, so we can transport the round metric back.

The final declaration `hamilton_positive_ricci` applies the classification of manifolds of constant positive sectional curvature to this new metric. Convergence of the volume-normalized flow starting at the given metric is a separate assertion.

See [Hamilton, *Three-manifolds with positive Ricci curvature*, Theorem 1.1](https://doi.org/10.4310/jdg/1214436922) and Bennett Chow and Dan Knopf, *The Ricci Flow: An Introduction*, Chapter 6 (`chapter6.tex`, `Ham3ManTheorem`).

### The volume-normalized solution

From the initial metric the [normalized-flow theorem](https://ricciflow.org/threetheorems/hamilton/lean/normalized-round-convergence.html#classical-flow) gives a unique classical solution at every finite time and exponential convergence to a round metric. The rate can be chosen independently of the order of the spatial derivative. See the [Lean source by the Stacks contributors](https://ricciflow.org/threetheorems/hamilton/lean/NormalizedRoundConvergence.lean) and [the proof guide](https://ricciflow.org/threetheorems/hamilton/lean/proof-guide.html#normalized).
