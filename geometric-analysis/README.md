[GAT Stacks Lean](../README.md) · [Geometric Analysis in Stacks](https://ricciflow.org/sitemap/#geometric-analysis)

# Geometric Analysis

## Index theorems in dimension four

A signed count of harmonic forms gives the Euler characteristic when the signs come from degree. For the signature, the signs on middle-dimensional forms come from the Hodge star. On a manifold with boundary one must also account for the boundary data.

**Selected results formalized in Lean**

Ayush Khaitan and Bennett Chow

The Forms project gives the Euler and signature formulas under the geometric hypotheses in the linked declarations. The application must identify the relevant boundary, end and orientation conventions.

[GitHub repository](../projects/IndexTheory/Forms) · [Results in Lean](../declarations.md#index-theorems) · [Proof guide](#cherngaussbonnet) · [Verify locally](../projects/IndexTheory/README.md)

### Chern–Gauss–Bonnet

On a compact domain the boundary term is the pullback of the angular form by the outward normal. It disappears on a closed manifold. On a space with finitely many asymptotically locally Euclidean ends the limiting terms depend on the group orders at infinity.

- [Closed Euler formula](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/60528f683d46d4dfdea0eab9c23a2ae2aa6f7c39/projects/IndexTheory/Forms/IndexTheory/Geometry/ClosedChernGaussBonnet.lean#L55-L62)
- [Euler with boundary](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/60528f683d46d4dfdea0eab9c23a2ae2aa6f7c39/projects/IndexTheory/Forms/IndexTheory/Geometry/CompactChernGaussBonnet.lean#L132-L152)
- [Euler at infinity](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/60528f683d46d4dfdea0eab9c23a2ae2aa6f7c39/projects/IndexTheory/Forms/IndexTheory/Geometry/FiniteALEChernGaussBonnet.lean#L120-L149)

### Signature and the boundary correction

For a closed four-manifold the signature of the cup pairing is one third of the first Pontryagin number. In the boundary formula a spectral correction, the eta invariant, enters. Two spherical links of the same order can have different group actions, so the order alone need not determine this correction.

- [Hirzebruch signature](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/60528f683d46d4dfdea0eab9c23a2ae2aa6f7c39/projects/IndexTheory/Forms/IndexTheory/DeRham/SingularFundamentalSignature.lean#L17-L25)
- [Compact APS theorem](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/60528f683d46d4dfdea0eab9c23a2ae2aa6f7c39/projects/IndexTheory/Forms/IndexTheory/Geometry/CompactProductNeckAPS.lean#L48-L117)
- [Signature at infinity](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/60528f683d46d4dfdea0eab9c23a2ae2aa6f7c39/projects/IndexTheory/Forms/IndexTheory/Geometry/ALESignatureFormula.lean#L45-L73)
- [Spherical eta](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/60528f683d46d4dfdea0eab9c23a2ae2aa6f7c39/projects/IndexTheory/Forms/IndexTheory/Geometry/TwoSidedEtaEven.lean#L430-L460)

The [spinᶜ Dirac index](../gauge-theory/README.md#spinᶜ-dirac-index) uses the signature and has its own project.

### Source credits

The seven Forms theorem files come from revision `dfcd54f12fe96ceabdc1c1e4a336f7662ede4258` of IndexTheory. Ayush Khaitan contributed the seven theorem files and Bennett Chow contributed supporting code. The SpinC project includes code by both authors. Bennett Chow contributed the integral index theorem file at `1e3d52bee7b706c1837b2b17510d2269b178a252`. The public copies reproduce the Stacks Lean 4.35.0-rc3 editions, including their [compatibility changes and original checksums](../projects/IndexTheory/README.md).

The [Tau Ceti contributors](../projects/IndexTheory/SpinC/IndexTheory/Donaldson/PIDFree.lean) provided the free-module proof adapted in SpinC. See the [license](../projects/IndexTheory/SpinC/LICENSE). Both projects rely on [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry/tree/7db0890ae8b8a4803caf7d81b52bf70c072591c5), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c55e6e786f49471c72fbddbec5415808896aec1e) and [Lean](https://github.com/leanprover/lean4).

We thank Ziyang Qin and the DifferentialGeometry contributors. Their [source notices](../projects/IndexTheory/Forms/scripts/dependency_repairs/NOTICE) also credit Álvaro Begué, Joseph Tooby-Smith and the Tau Ceti contributors, Ayush Khaitan and the canonical-topology/Poincare contributors, plby/HopfProblem, the ClassificationOfSurfaces contributors, Steven Sivek and Kai Lam. See the pinned [Forms](../projects/IndexTheory/Forms/lake-manifest.json) and [SpinC](../projects/IndexTheory/SpinC/lake-manifest.json) dependencies.
