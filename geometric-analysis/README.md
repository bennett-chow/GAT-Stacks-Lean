[GAT Stacks Lean](../README.md) · [Geometric Analysis in Stacks](https://ricciflow.org/sitemap/#geometric-analysis) · [Acknowledgments](https://ricciflow.org/acknowledgments/#analysis)

# Geometric Analysis

## Index theorems in dimension four

A signed count of harmonic forms gives the Euler characteristic when the signs come from degree. For the signature, the signs on middle-dimensional forms come from the Hodge star. On a manifold with boundary one must also account for the boundary data.

The [eight complete Lean formalizations](https://ricciflow.org/threetheorems/lean-proofs/complete.html#index-theorems) give three Euler formulas, three signature formulas, the eta invariant of a spherical space form and the spinᶜ Dirac index. Ayush Khaitan formalized the first seven with supporting code by Bennett Chow and earlier contributors. Bennett Chow formalized the last with code by Ayush Khaitan and a port from the Tau Ceti contributors.

**Selected results formalized in Lean**

Ayush Khaitan and Bennett Chow

The Forms project gives the Euler and signature formulas under the geometric hypotheses in the linked declarations. The application must identify the relevant boundary, end and orientation conventions.

[GitHub repository](../projects/IndexTheory/Forms) · [Results in Lean](../declarations.md#index-theorems) · [Proof guide](#cherngaussbonnet) · [Verify locally](../projects/IndexTheory/README.md) · [Earlier work](../projects/IndexTheory/README.md#earlier-work)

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

### [Signature eta invariants of spherical space forms](../projects/EtaSignature/README.md)

**Selected results formalized in Lean**

Peng Lu, building on the lens-space calculation by Bennett Chow and the spectral theorem formalized by Ayush Khaitan.

For the right action of the quaternion group of order eight the unreduced eta invariant is 3/4. Grouping the rotations by the cyclic subgroups they generate gives a rational evaluation for general free finite actions when the oriented weights are supplied.

[GitHub repository](../projects/EtaSignature) · [Results in Lean](../declarations.md#signature-eta-invariants) · [Proof guide](https://ricciflow.org/threetheorems/geometric-analysis/index-theorems/signature-end.html#eta-calculations)

### Source credits

The seven Forms theorem files come from revision `dfcd54f12fe96ceabdc1c1e4a336f7662ede4258` of IndexTheory. Ayush Khaitan contributed the seven theorem files and Bennett Chow contributed supporting code. The SpinC project includes code by both authors. Bennett Chow contributed the integral index theorem file at `1e3d52bee7b706c1837b2b17510d2269b178a252`. The public copies reproduce the Stacks Lean 4.35.0-rc3 editions, including their [compatibility changes and original checksums](../projects/IndexTheory/README.md).

The [Tau Ceti contributors](../projects/IndexTheory/SpinC/IndexTheory/Donaldson/PIDFree.lean) provided the free-module proof adapted in SpinC. See the [license](../projects/IndexTheory/SpinC/LICENSE). Both projects rely on [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry/tree/7db0890ae8b8a4803caf7d81b52bf70c072591c5), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c55e6e786f49471c72fbddbec5415808896aec1e) and [Lean](https://github.com/leanprover/lean4).

We thank Ziyang Qin and the DifferentialGeometry contributors. Their [source notices](../projects/IndexTheory/Forms/scripts/dependency_repairs/NOTICE) also credit Álvaro Begué, Joseph Tooby-Smith and the Tau Ceti contributors, Ayush Khaitan and the canonical-topology/Poincare contributors, plby/HopfProblem, the ClassificationOfSurfaces contributors, Steven Sivek and Kai Lam. See the pinned [Forms](../projects/IndexTheory/Forms/lake-manifest.json) and [SpinC](../projects/IndexTheory/SpinC/lake-manifest.json) dependencies.

## Lean sources

The distribution of energy gives a way to estimate the size of a singular set.

### Singular sets of harmonic maps

**Selected results formalized in Lean**  
HarmonicMaps contributors, with Codex and Claude assistance

For stationary maps in the Euclidean setting, the project gives countable rectifiability of the classical strata. The general Riemannian and minimizing-map results require further work.

[GitHub repository](../projects/HarmonicMaps/README.md) · [Source in Lean](../projects/HarmonicMaps/HarmonicMaps/QuantitativeStratification/EuclideanStratumTheorems.lean#L264) · [Earlier work](../projects/HarmonicMaps/README.md#earlier-work)

### Cubical estimates for harmonic maps

**Selected results formalized in Lean**  
HarmonicMaps contributors, with Claude assistance

The faces of small cubes organize the local estimates. This earlier development concerns the approach to Theorem 5.5 of Chow, Jiang and Naber. The full theorem remains open in this edition.

[GitHub repository](../projects/MapEstimates/README.md) · [Source in Lean](../projects/MapEstimates/HarmonicMaps/Geometry/CubicalFaces.lean) · [Earlier work](../projects/MapEstimates/README.md#earlier-work)

### Heat-kernel tensors

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu, with code by Scott Armstrong

Moving the pole of the heat kernel gives a curve of probability measures. The source computes its infinitesimal Wasserstein speed under the stated regularity hypotheses. The stochastic transport application remains separate.

[GitHub repository](../projects/RicciResearch/README.md) · [Source in Lean](../projects/RicciResearch/RicciFlow/HeatTensors/RicciWassersteinSpeed.lean) · [Earlier work](../projects/RicciResearch/README.md#earlier-work)

### Hodge decomposition and index formulas

**Complete Lean formalization**

Ayush Khaitan, with supporting code from the IndexTheory and DifferentialGeometry contributors

On a compact smooth Riemannian manifold without boundary, each real de Rham class has a unique smooth harmonic representative. The proof constructs the Green operator. The decomposition of complex forms by type on a Kähler manifold is a separate step.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Forms) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Forms/IndexTheory/Hodge/SmoothHodgeTheorem.lean#L163-L170) · [Proof guide](https://ricciflow.org/threetheorems/complex-geometry/kahler-geometry/hodge-theory.html#green-proof) · [Positive degrees](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Forms/IndexTheory/Hodge/SmoothHodgeTheorem.lean#L22-L28) · [Degree zero](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Forms/IndexTheory/Hodge/SmoothHodgeTheorem.lean#L32-L37) · [Earlier work](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Forms/README.md#earlier-work)

**Related results**

**Selected results formalized in Lean**  
Ayush Khaitan and Bennett Chow

On a compact Riemannian manifold without boundary a smooth form splits into harmonic, exact and coexact parts. This library also contains the four-dimensional Euler and signature formulas.

[GitHub repository](../projects/Forms/README.md) · [Source in Lean](../projects/Forms/IndexTheory/Hodge/SmoothHodgeTheorem.lean) · [Earlier work](../projects/Forms/README.md#earlier-work)

### Euler characteristic and curvature

**Selected results formalized in Lean**  
IndexTheory contributors, including Ayush Khaitan and Bennett Chow

The closed formula expresses the Euler characteristic as a curvature integral. Applying such a formula on a noncompact end requires control of the boundary contribution.

[GitHub repository](../projects/Cone/README.md) · [Source in Lean](../projects/Cone/IndexTheory/Geometry/ClosedChernGaussBonnet.lean) · [Earlier work](../projects/Cone/README.md#earlier-work)

### Foundations for index calculations

**Outline**  
IndexTheory contributors

This early outline records the ingredients of the index problem. Use the separate index editions for the assembled results.

[GitHub repository](../projects/Index/README.md) · [Source in Lean](../projects/Index/IndexTheory/Skeleton.lean) · [Earlier work](../projects/Index/README.md#earlier-work)

[Source credits and versions](../projects/CREDITS.md)
