# Index theorems in dimension four

GAT Stacks · Lean 4.35.0-rc3

The [eight complete Lean formalizations](https://ricciflow.org/threetheorems/lean-proofs/complete.html#index-theorems) give three Euler formulas, three signature formulas, the eta invariant of a spherical space form and the spinᶜ Dirac index. Ayush Khaitan formalized the first seven with supporting code by Bennett Chow and earlier contributors. Bennett Chow formalized the last with code by Ayush Khaitan and a port from the Tau Ceti contributors.

Open https://ricciflow.org/threetheorems/geometric-analysis/index-theorems/lean.html#geometric for the correspondence with the mathematics and the scope of the checks. This source selection covers the local imports of the eight theorems. External packages are fetched on first use. Allow time and disk space for the dependencies.

Use elan and Lake. Work inside Forms or SpinC and retain the supplied manifests. Both projects use DifferentialGeometry 7db0890ae8b8a4803caf7d81b52bf70c072591c5 and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e. Do not combine the two project roots. The build options and the selected entry points differ.

Run these commands in the chosen project directory.

    lake exe cache get
    lake build
    lake env lean Read.lean

To check a single theorem after obtaining the cache, substitute the pair of commands beside its title below for the last two commands above. Each query prints the type and the axioms used. The eight theorem files and three project settings files are unchanged. In each project SHA256SUMS describes the files you received. SHA256SUMS.original records their digests before the small edits below.

## Compatibility with Lean 4.35.0-rc3

The original eight theorem files are unchanged. Four support files in both projects and one additional file in Forms already used the RicciFlow eta integration fixes. These provide the finite-dimensionality of alternating forms locally or allow a deeper instance search at one declaration.

The fresh APS and ALE builds required additional local elaboration fixes in Forms. They give Lean local proofs of finite dimensionality, let it search more deeply for an instance in two declarations, and specify the nonnegativity lemma for the operator norm of a continuous linear map. No mathematical hypothesis or axiom was added. The additional files are listed below.

  - Forms/IndexTheory/Analysis/HodgeLaplacianLocality.lean
  - Forms/IndexTheory/Analysis/OneFormHeatKernel.lean
  - Forms/IndexTheory/Analysis/TwoFormHeatAdjointContinuity.lean
  - Forms/IndexTheory/Analysis/TwoFormHeatHodgeStar.lean
  - Forms/IndexTheory/Analysis/ZeroFormHodgeLocality.lean
  - Forms/IndexTheory/EllReg/FrameRep.lean
  - Forms/IndexTheory/Geometry/APSCylinderUniformBounds.lean
  - Forms/IndexTheory/Geometry/WhitneyAugmentedPairing.lean

Each project includes the exact diffs under changes/. Check this edition from inside either project with shasum -a 256 -c SHA256SUMS. To inspect the archived files in a separate, disposable copy of that project, run git apply -R changes/*.patch and shasum -a 256 -c SHA256SUMS.original. Keep the edition files for the builds above.

If an external DifferentialGeometry module fails to elaborate, the original IndexTheory build provides ten compatibility patches. After Lake has fetched the dependencies, run the following inside the affected project on a system with Python 3, patch, Git and symbolic links.

    python3 scripts/prepare_dependencies.py

Then repeat your Lake build. This optional command checks the revision and source hashes, creates .lake/compatibility-sources and selects that local view through .lake/package-overrides.json. It leaves the upstream checkout alone. See scripts/dependency_repairs/manifest.json for the affected files. The patches modify material from Ziyang Qin’s DifferentialGeometry project. See scripts/dependency_repairs/LICENSE and NOTICE. The short IndexTheory.lean entry points, Targets.txt, Read.lean and Check-*.lean are provided for this edition.


## Forms

IndexTheory dfcd54f12fe96ceabdc1c1e4a336f7662ede4258 · 1182 local modules


### Closed Euler formula

IndexTheory.chernGaussBonnet_closed_curvature

    lake build IndexTheory.Geometry.ClosedChernGaussBonnet
    lake env lean Check-closed.lean

### Euler with boundary

IndexTheory.chernGaussBonnet_compact_domain_curvature

    lake build IndexTheory.Geometry.CompactChernGaussBonnet
    lake env lean Check-boundary.lean

### Euler at infinity

IndexTheory.chernGaussBonnet_ale_finite_ends_curvature

    lake build IndexTheory.Geometry.FiniteALEChernGaussBonnet
    lake env lean Check-ends.lean

### Hirzebruch signature

IndexTheory.DeRham.singularCupPairing_signature_eq_third_integral_pontryaginForm_of_isSingularFundamentalClass

    lake build IndexTheory.DeRham.SingularFundamentalSignature
    lake env lean Check-signature.lean

### Compact APS theorem

IndexTheory.B08.productNeckAPS

    lake build IndexTheory.Geometry.CompactProductNeckAPS
    lake env lean Check-aps.lean

### Signature at infinity

IndexTheory.aleSignatureFormula

    lake build IndexTheory.Geometry.ALESignatureFormula
    lake env lean Check-ale.lean

### Spherical eta

IndexTheory.TwoSidedEta.etaEven_eq_cotangentDefect_rho

    lake build IndexTheory.Geometry.TwoSidedEtaEven
    lake env lean Check-eta.lean

## SpinC

IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252 · 1213 local modules


### Spinᶜ Dirac index

IndexTheory.SpinCIndex.spinC_dirac_index_intersection4

    lake build IndexTheory.SpinCIndex.Integral.Index4
    lake env lean Check-spin.lean

## Earlier work

The [free module argument](SpinC/IndexTheory/Donaldson/PIDFree.lean) is a port of the Tau Ceti contributors’ [proof over a principal ideal domain](https://github.com/TauCetiProject/TauCeti/blob/ded517d0610ae42f20b0103a868c49b4a7f6c6f3/TauCeti/LinearAlgebra/FreeModule/PID.lean). Through DifferentialGeometry, this edition imports [homology code](Forms/IndexTheory/Topology/LefschetzDualityFour.lean#L3) from the CanonicalTopology project of Ayush Khaitan and its contributors and [DeGiorgi modules](SpinC/IndexTheory/Index/HermitianSectionH1.lean#L3) from Scott Armstrong and Julia Kempe’s project.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/7db0890ae8b8a4803caf7d81b52bf70c072591c5/NOTICE) · [Related work](../CREDITS.md#topology-and-index-theory) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source notices

SpinC/IndexTheory/Donaldson/PIDFree.lean contains a port from Tau Ceti. Its original attribution and modification notice are preserved below and in the source. The applicable license is included in SpinC/LICENSE.


Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Narrow port by IndexTheory; upstream commit ded517d0610ae42f20b0103a868c49b4a7f6c6f3.
Original: TauCeti/LinearAlgebra/FreeModule/PID.lean.
Changes: module visibility syntax removed; project namespace added; first theorem renamed.
The proof is retained without mathematical changes.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

