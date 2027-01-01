[GAT Stacks Lean](../../README.md) · [Gauge Theory](../../gauge-theory/README.md) · [Source credits](../CREDITS.md)

# Donaldson diagonalization

**Complete Lean formalization**

Bennett Chow and Ayush Khaitan

Let a closed oriented simply connected smooth four-manifold have definite intersection form. In some integral basis the form is the identity or its negative. Ayush Khaitan supplied the smooth Gårding estimate. The proof in Stacks also treats the case of a nontrivial fundamental group.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Donaldson) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Donaldson/IndexTheory/Index/S02aAyush.lean#L31-L32) · [Proof guide](https://ricciflow.org/threetheorems/gauge-theory/donaldson/#lean-proof) · [Statement in Stacks](https://ricciflow.org/threetheorems/gauge-theory/donaldson/#lean-simply-connected)

The [formal statement](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Donaldson/IndexTheory/Donaldson/Targets.lean#L38-L45) uses an integral fundamental class and the [intersection form](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Donaldson/IndexTheory/Donaldson/IntegralForm.lean#L39-L50). The Seiberg–Witten argument leads to Elkies’s lattice theorem. The [final analytic step](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Donaldson/IndexTheory/Index/S02aAyush.lean#L19-L32) uses Ayush Khaitan’s estimate. The project reports a check of the simply connected theorem with only `propext`, `Classical.choice` and `Quot.sound`.

## Earlier work

The [free module argument](IndexTheory/Donaldson/PIDFree.lean) is a port of the Tau Ceti contributors’ [proof over a principal ideal domain](https://github.com/TauCetiProject/TauCeti/blob/ded517d0610ae42f20b0103a868c49b4a7f6c6f3/TauCeti/LinearAlgebra/FreeModule/PID.lean). The [multidimensional radial Schwartz lemmas](IndexTheory/Donaldson/External/SpherePacking/ForMathlib/RadialSchwartz/Multidimensional.lean) are due to Sidharth Hariharan, from [Sphere Packing in Lean](https://github.com/math-inc/Sphere-Packing-Lean/tree/1e98fb493088948ca7bbf47d7faed49cc5b39fc4).

Through DifferentialGeometry, this edition imports [homology code](IndexTheory/Index/CechSmallComparison.lean#L2) from the CanonicalTopology project of Ayush Khaitan and its contributors and [DeGiorgi modules](IndexTheory/Index/HermitianSectionH1.lean#L3) from Scott Armstrong and Julia Kempe’s project.

[DifferentialGeometry source notices](https://github.com/qinz1yang/differential-geometry/blob/7db0890ae8b8a4803caf7d81b52bf70c072591c5/NOTICE) · [Related work](../CREDITS.md#topology-and-index-theory) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.35.0-rc3](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
