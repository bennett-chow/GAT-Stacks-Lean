[GAT Stacks Lean](../../README.md) · [Lower-Dimensional Geometric Topology](../../lower-dimensional-geometric-topology/README.md) · [Source credits](../CREDITS.md)

# Smoothability and intersection forms

**Selected results formalized in Lean**  
Bennett Chow and Peng Lu, with supporting code by the DifferentialGeometry and Tau Ceti contributors

Assuming Donaldson diagonalization and the spin 11/8 conjecture, a smoothing of a closed simply connected topological four-manifold forces its intersection form onto the given list. The full converse remains open here.

[Read the Lean source](Continuation/AdmissibleIntersectionForms/Classification.lean#L44)

For an even intersection form, [Rokhlin’s obstruction](Continuation/SmoothRokhlin/Atlas.lean#L14) gives divisibility of the signature by 16.

## Earlier work

The signature calculations use [tensor fibers](Continuation/SignatureTensorFibers/TensorFibers.lean) by Yuan Liao and Jack McCarthy and [exterior algebra](Continuation/DeterminantComparison/Tensor/Exterior/Basic.lean) by Yury Kudryashov. Through DifferentialGeometry, this edition imports [homology code](Continuation/DeterminantComparison/Topology/RealDualCohomology.lean#L1) from the CanonicalTopology project of Ayush Khaitan and its contributors.

The Tau Ceti contributors also supply [Riemannian manifold definitions](Continuation/DiracCurvatureIntegral/BochnerCoordinates.lean#L5).

[Related work](../CREDITS.md#topology-and-index-theory) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Source edition

The recorded toolchain is [leanprover/lean4:v4.36.0-rc1](lean-toolchain). The [Lake manifest](lake-manifest.json) gives the dependency versions. The [source hashes](SHA256SUMS) identify this copy. The [publication record](COMMENT-CHANGES.tsv) identifies comment or notice changes. See the [scope and credits](../CREDITS.md) for upstream work and licensing. This publication adds no new proof verification.
