[GAT Stacks Lean](../../README.md) · [Gauge Theory](../../gauge-theory/README.md) · [Source credits](../CREDITS.md)

# The determinant line of a spinᶜ structure

**Selected results formalized in Lean**  
IndexTheory contributors, including Bennett Chow and Ayush Khaitan

The first Chern class of the determinant line is unchanged under the specified refinement of the covering. The source uses naturality of the Euler class to compare the two constructions.

[Read the Lean source](SpinCIndex/CanonicalDeterminant/SpinCDeterminantIntegralRefinement4.lean#L42)

## Earlier work

The [projective space argument](SpinCIndex/CanonicalDeterminant/IndexTheory/Donaldson/ComplexProjectiveLink.lean) adapts the DifferentialGeometry construction of the sphere quotient. Through DifferentialGeometry, this edition imports [homology code](SpinCIndex/CanonicalDeterminant/IntegralRelativeLowVanishing.lean#L2) from the CanonicalTopology project of Ayush Khaitan and its contributors.

[Related work](../CREDITS.md#topology-and-index-theory) · [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/)

## Sources and scope

The first Chern class constructed from the determinant line is unchanged under the specified refinement of the cover. The argument uses naturality of the Euler class.

This selection supplements the [spinᶜ index library](../Dirac) and uses its [dependency versions](../Dirac/lake-manifest.json). Bennett Chow and Ayush Khaitan contributed to that library. The cover construction also draws on [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry). The source modules here are intended to be read with the index library.

[Source hashes](SHA256SUMS) identify this edition. This publication adds no new proof verification.
