[GAT Stacks Lean](../README.md) · [Gauge Theory in Stacks](https://ricciflow.org/sitemap/#gauge-theory) · [Acknowledgments](https://ricciflow.org/acknowledgments/#indices)

# Gauge Theory

The index of the positive spinᶜ Dirac operator is the complex dimension of its kernel minus the complex dimension of the kernel of its adjoint. An index formula computes this integer from topological data.

## Spinᶜ Dirac index

On a closed oriented smooth four-manifold with a spinᶜ structure, let $c$ be the first Chern class of the determinant line. Write $Q$ for the intersection pairing and $\sigma$ for its signature. The index $k$ satisfies

$$
8k=Q(c,c)-\sigma.
$$

Since $k$ is integral, $Q(c,c)$ and $\sigma$ agree modulo eight. The [signature formula](../geometric-analysis/README.md#signature-and-the-boundary-correction) gives another way to compute the signature.

**Complete Lean formalization**

Bennett Chow, with code by Ayush Khaitan and a [port from the Tau Ceti contributors](../projects/IndexTheory/SpinC/IndexTheory/Donaldson/PIDFree.lean)

[GitHub repository](../projects/IndexTheory/SpinC) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/60528f683d46d4dfdea0eab9c23a2ae2aa6f7c39/projects/IndexTheory/SpinC/IndexTheory/SpinCIndex/Integral/Index4.lean#L70-L87) · [Verify locally](../projects/IndexTheory/README.md) · [Earlier work](../projects/IndexTheory/README.md#earlier-work)

Use the SpinC project for the integral theorem. The [source credits](../geometric-analysis/README.md#source-credits) describe both editions.

## Lean sources

The intersection form of a smooth four-manifold constrains the elliptic operators it can carry.

### Donaldson diagonalization

**Complete Lean formalization**

Bennett Chow and Ayush Khaitan

Let a closed oriented simply connected smooth four-manifold have definite intersection form. In some integral basis the form is the identity or its negative. Ayush Khaitan supplied the smooth Gårding estimate. The proof in Stacks also treats the case of a nontrivial fundamental group.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Donaldson) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/ac4d56a7302456810d0f792b8e7d81609f13709f/projects/Donaldson/IndexTheory/Index/S02aAyush.lean#L31-L32) · [Proof guide](https://ricciflow.org/threetheorems/gauge-theory/donaldson/#lean-proof) · [Statement in Stacks](https://ricciflow.org/threetheorems/gauge-theory/donaldson/#lean-simply-connected) · [Earlier work](../projects/Donaldson/README.md#earlier-work)

### The smooth Gårding estimate

**Selected results formalized in Lean**  
Ayush Khaitan and Bennett Chow

An estimate on smooth sections is the starting point for passage to the completed spaces in the diagonalization argument.

[GitHub repository](../projects/Diagonal/README.md) · [Source in Lean](../projects/Diagonal/IndexTheory/Index.lean) · [Earlier work](../projects/Diagonal/README.md#earlier-work)

### Fredholm orientation

**Selected results formalized in Lean**  
IndexTheory contributors

The kernel and cokernel of a Fredholm operator determine a real determinant line. The source develops the orientation data needed for families.

[GitHub repository](../projects/Orientation/README.md) · [Source in Lean](../projects/Orientation/IndexTheory/FredholmOrientation.lean) · [Earlier work](../projects/Orientation/README.md#earlier-work)

### The spinᶜ Dirac index in dimension four

**Selected results formalized in Lean**  
Bennett Chow and Ayush Khaitan

For a closed oriented spinᶜ four-manifold the intersection form, determinant class and signature determine the index. Keep this development separate from the selected eight-result edition.

[GitHub repository](../projects/Dirac/README.md) · [Source in Lean](../projects/Dirac/IndexTheory/SpinCIndex/Integral/Index4.lean) · [Earlier work](../projects/Dirac/README.md#earlier-work)

[Source credits and versions](../projects/CREDITS.md)

## The determinant line of a spinᶜ structure

**Selected results formalized in Lean**  
IndexTheory contributors, including Bennett Chow and Ayush Khaitan

The first Chern class of the determinant line is unchanged under the specified refinement of the covering. The source uses naturality of the Euler class to compare the two constructions.

[GitHub repository](../projects/Determinant/README.md) · [Source in Lean](../projects/Determinant/SpinCIndex/CanonicalDeterminant/SpinCDeterminantIntegralRefinement4.lean#L42) · [Earlier work](../projects/Determinant/README.md#earlier-work)
