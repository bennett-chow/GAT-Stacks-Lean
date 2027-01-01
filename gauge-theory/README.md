[GAT Stacks Lean](../README.md) · [Gauge Theory in Stacks](https://ricciflow.org/sitemap/#gauge-theory)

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

[GitHub repository](../projects/IndexTheory/SpinC) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/60528f683d46d4dfdea0eab9c23a2ae2aa6f7c39/projects/IndexTheory/SpinC/IndexTheory/SpinCIndex/Integral/Index4.lean#L70-L87) · [Verify locally](../projects/IndexTheory/README.md)

Use the SpinC project for the integral theorem. The [source credits](../geometric-analysis/README.md#source-credits) describe both editions.
