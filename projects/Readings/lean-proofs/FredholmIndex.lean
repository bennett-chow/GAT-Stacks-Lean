/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-! # Indices add, and the real index is twice the complex index

Source: DG Stacks, `gauge-theory/sard-smale/fredholm.html#index` ("indices add", "the real index
is twice the complex index"), used in `gauge-theory/donaldson/spin-c.html`.

For a linear map `f : M → N` over a field (or division ring) `k`, Mathlib's `LinearMap.index` is

  `index f = dim_k ker f - dim_k (N / range f)`,

the dimension of the kernel minus the dimension of the cokernel, as an integer. When the kernel
or the cokernel is infinite dimensional, Mathlib's `finrank` is `0` and the value is junk.

We prove:

1. `index_prodMap`: for `f : M → N`, `g : M' → N'` with finite-dimensional kernels and
   cokernels, the direct sum `f ⊕ g : M × M' → N × N'` has
   `index (f ⊕ g) = index f + index g`. The kernel of `f ⊕ g` is `ker f × ker g` and its
   cokernel is `(N / range f) × (N' / range g)`, so both dimensions add.
2. `index_restrictScalars`: if `L` is a division ring that is an algebra over a field `K`, and
   `f` is `L`-linear, then `f`, viewed as a `K`-linear map, has
   `index_K f = [L : K] · index_L f`. The kernel and cokernel do not change as sets; only their
   dimension is multiplied by `[L : K] = dim_K L` (tower law). No finiteness hypothesis is needed:
   the tower law `dim_K V = [L : K] · dim_L V` holds for Mathlib's `finrank` in every case,
   junk values included.
3. `index_restrictScalars_real`: the special case `K = ℝ`, `L = ℂ`, where `[ℂ : ℝ] = 2`:
   the real index of a complex-linear map is twice its complex index.
4. `index_prodMap_of_isFredholm` and `index_restrictScalars_real_clm`: the same statements for
   continuous linear maps, with Mathlib's `ContinuousLinearMap.IsFredholm` supplying the finite
   dimensionality of kernel and cokernel in the first.
-/

open Module

namespace RicciFlow.Gauge.FredholmIndex

section Prod

variable {k M N M' N' : Type*} [DivisionRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']

/-- The product `p × q` of two finite-dimensional subspaces `p ⊆ M`, `q ⊆ M'` is a subspace of
`M × M'` of dimension `dim p + dim q`. The finiteness of `p` and `q` is used to compute the
dimension of the product `p × q` as a sum. -/
theorem finrank_prod_submodule (p : Submodule k M) (q : Submodule k M')
    [FiniteDimensional k p] [FiniteDimensional k q] :
    finrank k (p.prod q) = finrank k p + finrank k q := by
  -- `p × q → M × M'` is injective with range `p.prod q`.
  have hinj : Function.Injective (p.subtype.prodMap q.subtype) :=
    Prod.map_injective.2 ⟨p.injective_subtype, q.injective_subtype⟩
  have hrange : LinearMap.range (p.subtype.prodMap q.subtype) = p.prod q := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
  rw [← ((LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)).finrank_eq,
    Module.finrank_prod]

/-- The quotient of `N × N'` by a product subspace `p × q` is `(N / p) × (N' / q)`, so its
dimension is `dim (N / p) + dim (N' / q)`. Finite dimensionality of the two quotients is used to
compute the dimension of their product as a sum. -/
theorem finrank_quotient_prod (p : Submodule k N) (q : Submodule k N')
    [FiniteDimensional k (N ⧸ p)] [FiniteDimensional k (N' ⧸ q)] :
    finrank k ((N × N') ⧸ p.prod q) = finrank k (N ⧸ p) + finrank k (N' ⧸ q) := by
  -- The two quotient maps together give a surjection `N × N' → (N / p) × (N' / q)`
  -- with kernel `p × q`.
  have hsurj : Function.Surjective (p.mkQ.prodMap q.mkQ) :=
    Prod.map_surjective.2 ⟨p.mkQ_surjective, q.mkQ_surjective⟩
  have hker : LinearMap.ker (p.mkQ.prodMap q.mkQ) = p.prod q := by
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  rw [((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ hsurj)).finrank_eq, Module.finrank_prod]

/-- **Indices add under direct sums.** For linear maps `f : M → N` and `g : M' → N'` over a
division ring `k`, the direct sum `f ⊕ g : M × M' → N × N'`, `(x, x') ↦ (f x, g x')`, has index
`index (f ⊕ g) = index f + index g`, where `index = dim ker - dim coker`.

The four finite-dimensionality hypotheses say that `f` and `g` have finite-dimensional kernels
and cokernels. They are needed: without them Mathlib's `index` takes a junk value, and the
identity fails, e.g. for `f = 0` on an infinite-dimensional space and `g = 0 : k → 0`. -/
theorem index_prodMap (f : M →ₗ[k] N) (g : M' →ₗ[k] N') [FiniteDimensional k (LinearMap.ker f)]
    [FiniteDimensional k (LinearMap.ker g)] [FiniteDimensional k (N ⧸ LinearMap.range f)]
    [FiniteDimensional k (N' ⧸ LinearMap.range g)] :
    LinearMap.index (LinearMap.prodMap f g) = LinearMap.index f + LinearMap.index g := by
  -- `ker (f ⊕ g) = ker f × ker g` and `range (f ⊕ g) = range f × range g`.
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    LinearMap.index_eq_finrank_sub, LinearMap.ker_prodMap, LinearMap.range_prodMap,
    finrank_prod_submodule, finrank_quotient_prod]
  push_cast
  ring

end Prod

section Tower

variable {K L M N : Type*} [Field K] [DivisionRing L] [Algebra K L]
    [AddCommGroup M] [AddCommGroup N] [Module L M] [Module L N] [Module K M] [Module K N]
    [IsScalarTower K L M] [IsScalarTower K L N]

/-- **Restriction of scalars multiplies the index by the degree.** Let `L` be a division ring
which is an algebra over a field `K`, and let `f : M → N` be `L`-linear, where the `K`-module
structures on `M` and `N` come from `L` (the `IsScalarTower` hypotheses). Then the index of `f`
as a `K`-linear map is `[L : K]` times its index as an `L`-linear map:
`index_K f = (dim_K L) · index_L f`.

The kernel and range of `f` are the same sets over `K` and over `L`; by the tower law each of
the dimensions of kernel and cokernel is multiplied by `dim_K L`. No finiteness hypothesis is
needed, since Mathlib's tower law `Module.finrank_mul_finrank` holds for junk values too. -/
theorem index_restrictScalars (f : M →ₗ[L] N) :
    LinearMap.index (LinearMap.restrictScalars K f) =
      (Module.finrank K L : ℤ) * LinearMap.index f := by
  -- Over `K` the kernel is `ker f` and the cokernel is `N / range f`, with scalars restricted.
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    LinearMap.ker_restrictScalars, LinearMap.range_restrictScalars,
    (Submodule.Quotient.restrictScalarsEquiv K (LinearMap.range f)).finrank_eq]
  -- Tower law for the kernel and the cokernel.
  have h1 := Module.finrank_mul_finrank K L (LinearMap.ker f)
  have h2 := Module.finrank_mul_finrank K L (N ⧸ LinearMap.range f)
  change (finrank K (LinearMap.ker f) : ℤ) - _ = _
  rw [← h1, ← h2]
  push_cast
  ring

end Tower

/-- **The real index is twice the complex index.** For a complex-linear map `f : M → N`, where
the real structures on `M` and `N` are those obtained by restricting complex scalars (the
`IsScalarTower ℝ ℂ` hypotheses), the index of `f` regarded as a real-linear map is twice its
complex index. This is `index_restrictScalars` with `dim_ℝ ℂ = 2`; no finiteness hypothesis is
needed. -/
theorem index_restrictScalars_real {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℂ M]
    [Module ℂ N] [Module ℝ M] [Module ℝ N] [IsScalarTower ℝ ℂ M] [IsScalarTower ℝ ℂ N]
    (f : M →ₗ[ℂ] N) :
    LinearMap.index (LinearMap.restrictScalars ℝ f) = 2 * LinearMap.index f := by
  rw [index_restrictScalars, Complex.finrank_real_complex]
  norm_num

/-- **Indices of Fredholm operators add under direct sums.** If `u : E → F` and `v : E' → F'`
are Fredholm operators between topological vector spaces over a nontrivially normed field `𝕜`
(`ContinuousLinearMap.IsFredholm`), then the index of `u ⊕ v : E × E' → F × F'` is
`index u + index v`. Fredholmness of `u` and `v` is used only through the finite dimensionality
of their kernels and cokernels, which feeds `index_prodMap`. -/
theorem index_prodMap_of_isFredholm {𝕜 E F E' F' : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E']
    [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F'] {u : E →L[𝕜] F} {v : E' →L[𝕜] F'}
    (hu : ContinuousLinearMap.IsFredholm u) (hv : ContinuousLinearMap.IsFredholm v) :
    LinearMap.index (ContinuousLinearMap.prodMap u v).toLinearMap =
      LinearMap.index u.toLinearMap + LinearMap.index v.toLinearMap := by
  have := hu.finite_ker
  have := hu.finite_coker
  have := hv.finite_ker
  have := hv.finite_coker
  exact index_prodMap u.toLinearMap v.toLinearMap

/-- **The real index of a complex-linear continuous operator is twice its complex index.** For a
continuous complex-linear map `u : E → F`, with the real structures obtained by restricting
complex scalars, the index of `u` as a continuous real-linear map is `2 · index u`. No Fredholm
hypothesis is needed: this is `index_restrictScalars_real` applied to the underlying linear map. -/
theorem index_restrictScalars_real_clm {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] [TopologicalSpace F] (u : E →L[ℂ] F) :
    LinearMap.index (ContinuousLinearMap.restrictScalars ℝ u).toLinearMap =
      2 * LinearMap.index u.toLinearMap :=
  index_restrictScalars_real u.toLinearMap

end RicciFlow.Gauge.FredholmIndex
