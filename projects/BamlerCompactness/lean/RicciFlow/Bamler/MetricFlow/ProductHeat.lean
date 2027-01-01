/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductKernel
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-!
# Products of forward heat flows (kernel-level journal Proposition 3.39(a))

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.39(a) (p. 1157): if `(u_t)` and `(v_t)` are heat flows on `𝒳¹` and `𝒳²`, then
`(u_t v_t)` is a heat flow on the Cartesian product `𝒳¹²`.

This file proves the kernel-level content for the product kernels
`ν¹_{x₁;s} ⊗ ν²_{x₂;s}` on the Euclidean product slices:
- the product function `u_s(y₁) v_s(y₂)` is integrable against every product kernel row;
- it reproduces: `u_t(x₁) v_t(x₂) = ∫ u_s(y₁) v_s(y₂) d(ν¹_{x₁;s} ⊗ ν²_{x₂;s})(y₁, y₂)`.

The heat flows may be unbounded. Integrability comes from their own rowwise integrability, with
no boundedness assumption.

**Partial support only.** The product is not yet a `MetricFlow`, because its Gaussian
regularization law is open (see `ProductKernel.lean`). These results are therefore not packaged
as a `HeatFlow` on a product flow.
-/

open MeasureTheory ProbabilityTheory

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ} {F G : MetricFlow.{u} I}

/-- The product `u_t(x₁) v_t(x₂)` of two heat flows, on the Euclidean product slice. -/
def HeatFlow.prod (u : F.HeatFlow) (v : G.HeatFlow) (t : I) : ProductSlice F G t → ℝ :=
  fun x => u.value t x.fst * v.value t x.snd

@[simp] theorem HeatFlow.prod_apply (u : F.HeatFlow) (v : G.HeatFlow) (t : I)
    (x : ProductSlice F G t) : u.prod v t x = u.value t x.fst * v.value t x.snd := rfl

/-- The product of two heat flows is integrable against every product kernel row. -/
theorem HeatFlow.integrable_prod_productKernel (u : F.HeatFlow) (v : G.HeatFlow) (s t : I)
    (hst : s ≤ t) (x : ProductSlice F G t) :
    Integrable (u.prod v s) (productKernel F G s t hst x) := by
  rw [productKernel_apply, integrable_map_equiv]
  exact (u.integrable s t hst x.fst).mul_prod (v.integrable s t hst x.snd)

/-- Products of heat flows reproduce under the product kernels: the kernel-level content of
journal Proposition 3.39(a). -/
theorem HeatFlow.prod_reproduction (u : F.HeatFlow) (v : G.HeatFlow) (s t : I) (hst : s ≤ t)
    (x : ProductSlice F G t) :
    u.prod v t x = ∫ y, u.prod v s y ∂productKernel F G s t hst x := by
  rw [productKernel_apply, integral_map_equiv]
  change _ = ∫ p : F.Slice s × G.Slice s, u.value s p.1 * v.value s p.2 ∂_
  rw [integral_prod_mul, ← u.reproduction, ← v.reproduction, HeatFlow.prod_apply]

end Bamler.MetricFlow
