/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentProductCoupling
import RicciFlow.Bamler.MetricFlow.ProductKernel
import RicciFlow.MeasureTheory.MetricVariance.Isometry

/-! A factor inherits concentration from an existing metric flow that realizes
the genuine L² product kernels. The ambient flow and its row identities are
supplied as actual geometric data; arbitrary product flows are not asserted. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F G P : Bamler.MetricFlow.{u} I)

/-- The native product kernel row is exactly the product probability used by
the diagonal comparison coupling. -/
theorem tangentProductProbability_kernelProbability
    (s t : I) (hst : s ≤ t) (x : Bamler.MetricFlow.ProductSlice F G t) :
    (tangentProductProbability (F.kernelProbability s t hst x.fst)
      (G.kernelProbability s t hst x.snd) :
        Measure (Bamler.MetricFlow.ProductSlice F G s)) =
      Bamler.MetricFlow.productKernel F G s t hst x := by
  rw [Bamler.MetricFlow.productKernel_apply]
  rfl

/-- Project the actual product-kernel variance bound to the first factor.
A nonempty second slice is necessary to lift the two terminal points. -/
theorem factor_isHConcentrated_of_productKernel_bound
    {H : ℝ≥0} [∀ t : I, Nonempty (G.Slice t)]
    (hprod : ∀ s t (hst : s ≤ t) (x y : Bamler.MetricFlow.ProductSlice F G t),
      metricVariance (Bamler.MetricFlow.productKernel F G s t hst x)
        (Bamler.MetricFlow.productKernel F G s t hst y) ≤
          edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s))) :
    F.IsHConcentrated H := by
  intro s t hst x y
  classical
  let z : G.Slice t := Classical.ofNonempty
  have hb := hprod s t hst (WithLp.toLp 2 (x,z)) (WithLp.toLp 2 (y,z))
  rw [Bamler.MetricFlow.productKernel_apply, Bamler.MetricFlow.productKernel_apply,
    metricVariance_prod_withLp, tangentProduct_edist_same_second] at hb
  exact (le_add_of_nonneg_right bot_le).trans hb

/-- An actual slice-isometric realization of the product kernels transfers the
ambient H-concentration bound to the factor, including the dimensional H₄ bound. -/
theorem factor_isHConcentrated_of_product_realization
    {H : ℝ≥0} [∀ t : I, Nonempty (G.Slice t)] (hP : P.IsHConcentrated H)
    (ι : ∀ t : I, Bamler.MetricFlow.ProductSlice F G t → P.Slice t)
    (hι : ∀ t, Isometry (ι t))
    (hkernel : ∀ s t (hst : s ≤ t) (x : Bamler.MetricFlow.ProductSlice F G t),
      (Bamler.MetricFlow.productKernel F G s t hst x).map (ι s) =
        P.kernel s t hst (ι t x)) :
    F.IsHConcentrated H := by
  apply factor_isHConcentrated_of_productKernel_bound F G
  intro s t hst x y
  have h := hP s t hst (ι t x) (ι t y)
  rw [← hkernel s t hst x, ← hkernel s t hst y,
    metricVariance_map_isometry _ _ (hι s), (hι t).edist_eq] at h
  exact h

end RicciFlow.VolumeDichotomy
