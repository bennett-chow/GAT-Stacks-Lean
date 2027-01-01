/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSplitRows
import RicciFlow.VolumeDichotomy.TangentSplitFactorLimit

/-! Actual Gaussian support products at a common rescaled negative time. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

-- Preserve the primary native scaled-slice instances during row transport.
set_option backward.isDefEq.respectTransparency true in
/-- At every actual common negative rescaled time, the true ambient pointed
row is a genuine metric-measure Gaussian product with the actual based factor
row. Its Gaussian elapsed time is independent of the scale. -/
theorem AncientGaussianSplit.scaled_based_row_isometry
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (z : L.factor.Slice ⟨0, by simp⟩) (c : ℝ≥0) [NeZero c]
    (t : ℝ) (ht : t < 0)
    (hf : t ∈ (L.scaledBasedFactor z c).times)
    (hp : t ∈ (P.rescaledPointedPair ⟨0, by simp⟩ (L.pole z) c).times) :
    ∃ e : WithLp 2 (((L.scaledBasedFactor z c).flow.Slice ⟨t,hf⟩) × ℝ) ≃ᵢ
        (P.rescaledPointedPair ⟨0, by simp⟩ (L.pole z) c).flow.Slice ⟨t,hp⟩,
      ProbabilityMeasure.map
        (tangentProductProbability ((L.scaledBasedFactor z c).conjugate.probability ⟨t,hf⟩)
          (tangentLineGaussian (Real.toNNReal (-t)))) e =
        (P.rescaledPointedPair ⟨0, by simp⟩ (L.pole z) c).conjugate.probability ⟨t,hp⟩ := by
  let A := P.pointedPastPair ⟨0, by simp⟩ (L.pole z)
  let s : A.times := parabolicPreTime
    (⟨t,hp⟩ : parabolicTimes A.times c (-((c : ℝ) ^ 2 * 0)))
  let u : (L.basedFactor z).times := ⟨s,s.2.1⟩
  let α := (L.basedFactor z).conjugate.probability u
  let β := A.conjugate.probability s
  obtain ⟨e, he⟩ := L.based_row_isometry z s
  have hpre : (s : ℝ) = t / (c : ℝ) ^ 2 := by
    change (t - (-((c : ℝ) ^ 2 * 0))) / (c : ℝ) ^ 2 = _
    simp only [mul_zero, neg_zero, sub_zero]
  have htime : (c : ℝ) ^ 2 * (s : ℝ) = t := by
    rw [hpre, mul_div_cancel₀ _ (sq_scale_pos (c := c)).ne']
  have hτ : c ^ 2 * Real.toNNReal (-(s : ℝ)) = Real.toNNReal (-t) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_pow,
      Real.coe_toNNReal _ (neg_nonneg.mpr s.2.2.le),
      Real.coe_toNNReal _ (neg_nonneg.mpr ht.le)]
    calc (c : ℝ) ^ 2 * -(s : ℝ) = -((c : ℝ) ^ 2 * (s : ℝ)) := by ring
      _ = -t := congrArg Neg.neg htime
  refine ⟨(tangentRescaledSplitIsometry c e).symm, ?_⟩
  have hh := tangent_scaled_gaussian_support_map α β e (Real.toNNReal (-(s : ℝ))) c he
  rw [hτ] at hh
  exact hh

end RicciFlow.VolumeDichotomy
