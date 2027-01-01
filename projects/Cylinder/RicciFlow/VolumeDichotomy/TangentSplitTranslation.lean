/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSplitRealization

/-! Genuine all-slice translation of the Gaussian coordinate, allowing an
arbitrary original pole in a global split realization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Translation of the actual metric real line. -/
def tangentRealTranslation (a : ℝ) : ℝ ≃ᵢ ℝ where
  toFun z := z + a
  invFun z := z - a
  left_inv z := add_sub_cancel_right z a
  right_inv z := sub_add_cancel z a
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    simp only [Real.dist_eq]
    congr 1
    ring

/-- Global translation preserves the exact original Gaussian kernel law. -/
def AncientGaussianSplit.translate
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P) (a : ℝ) :
    AncientGaussianSplit P where
  factor := L.factor
  identify t := (tangentWithLpProdIsometryEquiv (IsometryEquiv.refl _)
    (tangentRealTranslation a)).trans (L.identify t)
  kernel s t hst x z := by
    let k : WithLp 2 (L.factor.Slice s × ℝ) → WithLp 2 (L.factor.Slice s × ℝ) :=
      WithLp.map 2 (Prod.map id (fun r => r + a))
    have hk : Measurable k := (WithLp.measurable_toLp 2 _).comp
      ((measurable_id.prodMap (by fun_prop)).comp (WithLp.measurable_ofLp 2 _))
    change (tangentProductProbability (L.factor.kernelProbability s t hst x)
      (tangentGaussianProbability z (2 * Real.toNNReal ((t : ℝ) - s))) :
        Measure (WithLp 2 (L.factor.Slice s × ℝ))).map ((L.identify s) ∘ k) =
      P.kernel s t hst (L.identify t (WithLp.toLp 2 (x,z+a)))
    rw [← Measure.map_map (L.identify s).continuous.measurable hk]
    have hprod :
        (tangentProductProbability (L.factor.kernelProbability s t hst x)
          (tangentGaussianProbability z (2 * Real.toNNReal ((t : ℝ) - s))) :
            Measure (WithLp 2 (L.factor.Slice s × ℝ))).map k =
        (tangentProductProbability (L.factor.kernelProbability s t hst x)
          (tangentGaussianProbability (z+a) (2 * Real.toNNReal ((t : ℝ) - s))) :
            Measure (WithLp 2 (L.factor.Slice s × ℝ))) := by
      rw [tangentProductProbability_toMeasure, Measure.map_map hk (WithLp.measurable_toLp 2 _)]
      change ((L.factor.kernelProbability s t hst x : Measure (L.factor.Slice s)).prod
        (gaussianReal z (2 * Real.toNNReal ((t : ℝ) - s)))).map
        ((WithLp.toLp 2) ∘ Prod.map id (fun r => r + a)) = _
      rw [← Measure.map_map (WithLp.measurable_toLp 2 _) (measurable_id.prodMap (by fun_prop)),
        ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
        gaussianReal_map_add_const]
      rfl
    rw [hprod]
    exact L.kernel s t hst x (z+a)

/-- The translated zero-coordinate pole is the original arbitrary-coordinate pole. -/
theorem AncientGaussianSplit.translate_pole
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (z : L.factor.Slice ⟨0, by simp⟩) (a : ℝ) :
    (L.translate a).pole z = L.identify ⟨0, by simp⟩ (WithLp.toLp 2 (z,a)) := by
  change L.identify ⟨0, by simp⟩ (WithLp.toLp 2 (z,0+a)) = _
  rw [zero_add]

end RicciFlow.VolumeDichotomy
