/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSplitRealization
import RicciFlow.VolumeDichotomy.TangentScaledGaussianSupport

/-! Identify the genuine based support rows using the original split kernel law. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

-- Keep the native support-slice instances during the inclusion identities.
set_option backward.isDefEq.respectTransparency true in
/-- At every original strict-past time, the ambient pointed-past support row
is the actual based factor support row times its Gaussian real coordinate. -/
theorem AncientGaussianSplit.based_row_isometry
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (z : L.factor.Slice ⟨0, by simp⟩)
    (s : (P.pointedPastPair ⟨0, by simp⟩ (L.pole z)).times) :
    ∃ e : WithLp 2 (((L.basedFactor z).flow.Slice ⟨s, s.2.1⟩) × ℝ) ≃ᵢ
        (P.pointedPastPair ⟨0, by simp⟩ (L.pole z)).flow.Slice s,
      ProbabilityMeasure.map
        (tangentProductProbability ((L.basedFactor z).conjugate.probability ⟨s, s.2.1⟩)
          (tangentLineGaussian (Real.toNNReal (-(s : ℝ))))) e =
        (P.pointedPastPair ⟨0, by simp⟩ (L.pole z)).conjugate.probability s := by
  let B := L.basedFactor z
  let A := P.pointedPastPair ⟨0, by simp⟩ (L.pole z)
  let u : B.times := ⟨s, s.2.1⟩
  let v : Iic (0 : ℝ) := ⟨s, s.2.1⟩
  let inc : B.flow.Slice u → L.factor.Slice v := Subtype.val
  let j : A.flow.Slice s → P.Slice v := Subtype.val
  have hinc : Isometry inc := isometry_subtype_coe
  have hj : Isometry j := isometry_subtype_coe
  let α := B.conjugate.probability u
  let β := A.conjugate.probability s
  let k : WithLp 2 (B.flow.Slice u × ℝ) → WithLp 2 (L.factor.Slice v × ℝ) :=
    WithLp.map 2 (Prod.map inc id)
  have hk : Isometry k := Isometry.withLpProdMap (p := 2) hinc isometry_id
  have hkm : Measurable k := hk.continuous.measurable
  have hα : ProbabilityMeasure.map α inc =
      L.factor.kernelProbability v ⟨0, by simp⟩ s.2.2.le z := by
    apply ProbabilityMeasure.toMeasure_injective
    change (α : Measure (B.flow.Slice u)).map inc = _
    exact (ofConjugateHeatFlowSupport_map_probability
      (L.factor.conjugateHeatKernelOfGreatest isGreatest_Iic z) v).trans
        (L.factor.conjugateHeatKernelOfGreatest_probability isGreatest_Iic z v)
  have hβ : (β : Measure (A.flow.Slice s)).map j =
      P.kernel v ⟨0, by simp⟩ s.2.2.le (L.pole z) := by
    exact P.map_pointedPastPair_probability ⟨0, by simp⟩ (L.pole z) s
  let i := (L.identify v) ∘ k
  have hi : Isometry i := (L.identify _).isometry.comp hk
  have hrow : ProbabilityMeasure.map
      (tangentProductProbability α (tangentLineGaussian (Real.toNNReal (-(s : ℝ))))) i =
        ProbabilityMeasure.map β j := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    change (tangentProductProbability α (tangentLineGaussian (Real.toNNReal (-(s : ℝ)))) :
      Measure (WithLp 2 (B.flow.Slice u × ℝ))).map ((L.identify v) ∘ k) = _
    rw [← Measure.map_map (L.identify _).continuous.measurable hkm]
    have hprod := congrArg (fun q : ProbabilityMeasure (WithLp 2 (L.factor.Slice v × ℝ)) =>
      (q : Measure (WithLp 2 (L.factor.Slice v × ℝ))))
      (tangentProductProbability_map α (tangentLineGaussian (Real.toNNReal (-(s : ℝ))))
        hinc.continuous.measurable)
    rw [ProbabilityMeasure.toMeasure_map] at hprod
    rw [hprod, hα]
    rw [hβ]
    simpa only [tangentLineGaussian, tangentGaussianProbability, zero_sub,
      v, AncientGaussianSplit.pole] using
      L.kernel v ⟨0, by simp⟩ s.2.2.le z 0
  let _ : (α : Measure (B.flow.Slice u)).IsOpenPosMeasure :=
    (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (B.fullSupport u)
  let _ : (β : Measure (A.flow.Slice s)).IsOpenPosMeasure :=
    (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (A.fullSupport s)
  exact exists_gaussianSplit_isometryEquiv_of_common_ambient_rows α β
    (Real.toNNReal_pos.mpr (neg_pos.mpr s.2.2)) i j hi hj hrow

end RicciFlow.VolumeDichotomy
