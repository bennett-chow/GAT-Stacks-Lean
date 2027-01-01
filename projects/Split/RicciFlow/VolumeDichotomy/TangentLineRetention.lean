/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSplitScaledRows
import RicciFlow.VolumeDichotomy.TangentSplitTranslation

/-! A true ambient tangent retains a metric-measure Gaussian line at an actual
negative slice. The only splitting input is the original global realization. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

-- Keep native source/limit slice structures opaque during the common-limit application.
set_option backward.isDefEq.respectTransparency true in
private theorem tangent_retains_gaussian_line_centered
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (z : L.factor.Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0)
    [∀ n, NeZero (scale n)] {H : ℝ≥0} (hP : P.IsHConcentrated H)
    (hT : P.IsTangentFlowAlong ⟨0, by simp⟩ (L.pole z) T scale) :
    ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), Q.times = Iic (0 : ℝ) ∧
      Q.CompactnessBounds (Iic (0 : ℝ)) H 0 (fun _ => 1) 1 ∧
      ∃ tq : Q.times, ∃ tt : T.times, (tq : ℝ) = tt ∧ (tt : ℝ) < 0 ∧
        ∃ e : WithLp 2 (Q.flow.Slice tq × ℝ) ≃ᵢ T.flow.Slice tt,
          ProbabilityMeasure.map (tangentProductProbability (Q.conjugate.probability tq)
            (tangentLineGaussian (Real.toNNReal (-(tt : ℝ))))) e = T.conjugate.probability tt := by
  obtain ⟨φ,hφ,Q,hQ,hQb,C,hCc,hCs,hB,_⟩ := L.exists_scaledBasedFactor_limit z scale hP
  let scale' := fun n => scale (φ n)
  let _ : ∀ n, NeZero (scale' n) := fun n => inferInstanceAs (NeZero (scale (φ n)))
  let _ : ∀ n, NeZero ((scale ∘ φ) n) :=
    fun n => inferInstanceAs (NeZero (scale (φ n)))
  have hTφ := hT.comp_strictMono hφ
  obtain ⟨D,_,_,_,hA⟩ := hTφ.exists_convergesWithinOnCompacts_of_Iic_subset
    (show Iic (0 : ℝ) ⊆ Iic (0 : ℝ) from Subset.rfl)
  let B := varyingFamily (fun n => L.scaledBasedFactor z (scale (φ n))) Q
  let A := tangentFamily P ⟨0, by simp⟩ (L.pole z) T scale'
  obtain ⟨κ,_,t,_,ht,hqt,htt,hqn,htn,hν,hξ⟩ :=
    exists_common_negative_slice_convergence B A C D ordConnected_Iic ordConnected_Iic
      hB hA (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) ≤ 0)
      (fun s hs => ⟨hs.2.le.trans (by norm_num), hs.2.le.trans (by norm_num)⟩)
  let μ := fun n => (L.scaledBasedFactor z (scale (φ (κ n)))).conjugate.probability ⟨t,hqn n⟩
  let ρ := fun n => (P.rescaledPointedPair ⟨0, by simp⟩ (L.pole z)
    (scale (φ (κ n)))).conjugate.probability ⟨t,htn n⟩
  let ν := Q.conjugate.probability ⟨t,hqt⟩
  let ξ := T.conjugate.probability ⟨t,htt⟩
  have hex (n : ℕ) := L.scaled_based_row_isometry z (scale (φ (κ n))) t ht (hqn n) (htn n)
  choose e he using hex
  let _ : (ν : Measure (Q.flow.Slice ⟨t,hqt⟩)).IsOpenPosMeasure :=
    (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport ⟨t,hqt⟩)
  let _ : (ξ : Measure (T.flow.Slice ⟨t,htt⟩)).IsOpenPosMeasure :=
    (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (T.fullSupport ⟨t,htt⟩)
  let RF := fun n => L.scaledBasedFactor z (scale (φ (κ n)))
  let RP := fun n => P.rescaledPointedPair ⟨0, by simp⟩ (L.pole z) (scale (φ (κ n)))
  -- Supply the actual native slice structures, avoiding reconstruction through
  -- the varying-family aliases at the common-time comparison.
  obtain ⟨E,hE⟩ := @exists_tangentGaussian_isometryEquiv_of_realized_common_limit
    (fun n => (RF n).flow.Slice ⟨t,hqn n⟩)
    (fun n => (RP n).flow.Slice ⟨t,htn n⟩)
    (fun n => (RF n).flow.metric ⟨t,hqn n⟩)
    (fun n => (RF n).flow.complete ⟨t,hqn n⟩)
    (fun n => (RF n).flow.separable ⟨t,hqn n⟩)
    (fun n => (RF n).flow.measurableSpace ⟨t,hqn n⟩)
    (fun n => (RF n).flow.borelSpace ⟨t,hqn n⟩)
    (fun n => (RP n).flow.metric ⟨t,htn n⟩)
    (fun n => (RP n).flow.complete ⟨t,htn n⟩)
    (fun n => (RP n).flow.separable ⟨t,htn n⟩)
    (fun n => (RP n).flow.measurableSpace ⟨t,htn n⟩)
    (fun n => (RP n).flow.borelSpace ⟨t,htn n⟩)
    (Q.flow.Slice ⟨t,hqt⟩) (T.flow.Slice ⟨t,htt⟩)
    (Q.flow.metric ⟨t,hqt⟩) (Q.flow.complete ⟨t,hqt⟩) (Q.flow.separable ⟨t,hqt⟩)
    (Q.flow.measurableSpace ⟨t,hqt⟩) (Q.flow.borelSpace ⟨t,hqt⟩)
    (T.flow.metric ⟨t,htt⟩) (T.flow.complete ⟨t,htt⟩) (T.flow.separable ⟨t,htt⟩)
    (T.flow.measurableSpace ⟨t,htt⟩) (T.flow.borelSpace ⟨t,htt⟩)
    μ ρ ν ξ inferInstance inferInstance (Real.toNNReal (-t))
    (Real.toNNReal_pos.mpr (neg_pos.mpr ht)) e he hν hξ
  exact ⟨Q,hQ,hQb,⟨t,hqt⟩,⟨t,htt⟩,rfl,ht,E,hE⟩

/-- Every genuine ambient tangent of a globally Gaussian-split ancient metric
flow retains an actual Gaussian metric-measure line at some actual negative
time. The pole is arbitrary. Factor H-concentration, actual based support
rescalings, native compactness, common-time extraction, exact Gaussian
transport, support isometries and uniqueness are all derived internally.

`P` is the FULL original ambient flow restricted to the closed past of the
base time; it is not the singleton-terminal based support flow. -/
theorem AncientGaussianSplit.tangent_retains_gaussian_line
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (p : P.Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0)
    [∀ n, NeZero (scale n)] {H : ℝ≥0} (hP : P.IsHConcentrated H)
    (hT : P.IsTangentFlowAlong ⟨0, by simp⟩ p T scale) :
    ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), Q.times = Iic (0 : ℝ) ∧
      Q.CompactnessBounds (Iic (0 : ℝ)) H 0 (fun _ => 1) 1 ∧
      ∃ tq : Q.times, ∃ tt : T.times, (tq : ℝ) = tt ∧ (tt : ℝ) < 0 ∧
        ∃ e : WithLp 2 (Q.flow.Slice tq × ℝ) ≃ᵢ T.flow.Slice tt,
          ProbabilityMeasure.map (tangentProductProbability (Q.conjugate.probability tq)
            (tangentLineGaussian (Real.toNNReal (-(tt : ℝ))))) e = T.conjugate.probability tt := by
  let q := (L.identify ⟨0, by simp⟩).symm p
  have hp : (L.translate q.snd).pole q.fst = p := by
    rw [L.translate_pole]
    change L.identify ⟨0, by simp⟩ q = p
    exact (L.identify _).apply_symm_apply p
  apply tangent_retains_gaussian_line_centered (L.translate q.snd) q.fst T scale hP
  simpa only [hp] using hT

end RicciFlow.VolumeDichotomy
