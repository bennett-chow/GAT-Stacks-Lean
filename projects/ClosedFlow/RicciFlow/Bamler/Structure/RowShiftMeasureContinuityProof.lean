/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowDiagonalConcentrationProof
import RicciFlow.Bamler.Structure.RowShiftDistanceContinuityProof
import RicciFlow.MeasureTheory.WassersteinOne.Mixture

/-! # Child (B4) of Lemma 19.1: `μ_i` under small backward shifts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_slight_timeshift`, l.7385–7387.
We prove `RowShiftMeasureContinuityStatement` (`RowShiftContinuityChildren.lean`) from the
diagonal concentration (D) `rowDiagonalConcentration` and the distance continuity (B2)
`rowShiftDistanceContinuity`. For `σ' = σ + t ≤ σ`, reproduction gives
`μ_{σ'} = ∫ ν_{x,σ;σ'} dμ_σ(x)`, while `μ_σ = ∫ δ_x dμ_σ(x)`; the convexity of `W_1`
(`wassersteinOnePrimal_mixtures_le_lintegral`) bounds `d_{W_1}^{g_σ}(μ_{σ'}, μ_σ)` by
`sup_x d_{W_1}^{g_σ}(ν_{x,σ;σ'}, δ_x)`, which (B2) and (D) bound by `ε / 2 + C √|t|`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

open RowShiftContinuity

namespace RowShiftMeasureContinuity

/-- `(-T, 0)` is open. -/
theorem isOpen_limitTimes_mc (T : ℝ≥0∞) : IsOpen (limitTimes T) :=
  (isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)

/-- Reading a probability at the row time `σ'` in the row slice at `σ`, through the identity of
`M_i`, moves its transport distance to a point mass by at most the distance distortion. -/
theorem wassersteinOnePrimal_map_sliceId_dirac_le {n : ℕ} [NeZero n] (S : SmoothSeq n)
    (i : ℕ) (σ σ' : limitTimes (S.T i)) {ε' : ℝ}
    (hd : ∀ x y : (S.rowFlow i).Slice σ',
      |dist (sliceId S i σ' σ x) (sliceId S i σ' σ y) - dist x y| ≤ ε')
    (μ : ProbabilityMeasure ((S.rowFlow i).Slice σ')) (y : (S.rowFlow i).Slice σ') :
    wassersteinOnePrimal (μ.map (sliceId S i σ' σ))
        (Measure.dirac (sliceId S i σ' σ y)).toProbabilityMeasure ≤
      wassersteinOnePrimal μ (Measure.dirac y).toProbabilityMeasure + ENNReal.ofReal ε' := by
  rw [wassersteinOnePrimal_comm (μ.map _), wassersteinOnePrimal_comm μ,
    wassersteinOnePrimal_dirac, wassersteinOnePrimal_dirac, toMeasure_map]
  have hpt : ∀ z : (S.rowFlow i).Slice σ',
      edist (sliceId S i σ' σ y) (sliceId S i σ' σ z) ≤ edist y z + ENNReal.ofReal ε' := by
    intro z
    rw [edist_dist, edist_dist]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    linarith [(abs_le.mp (hd y z)).2]
  calc ∫⁻ z, edist (sliceId S i σ' σ y) z ∂(Measure.map (sliceId S i σ' σ) (μ : Measure _))
      = ∫⁻ z, edist (sliceId S i σ' σ y) (sliceId S i σ' σ z) ∂(μ : Measure _) :=
        lintegral_map (continuous_const.edist continuous_id).measurable
          (measurable_sliceId S i σ' σ)
    _ ≤ ∫⁻ z, (edist y z + ENNReal.ofReal ε') ∂(μ : Measure _) := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- The mixture step: if every kernel row `ν_{y,σ;σ'}`, read at `σ`, is within `c` of `δ_y`,
then `μ_{σ'}`, read at `σ`, is within `c` of `μ_σ`. -/
theorem wassersteinOnePrimal_map_probability_le {n : ℕ} [NeZero n] (S : SmoothSeq n)
    (i : ℕ) (σ σ' : limitTimes (S.T i)) (h : σ' ≤ σ) (c : ℝ≥0∞)
    (hc : ∀ y : (S.rowFlow i).Slice σ,
      wassersteinOnePrimal (((S.rowFlow i).kernelProbability σ' σ h y).map (sliceId S i σ' σ))
        (Measure.dirac y).toProbabilityMeasure ≤ c) :
    wassersteinOnePrimal (((S.μ i).probability σ').map (sliceId S i σ' σ))
        ((S.μ i).probability σ) ≤ c := by
  let G := S.rowFlow i
  let κ : Kernel (G.Slice σ) (G.Slice σ) := (G.kernel σ' σ h).map (sliceId S i σ' σ)
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ (measurable_sliceId S i σ' σ)
  have hL : ((S.μ i).probability σ').map (sliceId S i σ' σ) =
      (κ ∘ₘ ((S.μ i).probability σ : Measure (G.Slice σ))).toProbabilityMeasure := by
    apply Subtype.ext
    change Measure.map (sliceId S i σ' σ) ((S.μ i).probability σ' : Measure (G.Slice σ')) =
      κ ∘ₘ ((S.μ i).probability σ : Measure (G.Slice σ))
    rw [(S.μ i).reproduction σ' σ h, Measure.map_comp _ _ (measurable_sliceId S i σ' σ)]
  have hR : (S.μ i).probability σ =
      ((Kernel.id : Kernel (G.Slice σ) (G.Slice σ)) ∘ₘ
        ((S.μ i).probability σ : Measure (G.Slice σ))).toProbabilityMeasure := by
    apply Subtype.ext
    change ((S.μ i).probability σ : Measure (G.Slice σ)) = Kernel.id ∘ₘ _
    rw [Measure.id_comp]
  have key := wassersteinOnePrimal_mixtures_le_lintegral ((S.μ i).probability σ) κ Kernel.id
  rw [← hL, ← hR] at key
  refine key.trans ?_
  refine (lintegral_mono fun y => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have h1 : (κ y).toProbabilityMeasure = (G.kernelProbability σ' σ h y).map (sliceId S i σ' σ) :=
    Subtype.ext (Kernel.map_apply _ (measurable_sliceId S i σ' σ) y)
  have h2 : ((Kernel.id : Kernel (G.Slice σ) (G.Slice σ)) y).toProbabilityMeasure =
      (Measure.dirac y).toProbabilityMeasure :=
    Subtype.ext (Kernel.id_apply y)
  rw [h1, h2]
  exact hc y

end RowShiftMeasureContinuity

open RowShiftMeasureContinuity

/-- **Child (B4) of Lemma 19.1** (Bamler III, `Lem_slight_timeshift`, l.7385–7387). Take the
window `[a - ρ/2, b]` with room below `[a, b]`, the constant `C` of (D) on it, `η₂` of (B2) at
`ε / 2`, and `η ≤ ρ / 2, η₂` with `C √η ≤ ε / 2`; then mix over `μ_σ`. -/
theorem rowShiftMeasureContinuity : RowShiftMeasureContinuityStatement := by
  intro n _ S i a b ε hab hε
  by_cases hab' : a ≤ b
  swap
  · exact ⟨1, one_pos, fun t _ _ σ _ hσ => (hab' (hσ.1.trans hσ.2)).elim⟩
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_limitTimes_mc (S.T i)) a (hab ⟨le_rfl, hab'⟩)
  have hwin : Icc (a - ρ / 2) b ⊆ limitTimes (S.T i) := by
    intro σ hσ
    rcases le_or_gt a σ with h | h
    · exact hab ⟨h, hσ.2⟩
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hσ.1]
  obtain ⟨C, hC, hDC⟩ := rowDiagonalConcentration S i (a - ρ / 2) b hwin
  obtain ⟨η₂, hη₂, hd⟩ := rowShiftDistanceContinuity S i a b (ε / 2) hab (by positivity)
  have hC1 : 0 < C + 1 := by linarith
  have hq : 0 < ε / (2 * (C + 1)) := div_pos hε (by linarith)
  set δ : ℝ := (ε / (2 * (C + 1))) ^ 2
  have hδpos : 0 < δ := pow_pos hq 2
  refine ⟨min (min (ρ / 2) η₂) δ, lt_min (lt_min (by positivity) hη₂) hδpos, ?_⟩
  intro t ht ht0 σ σ' hσ hσ'
  have htρ : -(ρ / 2) < t :=
    lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) ht
  have ht₂ : -η₂ < t :=
    lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) ht
  have htδ : -t ≤ δ := by
    have := lt_of_le_of_lt (neg_le_neg (min_le_right (min (ρ / 2) η₂) δ)) ht
    linarith
  have hsq : Real.sqrt (-t) ≤ ε / (2 * (C + 1)) :=
    calc Real.sqrt (-t) ≤ Real.sqrt δ := Real.sqrt_le_sqrt htδ
      _ = ε / (2 * (C + 1)) := Real.sqrt_sq hq.le
  have hCs : C * Real.sqrt (-t) ≤ ε / 2 :=
    calc C * Real.sqrt (-t) ≤ (C + 1) * Real.sqrt (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hsq hC1.le
      _ = ε / 2 := by field_simp
  have hCt : 0 ≤ C * Real.sqrt (-t) := mul_nonneg hC (Real.sqrt_nonneg _)
  have hε2 : 0 ≤ ε / 2 := by positivity
  have hσ'w : (σ' : ℝ) ∈ Icc (a - ρ / 2) b := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hσw : (σ : ℝ) ∈ Icc (a - ρ / 2) b := ⟨by linarith [hσ.1], hσ.2⟩
  have hσ'σ : σ' ≤ σ := by
    change (σ' : ℝ) ≤ σ
    linarith
  refine wassersteinOnePrimal_map_probability_le S i σ σ' hσ'σ _ (fun y => ?_)
  refine (wassersteinOnePrimal_map_sliceId_dirac_le S i σ σ' (hd t ht₂ ht0 σ σ' hσ hσ')
    ((S.rowFlow i).kernelProbability σ' σ hσ'σ y) (sliceId S i σ σ' y)).trans ?_
  calc _ ≤ ENNReal.ofReal (C * Real.sqrt (-t)) + ENNReal.ofReal (ε / 2) := by
        refine add_le_add ((hDC σ' σ hσ'σ hσ'w hσw y).trans (ENNReal.ofReal_le_ofReal ?_)) le_rfl
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC
        linarith
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hCt hε2]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end RicciFlow.Bamler.Structure
