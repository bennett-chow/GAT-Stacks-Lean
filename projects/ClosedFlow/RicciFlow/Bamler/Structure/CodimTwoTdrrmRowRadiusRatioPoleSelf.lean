/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioPole

/-! # Almost selfsimilarity of the poles at a fixed scale (a RowRadiusRatio′ child)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_NN_almost_constant_selfsimilar`
and the Claim `eq_tdrrm_q_bound` (line 5811).

`codimTwoTdrrmRatioPoleSelfsimilarScale` proves
`CodimTwoTdrrmRatioPoleSelfsimilarScaleStatementGen E n` (`CodimTwoTdrrmRowRadiusRatioPole.lean`).
For a fixed scale `r > 0` and tolerance `δ' ∈ (0, 1)`, on late rows (`δᵢ < κ`):

* the band `[T - δ'⁻¹ r², T - δ' r²]` lies in `[T - δᵢ⁻¹, T - δᵢ]` and the time domain contains
  `[T - δ'⁻¹ r², T]`;
* the tensor error is scale invariant, so it is `≤ δᵢ ≤ δ'`;
* the scalar error anchored at `𝒩(r²)` is at most `δᵢ + |𝒩(1) - 𝒩(r²)|` (the conjugate kernel
  is a probability measure), and `|𝒩(1) - 𝒩(r²)| ≤ 2 δᵢ (1 + Y'/ε)`,
  `ε = min (1/2) (min r² r⁻²)`, `Y' = max Y 0`
  (`IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le`); so it is `≤ δᵢ M ≤ δ'`;
* the floor `-δᵢ ≥ -δ' r⁻²`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- `∫ |f - b| ≤ ∫ |f - a| + |a - b|` for a probability measure, in `ℝ≥0∞`. -/
theorem lintegral_ofReal_abs_sub_le_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : IsProbabilityMeasure μ) (f : α → ℝ) (a b : ℝ) :
    ∫⁻ x, ENNReal.ofReal |f x - b| ∂μ ≤
      ∫⁻ x, ENNReal.ofReal |f x - a| ∂μ + ENNReal.ofReal |a - b| := by
  calc ∫⁻ x, ENNReal.ofReal |f x - b| ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal |f x - a| + ENNReal.ofReal |a - b|) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le (f x) a b)
    _ = ∫⁻ x, ENNReal.ofReal |f x - a| ∂μ + ENNReal.ofReal |a - b| := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **The pole selfsimilarity child of RowRadiusRatio′, proved.** -/
theorem codimTwoTdrrmRatioPoleSelfsimilarScale {n : ℕ} :
    CodimTwoTdrrmRatioPoleSelfsimilarScaleStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss r hr δ' hδ'
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set m : ℝ := min (r ^ 2) (r ^ 2)⁻¹ with hm
  have hm0 : 0 < m := lt_min hr2 (inv_pos.mpr hr2)
  set ε : ℝ := min (1 / 2) m with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) hm0
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hεr : ε ≤ r ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεri : r ^ 2 ≤ ε⁻¹ :=
    (le_inv_comm₀ hε0 hr2).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hεi1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  set Y' : ℝ := max Y 0 with hY'
  have hY'0 : 0 ≤ Y' := le_max_right _ _
  set M : ℝ := 3 + 2 * Y' / ε with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2 * Y' / ε := by positivity
    linarith
  have hM0 : 0 < M := by linarith
  set κ : ℝ := min (δ' * m) (min ε (δ' / M)) with hκ
  have hκ0 : 0 < κ := lt_min (mul_pos hδ'.1 hm0) (lt_min hε0 (div_pos hδ'.1 hM0))
  filter_upwards [hss, hδ.eventually (gt_mem_nhds hκ0)] with i hi hδi
  set Z := X i with hZ
  set d := δ i with hd
  have hd0 : 0 < d := hi.epsilon_pos
  have hdm : d ≤ δ' * m := hδi.le.trans (min_le_left _ _)
  have hdε : d ≤ ε := hδi.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdM : d * M ≤ δ' := by
    have h : d ≤ δ' / M := hδi.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hM0] at h
  have hdδ' : d ≤ δ' := (le_mul_of_one_le_right hd0.le hM1).trans hdM
  have hdr2 : d ≤ δ' * r ^ 2 :=
    hdm.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ'.1.le)
  have hdri : d ≤ δ' * (r ^ 2)⁻¹ :=
    hdm.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ'.1.le)
  -- the bands
  have hkey : δ'⁻¹ * r ^ 2 ≤ d⁻¹ := by
    have h1 : r ^ 2 * d ≤ δ' := by
      calc r ^ 2 * d ≤ r ^ 2 * (δ' * (r ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hdri hr2.le
        _ = δ' := by field_simp
    have h2 : δ'⁻¹ * r ^ 2 * d ≤ 1 := by
      calc δ'⁻¹ * r ^ 2 * d = δ'⁻¹ * (r ^ 2 * d) := by ring
        _ ≤ δ'⁻¹ * δ' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ'.1.le)
        _ = 1 := inv_mul_cancel₀ hδ'.1.ne'
    rwa [← le_div_iff₀ hd0, one_div] at h2
  have hstart : splittingStart Z.T d 1 ≤ splittingStart Z.T δ' r := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hend : splittingEnd Z.T δ' r ≤ splittingEnd Z.T d 1 := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hband : Icc (splittingStart Z.T δ' r) (splittingEnd Z.T δ' r) ⊆
      Icc (splittingStart Z.T d 1) (splittingEnd Z.T d 1) := Icc_subset_Icc hstart hend
  -- the flow data on the unit band
  have hwin := hi.time_domain
  have hstartT : splittingStart Z.T d 1 < Z.T := by
    simp only [splittingStart, one_pow, mul_one]
    have := inv_pos.mpr hd0
    linarith
  have hK := Z.kernel _ _ hstartT hwin
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn Z.flow.metric_local_extension hwin
  have hflow : Ioo (splittingStart Z.T d 1) Z.T ⊆ Z.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hwin)).trans Z.regular
  have hS : IsSolutionOn Z.S := Z.flow.isSolutionOn_of_ordConnected Z.interval hstartT hwin
  have hanchor : -Y' ≤ pointedNashEntropy Z.S.family.metric Z.K (Z.T - 1 ^ 2) Z.T Z.p := by
    rw [one_pow]
    have h : -Y' ≤ -Y := neg_le_neg (le_max_left _ _)
    exact h.trans Z.entropy
  have hosc := hi.pointedNashEntropy_oscillation_le hS hK hg le_rfl le_rfl hflow hwin hdε hY'0
    hanchor (τ₀ := 1 ^ 2) (τ₁ := r ^ 2)
    ⟨by rw [one_pow, mul_one]; exact hε1, by rw [one_pow, mul_one]; exact hεi1⟩
    ⟨by rw [one_pow, mul_one]; exact hεr, by rw [one_pow, mul_one]; exact hεri⟩
  have hMd : d + 2 * d * (1 + Y' / ε) = d * M := by
    rw [hM]
    ring
  refine ⟨hδ'.1, hδ'.2, hr, (Icc_subset_Icc hstart le_rfl).trans hwin, ?_, ?_, ?_⟩
  · exact (lintegral_mono_set hband).trans
      (hi.tensor_error.trans (ENNReal.ofReal_le_ofReal hdδ'))
  · intro t ht
    have h1 := hi.scalar_error t (hband ht)
    have hP := hK.isProbabilityMeasure_conjugate (hband ht).1
      ((hband ht).2.trans (splitting_time_order hd0 hi.epsilon_lt_one one_pos).2.le) le_rfl Z.p
    unfold selfsimilarScalarError at h1 ⊢
    refine (lintegral_ofReal_abs_sub_le_add _ hP _
      (pointedNashEntropy Z.S.family.metric Z.K (Z.T - 1 ^ 2) Z.T Z.p) _).trans ?_
    calc _ ≤ ENNReal.ofReal d + ENNReal.ofReal (2 * d * (1 + Y' / ε)) :=
          add_le_add h1 (ENNReal.ofReal_le_ofReal hosc)
      _ = ENNReal.ofReal (d + 2 * d * (1 + Y' / ε)) :=
          (ENNReal.ofReal_add hd0.le (by positivity)).symm
      _ ≤ ENNReal.ofReal δ' := ENNReal.ofReal_le_ofReal (by rw [hMd]; exact hdM)
  · intro t ht x
    have h := hi.scalar_lower t (hband ht) x
    simp only [inv_one, one_pow, mul_one] at h
    have hl : -δ' * r⁻¹ ^ 2 ≤ -d := by
      rw [inv_pow]
      linarith
    exact hl.trans h

end RicciFlow.Bamler.Structure
