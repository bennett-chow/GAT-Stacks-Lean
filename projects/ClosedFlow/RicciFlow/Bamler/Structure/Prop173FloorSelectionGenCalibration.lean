/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramStepChildren
import RicciFlow.Bamler.Structure.OneCoordinateBandCalibration

/-! # The `l`-row unit band recalibration

Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates`, induction step of
`Prop_Transformation_Theorem`. This file proves `SplitPrefixCalibrationStatementGen`, the
`l`-row form of `one_coordinate_calibrated_subband_gram_error_le`.

Write `Gʷ` for the gradient Gram matrix of `w` and `E := (η⁻¹ - η)⁻¹ ∫∫_η Gʷ - 1`, so that
`|E_ab| ≤ κ / (η⁻¹ - η)`. The normalization reads `A (1 + E) Aᵀ = 1`, which bounds the rows
of `A` and `A Aᵀ - 1` (`calib_rows`). Pointwise `Gʸ - 1 = A (Gʷ - 1) Aᵀ + (A Aᵀ - 1)`, and
the band integrals are split as finite sums.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Finite linear algebra of the normalization -/

private lemma calib_sum_sum_kron {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (i j : Fin l) :
    (∑ a, ∑ b, A i a * A j b * (if a = b then (1 : ℝ) else 0)) = ∑ a, A i a * A j a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma calib_sum_sum_mul {l : ℕ} (u v : Fin l → ℝ) (c : ℝ) :
    (∑ a, ∑ b, u a * v b * c) = (∑ a, u a) * (∑ b, v b) * c := by
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Row bounds from `A (1 + E) Aᵀ = 1` with `|E| ≤ e` entrywise and `l e ≤ 1/2`. -/
private lemma calib_rows {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (E : Fin l → Fin l → ℝ)
    {e : ℝ} (he : 0 ≤ e) (hle : (l : ℝ) * e ≤ 1 / 2) (hE : ∀ a b, |E a b| ≤ e)
    (hN : ∀ i j, (∑ a, ∑ b, A i a * A j b * ((if a = b then (1 : ℝ) else 0) + E a b)) =
      if i = j then 1 else 0) (i j : Fin l) :
    (∑ a, |A i a|) * (∑ b, |A j b|) ≤ 2 * l ∧
      |(∑ a, A i a * A j a) - (if i = j then 1 else 0)| ≤ 2 * l * e := by
  have hcross : ∀ i j, |∑ a, ∑ b, A i a * A j b * E a b| ≤
      (∑ a, |A i a|) * (∑ b, |A j b|) * e := by
    intro i j
    calc |∑ a, ∑ b, A i a * A j b * E a b|
        ≤ ∑ a, ∑ b, |A i a| * |A j b| * e := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hE a b) (by positivity)
      _ = (∑ a, |A i a|) * (∑ b, |A j b|) * e := calib_sum_sum_mul _ _ e
  have hsplit : ∀ i j, (∑ a, A i a * A j a) - (if i = j then 1 else 0) =
      -(∑ a, ∑ b, A i a * A j b * E a b) := by
    intro i j
    have h := hN i j
    simp only [mul_add, Finset.sum_add_distrib, calib_sum_sum_kron] at h
    linarith
  have hS : ∀ i, (∑ a, |A i a|) ^ 2 ≤ 2 * l := by
    intro i
    have h1 := hsplit i i
    simp only [ite_true] at h1
    have h2 := (abs_le.mp (hcross i i)).1
    have hcs : (∑ a, |A i a|) ^ 2 ≤ l * ∑ a, A i a ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |A i a|)
      simpa only [sq_abs, Finset.card_univ, Fintype.card_fin] using this
    have hsq : (∑ a, A i a * A i a) = ∑ a, A i a ^ 2 :=
      Finset.sum_congr rfl fun a _ => (sq (A i a)).symm
    have hR0 : 0 ≤ ∑ a, A i a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h3 : (∑ a, |A i a|) ^ 2 * e ≤ l * (∑ a, A i a ^ 2) * e :=
      mul_le_mul_of_nonneg_right hcs he
    have h4 : (l : ℝ) * e * (∑ a, A i a ^ 2) ≤ 1 / 2 * (∑ a, A i a ^ 2) :=
      mul_le_mul_of_nonneg_right hle hR0
    have hR : (∑ a, A i a ^ 2) ≤ 2 := by
      rw [hsq] at h1
      nlinarith
    calc (∑ a, |A i a|) ^ 2 ≤ l * ∑ a, A i a ^ 2 := hcs
      _ ≤ l * 2 := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg l)
      _ = 2 * l := by ring
  have hSS : (∑ a, |A i a|) * (∑ b, |A j b|) ≤ 2 * l := by
    nlinarith [hS i, hS j, sq_nonneg ((∑ a, |A i a|) - ∑ b, |A j b|)]
  refine ⟨hSS, ?_⟩
  rw [hsplit i j, abs_neg]
  exact (hcross i j).trans (mul_le_mul_of_nonneg_right hSS he)

/-! ## Band integrals of continuous observables -/

section Band
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ} {p : M}
  {J : Set ℝ}

private lemma calib_slice_integrable (hK : IsEvolvingHeatKernel g a b K) (h0b : 0 ≤ b)
    (hJ : J ⊆ Icc a 0) {F : ℝ → M → ℝ}
    (hF : ContinuousOn (fun q : ℝ × M => F q.1 q.2) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) :
    Integrable (F t) (conjugateKernelMeasure g K 0 p t) := by
  have := hK.isProbabilityMeasure_conjugate (hJ ht).1 (hJ ht).2 h0b p
  have hc : ContinuousOn (Function.uncurry F) (J ×ˢ univ) := hF
  exact (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma calib_band_intervalIntegrable (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (ha0 : a < 0) (h0b : 0 ≤ b)
    (hJ : J ⊆ Icc a 0) {F : ℝ → M → ℝ}
    (hF : ContinuousOn (fun q : ℝ × M => F q.1 q.2) (J ×ˢ univ))
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ J) :
    IntervalIntegrable (fun t => ∫ x, F t x ∂conjugateKernelMeasure g K 0 p t) volume c d :=
  ((hK.continuousOn_conjugate_moving_integral hg ha0 h0b p hJ F hF).mono
    hsub).intervalIntegrable_of_Icc hcd

private lemma calib_band_integral_sum (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (ha0 : a < 0) (h0b : 0 ≤ b)
    (hJ : J ⊆ Icc a 0) {ι : Type*} (s : Finset ι) {F : ι → ℝ → M → ℝ}
    (hF : ∀ k, ContinuousOn (fun q : ℝ × M => F k q.1 q.2) (J ×ˢ univ))
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ J) :
    (∫ t in c..d, ∫ x, ∑ k ∈ s, F k t x ∂conjugateKernelMeasure g K 0 p t) =
      ∑ k ∈ s, ∫ t in c..d, ∫ x, F k t x ∂conjugateKernelMeasure g K 0 p t := by
  rw [← intervalIntegral.integral_finsetSum (fun k _ =>
    calib_band_intervalIntegrable hK hg ha0 h0b hJ (hF k) hcd hsub)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hcd] at ht
  exact integral_finsetSum s (fun k _ => calib_slice_integrable hK h0b hJ (hF k) (hsub ht))

private lemma calib_band_integral_double_sum (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (ha0 : a < 0) (h0b : 0 ≤ b)
    (hJ : J ⊆ Icc a 0) {l : ℕ} (r : Fin l → Fin l → ℝ) {F : Fin l → Fin l → ℝ → M → ℝ}
    (hF : ∀ i j, ContinuousOn (fun q : ℝ × M => F i j q.1 q.2) (J ×ˢ univ))
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ J) :
    (∫ t in c..d, ∫ x, ∑ i, ∑ j, r i j * F i j t x ∂conjugateKernelMeasure g K 0 p t) =
      ∑ i, ∑ j, r i j * ∫ t in c..d, ∫ x, F i j t x ∂conjugateKernelMeasure g K 0 p t := by
  refine (calib_band_integral_sum hK hg ha0 h0b hJ Finset.univ
    (F := fun i t x => ∑ j, r i j * F i j t x)
    (fun i => continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hF i j))
    hcd hsub).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (calib_band_integral_sum hK hg ha0 h0b hJ Finset.univ
    (F := fun j t x => r i j * F i j t x)
    (fun j => continuousOn_const.mul (hF i j)) hcd hsub).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [integral_const_mul, intervalIntegral.integral_const_mul]

private lemma calib_band_integral_add_const (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (ha0 : a < 0) (h0b : 0 ≤ b)
    (hJ : J ⊆ Icc a 0) {F : ℝ → M → ℝ}
    (hF : ContinuousOn (fun q : ℝ × M => F q.1 q.2) (J ×ˢ univ))
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ J) (r : ℝ) :
    (∫ t in c..d, ∫ x, (F t x + r) ∂conjugateKernelMeasure g K 0 p t) =
      (∫ t in c..d, ∫ x, F t x ∂conjugateKernelMeasure g K 0 p t) + r * (d - c) := by
  have hc : (∫ t in c..d, ∫ x, (F t x + r) ∂conjugateKernelMeasure g K 0 p t) =
      ∫ t in c..d, ((∫ x, F t x ∂conjugateKernelMeasure g K 0 p t) + r) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hcd] at ht
    have := hK.isProbabilityMeasure_conjugate (hJ (hsub ht)).1 (hJ (hsub ht)).2 h0b p
    dsimp only
    rw [integral_add (calib_slice_integrable hK h0b hJ hF (hsub ht)) (integrable_const r),
      integral_const, probReal_univ, one_smul]
  rw [hc, intervalIntegral.integral_add
    (calib_band_intervalIntegrable hK hg ha0 h0b hJ hF hcd hsub) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma calib_band_integral_mono (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (ha0 : a < 0) (h0b : 0 ≤ b)
    (hJ : J ⊆ Icc a 0) {F G : ℝ → M → ℝ}
    (hF : ContinuousOn (fun q : ℝ × M => F q.1 q.2) (J ×ˢ univ))
    (hG : ContinuousOn (fun q : ℝ × M => G q.1 q.2) (J ×ˢ univ))
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ J)
    (hFG : ∀ t ∈ Icc c d, ∀ x, F t x ≤ G t x) :
    (∫ t in c..d, ∫ x, F t x ∂conjugateKernelMeasure g K 0 p t) ≤
      ∫ t in c..d, ∫ x, G t x ∂conjugateKernelMeasure g K 0 p t :=
  intervalIntegral.integral_mono_on hcd
    (calib_band_intervalIntegrable hK hg ha0 h0b hJ hF hcd hsub)
    (calib_band_intervalIntegrable hK hg ha0 h0b hJ hG hcd hsub) fun t ht =>
      integral_mono (calib_slice_integrable hK h0b hJ hF (hsub ht))
        (calib_slice_integrable hK h0b hJ hG (hsub ht)) fun x => hFG t ht x

end Band

section Unit
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- **The `l`-row unit recalibration** (`SplitPrefixCalibrationStatementGen`). -/
theorem splitPrefixCalibrationStatementGen_holds :
    SplitPrefixCalibrationStatementGen.{u, uE} := by
  intro l η hη θ hθ hθη ε hε
  have hη0 : 0 < η := hη.1
  have hη1 : η < 1 := hη.2.trans (by norm_num)
  have hCpos : 0 < 2 * ((l : ℝ) + 1) * (1 + θ⁻¹) := by positivity
  refine ⟨min θ (min (1 / (2 * ((l : ℝ) + 1))) (ε / (2 * ((l : ℝ) + 1) * (1 + θ⁻¹)))),
    lt_min hθ (lt_min (by positivity) (div_pos hε hCpos)), min_le_left _ _, ?_⟩
  intro κ hκ hκ₁ E H M _ _ _ _ I _ _ _ _ _ _ g K hK hg p w hw A y hy hnorm i j
  have hκθ : κ ≤ θ := hκ₁.trans (min_le_left _ _)
  have hκl : κ ≤ 1 / (2 * ((l : ℝ) + 1)) :=
    hκ₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκC : κ ≤ ε / (2 * ((l : ℝ) + 1) * (1 + θ⁻¹)) :=
    hκ₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθ1 : θ < 1 := hθη.trans_lt hη1
  have hκ1 : κ < 1 := hκθ.trans_lt hθ1
  have hθinv : 1 < θ⁻¹ := (one_lt_inv₀ hθ).mpr hθ1
  have hηinv : 10 < η⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hη0]
    linarith [hη.2]
  have hL1 : 1 ≤ η⁻¹ - η := by linarith
  have hL : 0 < η⁻¹ - η := by linarith
  have hsv : -(θ⁻¹) ≤ -(η⁻¹) := neg_le_neg (inv_anti₀ hθ hθη)
  have hvw : -(η⁻¹) < -η := by linarith
  have hwd : -η ≤ -θ := neg_le_neg hθη
  have hsd : -(θ⁻¹) < -θ := by linarith
  have hstart : splittingStart 0 κ 1 ≤ -(θ⁻¹) := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using
      neg_le_neg (inv_anti₀ hκ hκθ)
  have hend : -θ ≤ splittingEnd 0 κ 1 := by
    simpa only [splittingEnd, one_pow, mul_one, zero_sub] using neg_le_neg hκθ
  have hab : -(κ⁻¹) ≤ splittingStart 0 κ 1 := by
    simp only [splittingStart, one_pow, mul_one, zero_sub, le_refl]
  have hE0 : splittingEnd 0 κ 1 ≤ 0 := by
    simp only [splittingEnd, one_pow, mul_one, zero_sub, neg_nonpos]
    exact hκ.le
  have ha0 : -(κ⁻¹) < 0 := neg_neg_of_pos (inv_pos.mpr hκ)
  have hBJ : Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) ⊆ Icc (-(κ⁻¹)) 0 :=
    Icc_subset_Icc hab hE0
  have hηsub : Icc (-(η⁻¹)) (-η) ⊆ Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) :=
    Icc_subset_Icc (hstart.trans hsv) (hwd.trans hend)
  have hθsub : Icc (-(θ⁻¹)) (-θ) ⊆ Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) :=
    Icc_subset_Icc hstart hend
  have hmetric := hg.contMDiffOn.mono (prod_mono hBJ Subset.rfl)
  let W : Fin l → Fin l → ℝ → M → ℝ := fun a b t x =>
    (g t).inner x (gradientFun (g t) (w a t) x) (gradientFun (g t) (w b t) x)
  have hWc : ∀ a b, ContinuousOn (fun q : ℝ × M => W a b q.1 q.2)
      (Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) ×ˢ univ) := fun a b =>
    gradient_pairing_continuousOn_family g hmetric (w a) (w b) (hw.smooth a) (hw.smooth b)
  have hWδc : ∀ a b, ContinuousOn
      (fun q : ℝ × M => |W a b q.1 q.2 - (if a = b then (1 : ℝ) else 0)|)
      (Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) ×ˢ univ) := fun a b =>
    ((hWc a b).sub continuousOn_const).abs
  -- the gradient of `y` in terms of that of `w`
  have hgrad : ∀ t ∈ Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1), ∀ x i,
      gradientFun (g t) (y i t) x = ∑ a, A i a • gradientFun (g t) (w a t) x := by
    intro t ht x i
    rw [hy i t]
    exact gradientFun_sum_smul (g t) Finset.univ (A i) (fun a _ =>
      (splitting_component_contMDiff (hw.smooth a) ht).mdifferentiableAt (by simp))
  have hYW : ∀ t ∈ Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1), ∀ x i j,
      (g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) =
        ∑ a, ∑ b, A i a * A j b * W a b t x := by
    intro t ht x i j
    rw [hgrad t ht x i, hgrad t ht x j]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      simp only [W]
      ring
  -- the `κ`-strong map keeps its Gram budget on every contained band
  have hweak := hw.isWeakSplittingMap hκ hκ1 one_pos
  have hgramband : ∀ c c', splittingStart 0 κ 1 ≤ c → c ≤ c' → c' ≤ splittingEnd 0 κ 1 →
      ∀ a b, (∫ t in c..c', ∫ x, |W a b t x - (if a = b then 1 else 0)|
        ∂conjugateKernelMeasure g K 0 p t) ≤ κ := by
    intro c c' h1 h2 h3 a b
    have h := hweak.gram_integral_le_subband hK hg hab le_rfl hκ hκ1 one_pos h1 h2 h3 a b
    simpa only [one_pow, mul_one] using h
  -- the `η`-band calibration error `E` of `w`
  have hEm : ∀ a b, |(η⁻¹ - η)⁻¹ * (∫ t in (-(η⁻¹))..(-η), ∫ x, W a b t x
      ∂conjugateKernelMeasure g K 0 p t) - (if a = b then 1 else 0)| ≤ κ / (η⁻¹ - η) := by
    intro a b
    have hm := abs_moving_integral_sub_const_mul_length_le hK hg (hab.trans
      (hstart.trans hsv)) hvw.le (neg_neg_of_pos hη0) le_rfl p (W a b)
      ((hWc a b).mono (prod_mono hηsub Subset.rfl)) (if a = b then 1 else 0)
    rw [show -η - -(η⁻¹) = η⁻¹ - η by ring] at hm
    have key : (η⁻¹ - η)⁻¹ * (∫ t in (-(η⁻¹))..(-η), ∫ x, W a b t x
        ∂conjugateKernelMeasure g K 0 p t) - (if a = b then 1 else 0) =
        (η⁻¹ - η)⁻¹ * ((∫ t in (-(η⁻¹))..(-η), ∫ x, W a b t x
        ∂conjugateKernelMeasure g K 0 p t) - (if a = b then 1 else 0) * (η⁻¹ - η)) := by
      rw [mul_sub, mul_left_comm, inv_mul_cancel₀ hL.ne', mul_one]
    rw [key, abs_mul, abs_of_pos (inv_pos.mpr hL), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hm.trans (hgramband _ _ (hstart.trans hsv) hvw.le
      (hwd.trans hend) a b)) (inv_nonneg.mpr hL.le)
  -- the normalization `A (1 + E) Aᵀ = 1`
  have hYη : ∀ i j, (∫ t in (-(η⁻¹))..(-η), ∫ x,
      (g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
        ∂conjugateKernelMeasure g K 0 p t) =
      ∑ a, ∑ b, A i a * A j b * ∫ t in (-(η⁻¹))..(-η), ∫ x, W a b t x
        ∂conjugateKernelMeasure g K 0 p t := by
    intro i j
    refine (intervalIntegral.integral_congr (g := fun t => ∫ x,
      ∑ a, ∑ b, A i a * A j b * W a b t x ∂conjugateKernelMeasure g K 0 p t)
      fun t ht => ?_).trans ?_
    · rw [uIcc_of_le hvw.le] at ht
      exact integral_congr_ae (Eventually.of_forall fun x => hYW t (hηsub ht) x i j)
    · exact calib_band_integral_double_sum hK hg ha0 le_rfl hBJ
        (fun a b => A i a * A j b) hWc hvw.le hηsub
  have hN : ∀ i j, (∑ a, ∑ b, A i a * A j b * ((if a = b then (1 : ℝ) else 0) +
      ((η⁻¹ - η)⁻¹ * (∫ t in (-(η⁻¹))..(-η), ∫ x, W a b t x
        ∂conjugateKernelMeasure g K 0 p t) - (if a = b then 1 else 0)))) =
      if i = j then 1 else 0 := by
    intro i j
    rw [← hnorm i j, hYη i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hlκ : (l : ℝ) * κ ≤ 1 / 2 := by
    have h1 : (l : ℝ) * κ ≤ ((l : ℝ) + 1) * κ := by nlinarith
    have h2 : ((l : ℝ) + 1) * κ ≤ ((l : ℝ) + 1) * (1 / (2 * ((l : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hκl (by positivity)
    have h3 : ((l : ℝ) + 1) * (1 / (2 * ((l : ℝ) + 1))) = 1 / 2 := by
      field_simp
    linarith
  have he0 : 0 ≤ κ / (η⁻¹ - η) := by positivity
  have heκ : κ / (η⁻¹ - η) ≤ κ := div_le_self hκ.le hL1
  have hle : (l : ℝ) * (κ / (η⁻¹ - η)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left heκ (Nat.cast_nonneg l)).trans hlκ
  obtain ⟨hSS, hPδ⟩ := calib_rows A _ he0 hle hEm hN i j
  -- pointwise `Gʸ - 1 = A (Gʷ - 1) Aᵀ + (A Aᵀ - 1)`
  have hpt : ∀ t ∈ Icc (-(θ⁻¹)) (-θ), ∀ x,
      |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)| ≤
      (∑ a, ∑ b, |A i a| * |A j b| * |W a b t x - (if a = b then 1 else 0)|) +
        |(∑ a, A i a * A j a) - (if i = j then 1 else 0)| := by
    intro t ht x
    rw [hYW t (hθsub ht) x i j]
    have hid : (∑ a, ∑ b, A i a * A j b * W a b t x) - (if i = j then 1 else 0) =
        (∑ a, ∑ b, A i a * A j b * (W a b t x - (if a = b then 1 else 0))) +
          ((∑ a, A i a * A j a) - (if i = j then 1 else 0)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, calib_sum_sum_kron]
      ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    rw [abs_mul, abs_mul]
  have hYc : ContinuousOn (fun q : ℝ × M =>
      |(g q.1).inner q.2 (gradientFun (g q.1) (y i q.1) q.2)
        (gradientFun (g q.1) (y j q.1) q.2) - (if i = j then 1 else 0)|)
      (Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) ×ˢ univ) := by
    have hc : ContinuousOn (fun q : ℝ × M => ∑ a, ∑ b, A i a * A j b * W a b q.1 q.2)
        (Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) ×ˢ univ) :=
      continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
        continuousOn_const.mul (hWc a b)
    refine ((hc.congr fun q hq => ?_).sub continuousOn_const).abs
    exact hYW q.1 hq.1 q.2 i j
  have hSc : ContinuousOn (fun q : ℝ × M =>
      ∑ a, ∑ b, |A i a| * |A j b| * |W a b q.1 q.2 - (if a = b then 1 else 0)|)
      (Icc (splittingStart 0 κ 1) (splittingEnd 0 κ 1) ×ˢ univ) :=
    continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
      continuousOn_const.mul (hWδc a b)
  calc (∫ t in (-(θ⁻¹))..(-θ), ∫ x,
        |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
          (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K 0 p t)
      ≤ ∫ t in (-(θ⁻¹))..(-θ), ∫ x,
          ((∑ a, ∑ b, |A i a| * |A j b| * |W a b t x - (if a = b then 1 else 0)|) +
            |(∑ a, A i a * A j a) - (if i = j then 1 else 0)|)
          ∂conjugateKernelMeasure g K 0 p t :=
        calib_band_integral_mono hK hg ha0 le_rfl hBJ hYc (hSc.add continuousOn_const)
          hsd.le hθsub hpt
    _ = (∫ t in (-(θ⁻¹))..(-θ), ∫ x,
          (∑ a, ∑ b, |A i a| * |A j b| * |W a b t x - (if a = b then 1 else 0)|)
          ∂conjugateKernelMeasure g K 0 p t) +
          |(∑ a, A i a * A j a) - (if i = j then 1 else 0)| * (-θ - -(θ⁻¹)) :=
        calib_band_integral_add_const hK hg ha0 le_rfl hBJ hSc hsd.le hθsub _
    _ = (∑ a, ∑ b, |A i a| * |A j b| * ∫ t in (-(θ⁻¹))..(-θ), ∫ x,
          |W a b t x - (if a = b then 1 else 0)| ∂conjugateKernelMeasure g K 0 p t) +
          |(∑ a, A i a * A j a) - (if i = j then 1 else 0)| * (-θ - -(θ⁻¹)) := by
        rw [calib_band_integral_double_sum hK hg ha0 le_rfl hBJ
          (fun a b => |A i a| * |A j b|) hWδc hsd.le hθsub]
    _ ≤ (∑ a, ∑ b, |A i a| * |A j b| * κ) +
          |(∑ a, A i a * A j a) - (if i = j then 1 else 0)| * (-θ - -(θ⁻¹)) := by
        gcongr with a _ b _
        exact hgramband _ _ hstart hsd.le hend a b
    _ ≤ ε := by
        have hsumκ : (∑ a, ∑ b, |A i a| * |A j b| * κ) =
            (∑ a, |A i a|) * (∑ b, |A j b|) * κ := calib_sum_sum_mul _ _ κ
        rw [hsumκ]
        have h1 : (∑ a, |A i a|) * (∑ b, |A j b|) * κ ≤ 2 * l * κ :=
          mul_le_mul_of_nonneg_right hSS hκ.le
        have hc : |(∑ a, A i a * A j a) - (if i = j then 1 else 0)| ≤ 2 * l * κ :=
          hPδ.trans (mul_le_mul_of_nonneg_left heκ (by positivity))
        have h2 : |(∑ a, A i a * A j a) - (if i = j then 1 else 0)| * (-θ - -(θ⁻¹)) ≤
            2 * l * κ * θ⁻¹ :=
          mul_le_mul hc (by linarith) (by linarith) (by positivity)
        have h3 : 2 * ((l : ℝ) + 1) * (1 + θ⁻¹) * κ =
            2 * l * κ + 2 * l * κ * θ⁻¹ + 2 * κ * (1 + θ⁻¹) := by ring
        have h4 : 0 ≤ 2 * κ * (1 + θ⁻¹) := by positivity
        have h5 : 2 * ((l : ℝ) + 1) * (1 + θ⁻¹) * κ ≤ ε := by
          calc 2 * ((l : ℝ) + 1) * (1 + θ⁻¹) * κ
              ≤ 2 * ((l : ℝ) + 1) * (1 + θ⁻¹) * (ε / (2 * ((l : ℝ) + 1) * (1 + θ⁻¹))) :=
                mul_le_mul_of_nonneg_left hκC hCpos.le
            _ = ε := by field_simp
        linarith

end Unit
end RicciFlow.Bamler.Structure
