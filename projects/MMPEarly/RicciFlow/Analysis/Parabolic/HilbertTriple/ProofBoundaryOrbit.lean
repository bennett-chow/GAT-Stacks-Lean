/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ProofModels

/-! The infinite-dimensional boundary model is built as an absolutely convergent series in
native timeL2. Its dual primitive is constructed from that actual L2 derivative. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Pro.HilbertTriple.Models
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- The decay rate is exactly reciprocal to the squared inclusion weight. -/
theorem weight_sq_rate (n : ℕ) : weight n ^ 2 * (4 : ℝ) ^ n = 1 := by
  unfold weight
  rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
  norm_num

/-- The actual damping coordinate is smooth, hence continuous on the original time line. -/
@[fun_prop] theorem damping_continuous (n : ℕ) : Continuous (fun t : ℝ => damping t n) := by
  unfold damping
  fun_prop

/-- Actual scalar primitive of the positive decay profile. -/
theorem decay_integral (a : ℝ) (ha : a ≠ 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-a * s)) = (1 - Real.exp (-a * t)) / a := by
  have hd (s : ℝ) : HasDerivAt (fun r => -Real.exp (-a * r) / a)
      (Real.exp (-a * s)) s := by
    have hbase : HasDerivAt (fun r : ℝ => Real.exp (-a * r))
        (Real.exp (-a * s) * (-a)) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (-a)).exp
    convert hbase.neg.div_const a using 1
    field_simp
  have hi : IntervalIntegrable (fun s => Real.exp (-a * s)) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi
  rw [he]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- One actual smooth coordinate mode as a native L2 curve. -/
def orbitMode (n : ℕ) : timeL2 SeqH 1 :=
  ofContinuousOn (f := fun t => lp.single 2 n (damping t n)) (by
    exact (lp.isometry_single (E := fun _ : ℕ => ℝ) n).continuous.comp_continuousOn
      (by fun_prop))

/-- Almost-everywhere representative of one actual mode. -/
theorem orbitMode_coe (n : ℕ) : orbitMode n =ᵐ[timeMeasure 1]
    (fun t => lp.single 2 n (damping t n)) := coeFn_ofContinuousOn _

/-- Each mode has the exact integrated square norm. -/
theorem orbitMode_norm_sq (n : ℕ) :
    ‖orbitMode n‖ ^ 2 = (1 - Real.exp (-(2 * (4 : ℝ) ^ n))) / (2 * (4 : ℝ) ^ n) := by
  rw [norm_sq_eq_integral]
  change (∫ t, ‖orbitMode n t‖ ^ 2 ∂timeMeasure 1) = _
  have he : (∫ t, ‖orbitMode n t‖ ^ 2 ∂timeMeasure 1) =
      ∫ t, Real.exp (-(2 * (4 : ℝ) ^ n) * t) ∂timeMeasure 1 := by
    apply integral_congr_ae
    filter_upwards [orbitMode_coe n] with t ht
    rw [ht, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), damping,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  change (∫ t in Icc (0 : ℝ) 1, Real.exp (-(2 * (4 : ℝ) ^ n) * t)) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    decay_integral _ (by positivity), mul_one]

/-- The mode norms are dominated by the summable inclusion weights. -/
theorem orbitMode_norm_le (n : ℕ) : ‖orbitMode n‖ ≤ weight n := by
  have hn : 0 < (4 : ℝ) ^ n := pow_pos (by norm_num) n
  have hw : 0 < weight n := pow_pos (by norm_num) n
  have hsq : ‖orbitMode n‖ ^ 2 ≤ weight n ^ 2 := by
    rw [orbitMode_norm_sq, div_le_iff₀ (by positivity)]
    have he := Real.exp_pos (-(2 * (4 : ℝ) ^ n))
    nlinarith [weight_sq_rate n]
  nlinarith [norm_nonneg (orbitMode n)]

/-- Absolute convergence in native timeL2 constructs u, rather than presupposing its membership. -/
theorem orbitMode_summable : Summable orbitMode :=
  (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).of_norm_bounded
    orbitMode_norm_le

/-- Actual native L2 curve; its value at time zero as an L2 representative is immaterial. -/
def boundaryU : timeL2 SeqH 1 := ∑' n, orbitMode n

/-- The kth coordinate of a mode is its scalar profile or zero. -/
theorem eval_orbitMode (k n : ℕ) :
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).compLpL 2 (timeMeasure 1) (orbitMode n) =
      if n = k then ofContinuousOn (f := fun t => damping t k) (by fun_prop) else 0 := by
  apply Lp.ext
  filter_upwards [(lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).coeFn_compLpL (orbitMode n),
    orbitMode_coe n, coeFn_ofContinuousOn (f := fun t => damping t k) (by fun_prop),
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := timeMeasure 1)] with t ht hmode hexp hz
  rw [ht, hmode]
  change (lp.single 2 n (damping t n) : SeqH) k = _
  by_cases hn : n = k
  · subst n
    simpa only [ite_true, lp.single_apply_self] using hexp.symm
  · simp only [ite_eq_right hn, lp.single_apply_ne 2 n _ (Ne.symm hn), hz, Pi.zero_apply]

/-- Native L2 coordinate equality, obtained by continuity of the actual evaluation map. -/
theorem eval_boundaryU (k : ℕ) :
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).compLpL 2 (timeMeasure 1) boundaryU =
      ofContinuousOn (f := fun t => damping t k) (by fun_prop) := by
  let L := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k).compLpL 2 (timeMeasure 1)
  have hsum := orbitMode_summable.hasSum.map L L.continuous
  have he : (fun n => L (orbitMode n)) =
      (fun n => if n = k then ofContinuousOn (f := fun t => damping t k) (by fun_prop) else 0) := by
    funext n
    exact eval_orbitMode k n
  change HasSum (fun n => L (orbitMode n)) (L boundaryU) at hsum
  rw [he] at hsum
  exact hsum.unique (hasSum_ite_eq k _)

/-- All countably many actual coordinate representatives hold on one common full-measure set. -/
theorem boundaryU_coordinates : ∀ᵐ t ∂timeMeasure 1, ∀ n, boundaryU t n = damping t n := by
  rw [ae_all_iff]
  intro n
  have h := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).coeFn_compLpL boundaryU
  rw [eval_boundaryU] at h
  filter_upwards [h, coeFn_ofContinuousOn (f := fun t => damping t n) (by fun_prop)]
    with t ht hd
  exact ht.symm.trans hd

/-- Actual dual primitive built from the prescribed initial mass and native L2 derivative. -/
def boundaryW : timeH1 (SeqH →L[ℝ] ℝ) 1 :=
  timeH1.mk (massEmbedding SeqH SeqH diagonal boundaryInitial)
    ((-innerSL ℝ : SeqH →L[ℝ] SeqH →L[ℝ] ℝ).compLpL 2 (timeMeasure 1) boundaryU)

/-- The dual derivative is minus the actual Hilbert representative of u. -/
theorem boundaryW_deriv : ∀ᵐ t ∂timeMeasure 1, ∀ z : SeqH,
    boundaryW.deriv t z = -inner ℝ (boundaryU t) z := by
  filter_upwards [(-innerSL ℝ : SeqH →L[ℝ] SeqH →L[ℝ] ℝ).coeFn_compLpL boundaryU] with t ht
  intro z
  exact congrArg (fun L : SeqH →L[ℝ] ℝ => L z) ht

/-- The dual primitive evaluated on a coordinate is computed by the scalar exponential integral. -/
theorem boundaryW_coordinate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    boundaryW.toFun t (lp.single 2 n 1) = weight n ^ 2 * damping t n := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hcoeff : (fun s => boundaryW.deriv s (lp.single 2 n 1)) =ᵐ[timeMeasure 1]
      (fun s => -damping s n) := by
    filter_upwards [boundaryW_deriv, boundaryU_coordinates] with s hd hu
    rw [hd, lp.inner_single_right, Real.inner_apply, mul_one, hu n]
  have hinit : boundaryW.initial (lp.single 2 n 1) = weight n ^ 2 := by
    change inner ℝ boundaryInitial (diagonal (lp.single 2 n 1)) = _
    have hdiag : diagonal (lp.single 2 n 1) = lp.single 2 n (weight n) := by
      apply Subtype.ext
      funext k
      by_cases hk : k = n
      · subst k
        simp only [diagonal_apply, lp.single_apply_self, mul_one]
      · simp only [diagonal_apply, lp.single_apply_ne 2 n _ hk, mul_zero]
    rw [hdiag, lp.inner_single_right, Real.inner_apply, boundaryInitial_apply, sq]
  rw [timeH1.toFun_apply, add_apply, hinit]
  have heval := (ContinuousLinearMap.apply ℝ ℝ (lp.single 2 n 1)).intervalIntegral_comp_comm
    (boundaryW.intervalIntegrable_deriv h0 ht)
  change (∫ s in (0 : ℝ)..t, boundaryW.deriv s (lp.single 2 n 1)) =
    (∫ s in (0 : ℝ)..t, boundaryW.deriv s) (lp.single 2 n 1) at heval
  rw [← heval, integral_congr_time_ae hcoeff h0 ht, intervalIntegral.integral_neg]
  simp only [damping]
  rw [decay_integral _ (by positivity)]
  have hr := weight_sq_rate n
  have hn : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [(eq_div_iff hn).2 hr]
  ring

/-- Every dual functional is determined by its values on the coordinate lines. -/
theorem dual_ext_coordinates {a b : SeqH →L[ℝ] ℝ}
    (h : ∀ n, a (lp.single 2 n 1) = b (lp.single 2 n 1)) : a = b := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro n
  apply ContinuousLinearMap.ext
  intro r
  have hs : (lp.single 2 n r : SeqH) = r • lp.single 2 n (1 : ℝ) := by
    simpa only [smul_eq_mul, mul_one] using lp.single_smul (E := fun _ : ℕ => ℝ) 2 n r (1 : ℝ)
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    hs, map_smul, h n]

/-- Compatibility is derived from the actual L2 series and primitive; it is not a model input. -/
theorem boundary_compatible : Compatible SeqH SeqH diagonal 1 boundaryU boundaryW := by
  filter_upwards [boundaryU_coordinates, ae_restrict_mem measurableSet_Icc] with t hu ht
  apply dual_ext_coordinates
  intro n
  rw [boundaryW_coordinate t ht n, massOnV_apply]
  have hdiag : diagonal (lp.single 2 n 1) = lp.single 2 n (weight n) := by
    apply Subtype.ext
    funext k
    by_cases hk : k = n
    · subst k
      simp only [diagonal_apply, lp.single_apply_self, mul_one]
    · simp only [diagonal_apply, lp.single_apply_ne 2 n _ hk, mul_zero]
  rw [hdiag, lp.inner_single_right, Real.inner_apply, diagonal_apply, hu n]
  ring

/-- Positive energy is witnessed by the zeroth, nonzero coordinate of the actual L2 curve. -/
theorem boundaryU_energy_pos : 0 < ∫ t in (0 : ℝ)..1, ‖boundaryU t‖ ^ 2 := by
  have hu : boundaryU ≠ 0 := by
    intro hz
    have hcoord := boundaryU_coordinates
    rw [hz] at hcoord
    have : (ae (timeMeasure 1)).NeBot := ae_neBot.mpr (timeMeasure_ne_zero (by norm_num))
    obtain ⟨t, ht, hzero⟩ := (hcoord.and (Lp.coeFn_zero (E := SeqH) (p := 2)
      (μ := timeMeasure 1))).exists
    have h := ht 0
    rw [hzero] at h
    have hpos : 0 < damping t 0 := Real.exp_pos _
    change 0 = damping t 0 at h
    linarith
  have hn : 0 < ‖boundaryU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rwa [norm_sq_eq_integral, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hn

/-- The complete boundary orbit model, with strong trace outside the V inclusion range. -/
theorem boundary_orbit_model : BoundaryOrbitContract := by
  obtain ⟨U, hU⟩ := (full_trace_producer SeqH SeqH).2.1 diagonal diagonal_injective diagonal_dense
    1 (by norm_num) boundaryU boundaryW boundary_compatible
  have hinit : boundaryW.initial = massEmbedding SeqH SeqH diagonal boundaryInitial := rfl
  have hU0 : U 0 = boundaryInitial := by
    apply massEmbedding_injective SeqH SeqH diagonal diagonal_dense
    rw [hU.2.2.1 0 (by norm_num), timeH1.toFun_zero, hinit]
  have hcoords (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
      U t n = weight n * damping t n := by
    have h := congrArg (fun a : SeqH →L[ℝ] ℝ => a (lp.single 2 n 1)) (hU.2.2.1 t ht)
    rw [boundaryW_coordinate t ht n] at h
    change inner ℝ (U t) (diagonal (lp.single 2 n 1)) = _ at h
    have hdiag : diagonal (lp.single 2 n 1) = lp.single 2 n (weight n) := by
      apply Subtype.ext
      funext k
      by_cases hk : k = n
      · subst k
        simp only [diagonal_apply, lp.single_apply_self, mul_one]
      · simp only [diagonal_apply, lp.single_apply_ne 2 n _ hk, mul_zero]
    rw [hdiag, lp.inner_single_right, Real.inner_apply] at h
    apply mul_right_cancel₀ (show weight n ≠ 0 from
      pow_ne_zero _ (by norm_num : (1 / 2 : ℝ) ≠ 0))
    exact h.trans (by ring)
  refine ⟨boundaryInitial, boundaryU, boundaryW, U, boundaryInitial_apply,
    boundaryInitial_not_in_range, boundaryU_coordinates, hcoords, boundaryW_deriv,
    boundary_compatible, hinit, hU, hU0, ?_, ?_, boundaryU_energy_pos⟩
  · rw [hU0]
    exact boundaryInitial_norm_sq
  · rw [(hU.2.2.2.1 0 1 (by norm_num) (by norm_num)).2,
      ← intervalIntegral.integral_const_mul]
    apply integral_congr_time_ae (T := 1) (ha := by norm_num) (hb := by norm_num)
    filter_upwards [boundaryW_deriv] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
    ring

/-- The entire prescribed five-model family is realized. -/
theorem all_models : ConsumerContract :=
  ⟨dense_nonsurjective_model, boundary_orbit_model, variable_mass_model,
    incompatible_datum_model, zero_dimensional_model⟩

end Pro.HilbertTriple.Models
