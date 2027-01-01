/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ConvexLogCutoff

/-! # Time action from the interior distributional identity -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

/-- The identity Y' = −X in the open interval. -/
def nativeInteriorDissipation (s c : ℝ) (Y X : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo s c →
    (∫ t in Ioo s c, φ t * X t) = ∫ t in Ioo s c, deriv φ t * Y t

/-- Signed dissipation with no derivative trace at either endpoint. -/
def nativeTimeActionContract : Prop :=
  ∀ (s c : ℝ) (Y X : ℝ → ℝ), s < c →
    let ν := volume.restrict (Ioo s c)
    Integrable Y ν → Integrable X ν → (∀ᵐ t ∂ν, 0 ≤ Y t) →
    nativeInteriorDissipation s c Y X →
    (∫ t, (t - s) * X t ∂ν) ≤ (∫ t, Y t ∂ν) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ᵐ t ∂ν, Y t ≤ M) → (∫ t, X t ∂ν) ≤ M

open DifferentialGeometry.Analysis.ConvexLogCutoff
open private rho_bounds from RicciFlow.Analysis.Calculus.ConvexLogCutoff

private def rise (s d t : ℝ) := Real.smoothTransition ((t - s) / d - 1)
private def ramp (s d t : ℝ) := d * rho ((t - s) / d - 1)

private lemma rise_smooth (s d : ℝ) : ContDiff ℝ ∞ (rise s d) :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).div_const d).sub
    contDiff_const)

private lemma rise_mono (s : ℝ) {d : ℝ} (hd : 0 < d) : Monotone (rise s d) :=
  fun _ _ h => Real.smoothTransition.monotone
    (sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_right h s) hd.le) 1)

private lemma rise_zero {s d t : ℝ} (hd : 0 < d) (h : t ≤ s + d) : rise s d t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_iff₀ hd, one_mul]
  linarith only [h]

private lemma rise_one {s d t : ℝ} (hd : 0 < d) (h : d < (t - s) / 2) :
    rise s d t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hd]
  linarith only [h]

private lemma ramp_smooth (s d : ℝ) : ContDiff ℝ ∞ (ramp s d) :=
  contDiff_const.mul (rho_spec.1.comp (((contDiff_id.sub contDiff_const).div_const d).sub
    contDiff_const))

private lemma ramp_zero {s d t : ℝ} (hd : 0 < d) (h : t ≤ s + d) : ramp s d t = 0 := by
  unfold ramp
  rw [rho_spec.2.2.1, mul_zero]
  rw [sub_nonpos, div_le_iff₀ hd, one_mul]
  linarith only [h]

private lemma ramp_deriv (s : ℝ) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    deriv (ramp s d) t = rise s d t := by
  have h := (((rho_spec.1.differentiable (by simp) _).hasDerivAt.comp t
    ((((hasDerivAt_id' t).sub_const s).div_const d).sub_const 1)).const_mul d).deriv
  simp only [Function.comp_def] at h
  unfold ramp rise
  rw [h, rho_spec.2.2.2.1]
  field_simp

private lemma ramp_bounds {s d t : ℝ} (hd : 0 < d) (h : s < t) :
    ramp s d t ∈ Icc 0 (t - s) := by
  rcases le_or_gt t (s + d) with h' | h'
  · rw [ramp_zero hd h']
    exact ⟨le_rfl, sub_nonneg.mpr h.le⟩
  have hp : 0 ≤ (t - s) / d - 1 := by
    rw [sub_nonneg, le_div_iff₀ hd, one_mul]
    linarith only [h']
  refine ⟨mul_nonneg hd.le (rho_bounds hp).1, ?_⟩
  refine (mul_le_mul_of_nonneg_left (rho_bounds hp).2 hd.le).trans ?_
  rw [mul_sub, mul_div_cancel₀ _ hd.ne', mul_one]
  exact sub_le_self _ hd.le

private lemma continuous_product {s c : ℝ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Integrable g (volume.restrict (Ioo s c))) :
    Integrable (fun t => f t * g t) (volume.restrict (Ioo s c)) := by
  obtain ⟨K, hk⟩ := (isCompact_Icc (a := s) (b := c)).exists_bound_of_continuousOn hf.continuousOn
  exact hg.bdd_mul hf.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono
    fun t h => hk t (Ioo_subset_Icc_self h))

private lemma test_right {s c d : ℝ} (hd : 0 < d) {Y X : ℝ → ℝ}
    (hy : Integrable Y (volume.restrict (Ioo s c)))
    (hn : ∀ᵐ t ∂volume.restrict (Ioo s c), 0 ≤ Y t)
    (he : nativeInteriorDissipation s c Y X)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hz : ∀ t, t ≤ s + d → f t = 0)
    (hp : ∀ t ∈ Ioo s c, 0 ≤ f t) (hm : ∀ t, 0 ≤ deriv f t) :
    (∫ t in Ioo s c, (f t * rise (-c) d (-t)) * X t) ≤
      ∫ t in Ioo s c, deriv f t * Y t := by
  let g := fun t => rise (-c) d (-t)
  have hg : ContDiff ℝ ∞ g := (rise_smooth _ _).comp contDiff_id.neg
  have hanti : Antitone g := fun _ _ h => rise_mono _ hd (neg_le_neg h)
  let φ := fun t => f t * g t
  have hφ : ContDiff ℝ ∞ φ := hf.mul hg
  have hs : tsupport φ ⊆ Icc (s + d) (c - d) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    change f t * rise (-c) d (-t) ≠ 0 at ht
    constructor
    · by_contra! h
      exact ht (by rw [hz _ h.le, zero_mul])
    by_contra! h
    exact ht (by rw [rise_zero hd (by linarith only [h] : -t ≤ -c + d), mul_zero])
  have hc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  have hu : tsupport φ ⊆ Ioo s c :=
    hs.trans fun t ht => ⟨(lt_add_of_pos_right _ hd).trans_le ht.1,
      ht.2.trans_lt (sub_lt_self _ hd)⟩
  refine (he φ hφ hc hu).le.trans ?_
  refine integral_mono_ae (continuous_product (hφ.continuous_deriv (by simp)) hy)
    (continuous_product (hf.continuous_deriv (by simp)) hy) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hn] with t ht h
  apply mul_le_mul_of_nonneg_right _ h
  have hh : deriv φ t = deriv f t * g t + f t * deriv g t :=
    ((hf.differentiable (by simp) t).hasDerivAt.mul
      (hg.differentiable (by simp) t).hasDerivAt).deriv
  rw [hh]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hp t ht)
    hanti.deriv_nonpos)).trans (mul_le_of_le_one_right (hm t) (Real.smoothTransition.le_one _))

private lemma pass_tests {s c : ℝ} {X : ℝ → ℝ}
    (hi : Integrable X (volume.restrict (Ioo s c))) {M B : ℝ}
    (f : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (hc : ∀ d : ℝ, 0 < d → Continuous (f d))
    (hb : ∀ d : ℝ, 0 < d → ∀ t ∈ Ioo s c, f d t ∈ Icc 0 B)
    (ht : ∀ t ∈ Ioo s c, Tendsto (fun d => f d t) (𝓝[>] 0) (𝓝 (w t)))
    (h : ∀ d : ℝ, 0 < d → (∫ t in Ioo s c, (f d t * rise (-c) d (-t)) * X t) ≤ M) :
    (∫ t in Ioo s c, w t * X t) ≤ M := by
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hp (n) : 0 < d n := by unfold d; positivity
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => le_add_of_nonneg_right (a := (n : ℝ)) zero_le_one) tendsto_natCast_atTop_atTop)
  have hd' : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd, Eventually.of_forall hp⟩
  have hh : Tendsto (fun n => ∫ t in Ioo s c, (f (d n) t * rise (-c) (d n) (-t)) * X t)
      atTop (𝓝 (∫ t in Ioo s c, w t * X t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => B * |X t|) ?_
      (hi.abs.const_mul B) ?_ ?_
    · intro n
      exact ((hc _ (hp n)).mul ((rise_smooth _ _).continuous.comp
        continuous_id.neg)).aestronglyMeasurable.mul hi.1
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
      have hh := hb _ (hp n) t hmem
      have hx : 0 ≤ rise (-c) (d n) (-t) := Real.smoothTransition.nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hh.1 hx)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right hh.1 (Real.smoothTransition.le_one _)).trans hh.2) (abs_nonneg _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
    refine (((ht t hmem).comp hd').mul_const (X t)).congr' ?_
    filter_upwards [hd.eventually (gt_mem_nhds (show 0 < (-t - -c) / 2 by
      linarith only [hmem.2]))] with n hn
    rw [rise_one (hp n) hn, mul_one]
    rfl
  exact le_of_tendsto' hh fun n => h _ (hp n)

private lemma ramp_limit {s t : ℝ} (h : s < t) :
    Tendsto (fun d => ramp s d t) (𝓝[>] 0) (𝓝 (t - s)) := by
  obtain ⟨z, _, hz⟩ := rho_spec.2.2.2.2.2.2
  have hh : Tendsto (fun d : ℝ => t - s - d * (1 + z)) (𝓝[>] 0) (𝓝 (t - s)) := by
    simpa only [id_eq, zero_mul, sub_zero] using (tendsto_const_nhds (x := t - s)).sub
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).mul_const (1 + z))
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < (t - s) / 2 by linarith))] with d hd hu
  change 0 < d at hd
  have hx : 1 ≤ (t - s) / d - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hd]
    linarith only [hu]
  unfold ramp
  rw [hz _ hx]
  field_simp
  ring

/-- Test by a smoothed time ramp and by an increasing transition. In both cases
the derivative of the terminal cutoff contributes with the favorable sign. -/
theorem native_time_action : nativeTimeActionContract := by
  intro s c Y X hsc ν hy hx hn he
  constructor
  · refine pass_tests hx (B := c - s) (ramp s) (fun t => t - s)
      (fun d _ => (ramp_smooth s d).continuous) ?_ (fun _ ht => ramp_limit ht.1) ?_
    · intro d hd t ht
      exact ⟨(ramp_bounds hd ht.1).1, (ramp_bounds hd ht.1).2.trans
        (sub_le_sub_right ht.2.le s)⟩
    intro d hd
    refine (test_right hd hy hn he (ramp_smooth s d) (fun _ h => ramp_zero hd h)
      (fun _ ht => (ramp_bounds hd ht.1).1) (fun t => ?_)).trans ?_
    · rw [ramp_deriv s hd]
      exact Real.smoothTransition.nonneg _
    refine integral_mono_ae
      (continuous_product ((ramp_smooth s d).continuous_deriv (by simp)) hy) hy ?_
    filter_upwards [hn] with t ht
    rw [ramp_deriv s hd]
    exact mul_le_of_le_one_left ht (Real.smoothTransition.le_one _)
  intro M hM hm
  suffices hh : (∫ t in Ioo s c, (1 : ℝ) * X t) ≤ M by simpa only [one_mul] using hh
  refine pass_tests hx (B := 1) (rise s) (fun _ => 1)
    (fun d _ => (rise_smooth s d).continuous)
    (fun _ _ _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) ?_ ?_
  · intro t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < (t - s) / 2 by linarith only [ht.1]))] with d hd hu
    exact (rise_one hd hu).symm
  intro d hd
  have h' := (rise_smooth s d).continuous_deriv (by simp)
  refine (test_right hd hy hn he (rise_smooth s d) (fun _ h => rise_zero hd h)
    (fun _ _ => Real.smoothTransition.nonneg _)
    (fun _ => (rise_mono s hd).deriv_nonneg)).trans ?_
  have hi : Integrable (fun _ => M) (volume.restrict (Ioo s c)) := integrable_const _
  refine (integral_mono_ae (continuous_product h' hy) (continuous_product h' hi) ?_).trans ?_
  · filter_upwards [hm] with t ht
    exact mul_le_mul_of_nonneg_left ht (rise_mono s hd).deriv_nonneg
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsc.le,
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (rise_smooth s d).differentiable (by simp) t) (h'.intervalIntegrable s c)]
  exact mul_le_of_le_one_left hM ((sub_le_self _ (Real.smoothTransition.nonneg _)).trans
    (Real.smoothTransition.le_one _))

end DifferentialGeometry.PDE.RicciFlow
end
