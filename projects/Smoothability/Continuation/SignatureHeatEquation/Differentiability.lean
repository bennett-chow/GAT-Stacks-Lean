import Continuation.SignatureHeatEquation.Derivative

/-! Strong time differentiability of the real heat series by dominated convergence. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace InnerProductSpace BigOperators
namespace DifferentialGeometry.Analysis.Parabolic
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
private def slopeMinusDerivCoeff (lam : ι → ℝ) (t s : ℝ) (i : ι) : ℝ :=
  (s - t)⁻¹ * (heatCoeff lam s i - heatCoeff lam t i) - heatDerivCoeff lam t i

private lemma slopeMinusDeriv_eq_tsum (b : HilbertBasis ι ℝ X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (v : X) :
    (s - t)⁻¹ • (abstractSpectralSemigroup b hlam s v -
        abstractSpectralSemigroup b hlam t v) -
        abstractSpectralSemigroupDeriv b lam t v =
      ∑' i : ι, slopeMinusDerivCoeff lam t s i • ⟪b i, v⟫_ℝ • b i := by
  rw [abstractSpectralSemigroup_apply_of_nonneg b hlam hs,
    abstractSpectralSemigroup_apply_of_nonneg b hlam ht.le,
    abstractSpectralSemigroupDeriv_def]
  have hSs := summable_heatTerm b hlam hs v
  have hSt := summable_heatTerm b hlam ht.le v
  have hSd := summable_heatDerivTerm b hlam ht v
  have hslope : (s - t)⁻¹ • ((∑' i : ι, heatCoeff lam s i • ⟪b i, v⟫_ℝ • b i) -
        ∑' i : ι, heatCoeff lam t i • ⟪b i, v⟫_ℝ • b i) =
      ∑' i : ι, ((s - t)⁻¹ * (heatCoeff lam s i - heatCoeff lam t i)) •
        ⟪b i, v⟫_ℝ • b i := by
    rw [← hSs.tsum_sub hSt, ← (hSs.sub hSt).tsum_const_smul ((s - t)⁻¹)]
    apply tsum_congr
    intro i
    rw [smul_sub]
    module
  rw [hslope]
  have hSslope : Summable (fun i : ι =>
      ((s - t)⁻¹ * (heatCoeff lam s i - heatCoeff lam t i)) • ⟪b i, v⟫_ℝ • b i) := by
    refine ((hSs.sub hSt).const_smul ((s - t)⁻¹)).congr ?_
    intro i
    rw [smul_sub]
    module
  rw [← hSslope.tsum_sub hSd]
  apply tsum_congr
  intro i
  rw [slopeMinusDerivCoeff]
  module

private lemma slopeMinusDerivCoeff_tendsto (lam : ι → ℝ) (t : ℝ) (i : ι) :
    Tendsto (fun s : ℝ => slopeMinusDerivCoeff lam t s i) (𝓝[≠] t) (𝓝 0) := by
  have hderiv : HasDerivAt (fun s : ℝ => heatCoeff lam s i) (heatDerivCoeff lam t i) t := by
    have := expFactor_hasDerivAt (lam i) t
    exact this
  have hslope := hderiv.tendsto_slope
  have hslope' : Tendsto (fun s : ℝ => (s - t)⁻¹ * (heatCoeff lam s i - heatCoeff lam t i))
      (𝓝[≠] t) (𝓝 (heatDerivCoeff lam t i)) := by
    refine hslope.congr ?_
    intro s
    rw [slope_def_field, div_eq_inv_mul]
  have := hslope'.sub (tendsto_const_nhds (x := heatDerivCoeff lam t i))
  simpa only [slopeMinusDerivCoeff, sub_self] using this

private lemma abs_slopeMinusDerivCoeff_le {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {t s : ℝ} (ht : 0 < t) (hs_lo : t / 2 ≤ s) (hsne : s ≠ t) (i : ι) :
    |slopeMinusDerivCoeff lam t s i| ≤ 2 / (Real.exp 1 * (t / 2)) := by
  have hτ_pos : 0 < t / 2 := by linarith
  have ht_lo : t / 2 ≤ t := by linarith
  have hslope_bound :
      |(s - t)⁻¹ * (heatCoeff lam s i - heatCoeff lam t i)| ≤ 1 / (Real.exp 1 * (t / 2)) := by
    rw [abs_mul, abs_inv]
    have hmvt := abs_expFactor_sub_le (a := lam i) (τ := t / 2) (u := t) (w := s)
      (hlam i) hτ_pos ht_lo hs_lo
    have hcoeff_diff :
        |heatCoeff lam s i - heatCoeff lam t i| ≤
          (1 / (Real.exp 1 * (t / 2))) * |s - t| := by
      simpa only [heatCoeff_def] using hmvt
    have hne' : |s - t| ≠ 0 := by
      rw [abs_ne_zero]; exact sub_ne_zero.mpr hsne
    rw [inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsne))]
    calc |heatCoeff lam s i - heatCoeff lam t i|
        ≤ (1 / (Real.exp 1 * (t / 2))) * |s - t| := hcoeff_diff
      _ = |s - t| * (1 / (Real.exp 1 * (t / 2))) := by ring
  have hderiv_bound : |heatDerivCoeff lam t i| ≤ 1 / (Real.exp 1 * (t / 2)) := by
    refine le_trans (abs_heatDerivCoeff_le hlam ht i) ?_
    have het_pos : (0 : ℝ) < Real.exp 1 * (t / 2) := mul_pos (Real.exp_pos 1) hτ_pos
    have hmono : Real.exp 1 * (t / 2) ≤ Real.exp 1 * t :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
    exact one_div_le_one_div_of_le het_pos hmono
  calc |slopeMinusDerivCoeff lam t s i|
      = |(s - t)⁻¹ * (heatCoeff lam s i - heatCoeff lam t i) - heatDerivCoeff lam t i| := by
        rw [slopeMinusDerivCoeff]
    _ ≤ |(s - t)⁻¹ * (heatCoeff lam s i - heatCoeff lam t i)| + |heatDerivCoeff lam t i| :=
        abs_sub _ _
    _ ≤ 1 / (Real.exp 1 * (t / 2)) + 1 / (Real.exp 1 * (t / 2)) :=
        add_le_add hslope_bound hderiv_bound
    _ = 2 / (Real.exp 1 * (t / 2)) := by ring

private theorem slopeMinusDeriv_normSq_tendsto_zero (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 < t) (v : X) :
    Tendsto (fun s : ℝ =>
        ‖(s - t)⁻¹ • (abstractSpectralSemigroup b hlam s v -
            abstractSpectralSemigroup b hlam t v) -
            abstractSpectralSemigroupDeriv b lam t v‖ ^ 2)
      (𝓝[≠] t) (𝓝 0) := by
  set Cb : ℝ := (2 / (Real.exp 1 * (t / 2))) ^ 2 with hCb_def
  set bound : ι → ℝ := fun i => Cb * (⟪b i, v⟫_ℝ) ^ 2 with hbound_def
  set fmode : ℝ → ι → ℝ := fun s i =>
    (slopeMinusDerivCoeff lam t s i * ⟪b i, v⟫_ℝ) ^ 2 with hfmode_def
  have hbound_summable : Summable bound := by
    rw [hbound_def]; exact (summable_basis_real_inner_sq b v).mul_left Cb
  have hpermode : ∀ i : ι, Tendsto (fun s : ℝ => fmode s i) (𝓝[≠] t) (𝓝 0) := by
    intro i
    rw [hfmode_def]
    have htend := slopeMinusDerivCoeff_tendsto lam t i
    have : Tendsto (fun s : ℝ => slopeMinusDerivCoeff lam t s i * ⟪b i, v⟫_ℝ)
        (𝓝[≠] t) (𝓝 (0 * ⟪b i, v⟫_ℝ)) :=
      htend.mul_const _
    rw [zero_mul] at this
    have hsq := this.pow 2
    simpa using hsq
  have h_event : ∀ᶠ s : ℝ in 𝓝[≠] t,
      (‖(s - t)⁻¹ • (abstractSpectralSemigroup b hlam s v -
          abstractSpectralSemigroup b hlam t v) -
          abstractSpectralSemigroupDeriv b lam t v‖ ^ 2 = ∑' i, fmode s i) ∧
      (∀ i, ‖fmode s i‖ ≤ bound i) := by
    have h_Ioo : Ioo (t / 2) (3 * t / 2) ∈ 𝓝 t := by
      apply Ioo_mem_nhds <;> linarith
    have h_Ioo' : Ioo (t / 2) (3 * t / 2) ∈ 𝓝[≠] t := mem_nhdsWithin_of_mem_nhds h_Ioo
    filter_upwards [h_Ioo', self_mem_nhdsWithin] with s hs_Ioo hs_ne
    have hs_lo : t / 2 ≤ s := hs_Ioo.1.le
    have hsne : s ≠ t := hs_ne
    have hs_nn : 0 ≤ s := by linarith [hs_Ioo.1, ht]
    have heq := slopeMinusDeriv_eq_tsum b hlam ht hs_nn v
    refine ⟨?_, ?_⟩
    · rw [heq]
      have hrw : (fun i : ι => slopeMinusDerivCoeff lam t s i • ⟪b i, v⟫_ℝ • b i) =
          (fun i => (slopeMinusDerivCoeff lam t s i * ⟪b i, v⟫_ℝ) • b i) := by
        funext i; rw [mul_smul]
      rw [hrw]
      have hf_sq_summable : Summable (fun i : ι =>
          (slopeMinusDerivCoeff lam t s i * ⟪b i, v⟫_ℝ) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hbound_summable
        rw [hbound_def]
        have hc := abs_slopeMinusDerivCoeff_le hlam ht hs_lo hsne i
        have hc_sq : (slopeMinusDerivCoeff lam t s i) ^ 2 ≤ Cb := by
          rw [hCb_def]
          have := sq_le_sq' (neg_le_of_abs_le hc) (le_of_abs_le hc)
          simpa using this
        calc (slopeMinusDerivCoeff lam t s i * ⟪b i, v⟫_ℝ) ^ 2
            = (slopeMinusDerivCoeff lam t s i) ^ 2 * (⟪b i, v⟫_ℝ) ^ 2 := by ring
          _ ≤ Cb * (⟪b i, v⟫_ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
      rw [orthonormal_norm_sq_eq_tsum_sq b _ hf_sq_summable]
    · intro i
      rw [hfmode_def, hbound_def]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hc := abs_slopeMinusDerivCoeff_le hlam ht hs_lo hsne i
      have hc_sq : (slopeMinusDerivCoeff lam t s i) ^ 2 ≤ Cb := by
        rw [hCb_def]
        have := sq_le_sq' (neg_le_of_abs_le hc) (le_of_abs_le hc)
        simpa using this
      calc (slopeMinusDerivCoeff lam t s i * ⟪b i, v⟫_ℝ) ^ 2
          = (slopeMinusDerivCoeff lam t s i) ^ 2 * (⟪b i, v⟫_ℝ) ^ 2 := by ring
        _ ≤ Cb * (⟪b i, v⟫_ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
  have h_tannery : Tendsto (fun s : ℝ => ∑' i, fmode s i) (𝓝[≠] t) (𝓝 (∑' i, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence hbound_summable hpermode
      (h_event.mono (fun s hs => hs.2))
  rw [tsum_zero] at h_tannery
  refine h_tannery.congr' ?_
  filter_upwards [h_event] with s hs
  exact (hs.1).symm

theorem abstractSpectralSemigroup_hasDerivAt (b : HilbertBasis ι ℝ X)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {t : ℝ} (ht : 0 < t) (v : X) :
    HasDerivAt (fun u : ℝ => abstractSpectralSemigroup b hlam u v)
      (abstractSpectralSemigroupDeriv b lam t v) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hsq := slopeMinusDeriv_normSq_tendsto_zero b hlam ht v
  have hnorm : Tendsto (fun s : ℝ =>
      ‖(s - t)⁻¹ • (abstractSpectralSemigroup b hlam s v -
          abstractSpectralSemigroup b hlam t v) -
          abstractSpectralSemigroupDeriv b lam t v‖) (𝓝[≠] t) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr ?_
    intro s
    rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  have hX : Tendsto (fun s : ℝ =>
      (s - t)⁻¹ • (abstractSpectralSemigroup b hlam s v -
          abstractSpectralSemigroup b hlam t v) -
          abstractSpectralSemigroupDeriv b lam t v) (𝓝[≠] t) (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero).mpr hnorm
  have hX' := hX.add (tendsto_const_nhds
    (x := abstractSpectralSemigroupDeriv b lam t v))
  rw [zero_add] at hX'
  refine hX'.congr ?_
  intro s
  rw [slope_def_module, sub_add_cancel]

end DifferentialGeometry.Analysis.Parabolic
