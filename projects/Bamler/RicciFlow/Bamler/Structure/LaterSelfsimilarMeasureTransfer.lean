/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CrossPoleTransferTimes
import RicciFlow.Bamler.Structure.SelfsimilarBounds
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Transferring from a later selfsimilar pole to an earlier pole

The orientation needed in Bamler III, Prop_extending_splitting_maps_almost_radial:
the earlier pole's measure is controlled by an exponential weight of the later
selfsimilar pole. No selfsimilarity of the earlier pole is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal
namespace RicciFlow.Bamler.Structure

private theorem transfer_scaled_time_budgets {T U s σ θ β r : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (min (θ / 2) (1 / 4))) (hθ : 0 < θ) (hβ : 0 < β)
    (hr : 0 < r) (hgap : U - T ≤ β⁻¹ * r ^ 2)
    (hs : s ∈ Icc (T - r ^ 2) (T - θ * r ^ 2)) :
    let v := T - σ * r ^ 2
    θ / 2 * r ^ 2 ≤ v - s ∧ v - s ≤ r ^ 2 ∧ s < v ∧ v < T ∧
      U - v ≤ (2 * (β⁻¹ + 1) / θ) * (v - s) ∧
      T - v ≤ (2 * σ / θ) * (v - s) ∧
      r ≤ (2 / Real.sqrt θ) * Real.sqrt (v - s) := by
  let v := T - σ * r ^ 2
  have hσθ := mul_le_mul_of_nonneg_right (hσ.2.trans (min_le_left _ _)) (sq_nonneg r)
  have hσ1 := mul_le_mul_of_nonneg_right (hσ.2.trans (min_le_right _ _)) (sq_nonneg r)
  have hσr : 0 < σ * r ^ 2 := mul_pos hσ.1 (sq_pos_of_pos hr)
  have hhalf : θ / 2 * r ^ 2 ≤ v - s := by dsimp only [v]; linarith only [hs.2, hσθ]
  have hupper : v - s ≤ r ^ 2 := by dsimp only [v]; linarith only [hs.1, hσr]
  have hΔ : 0 < v - s := (mul_pos (half_pos hθ) (sq_pos_of_pos hr)).trans_le hhalf
  have hX : 0 < β⁻¹ + 1 := by positivity
  have hlate : U - v ≤ (2 * (β⁻¹ + 1) / θ) * (v - s) := by
    have hb : U - v ≤ (β⁻¹ + 1) * r ^ 2 := by
      dsimp only [v]
      nlinarith only [hgap, hσ1, sq_nonneg r]
    have hm := mul_le_mul_of_nonneg_left hhalf hX.le
    refine hb.trans ?_
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hθ).mpr
    nlinarith only [hm]
  have hearly : T - v ≤ (2 * σ / θ) * (v - s) := by
    have hm := mul_le_mul_of_nonneg_left hhalf hσ.1.le
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hθ).mpr
    dsimp only [v] at hm ⊢
    nlinarith only [hm]
  have hsqrt : r ≤ (2 / Real.sqrt θ) * Real.sqrt (v - s) := by
    have hh : θ * r ^ 2 ≤ 4 * (v - s) := by linarith only [hhalf, hΔ]
    have hb := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_mul hθ.le, Real.sqrt_sq hr.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hb
    norm_num at hb
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hθ)).mpr (by simpa only [mul_comm] using hb)
  exact ⟨hhalf, hupper, sub_pos.mp hΔ, sub_lt_self T hσr, hlate, hearly, hsqrt⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At every positive radius, selfsimilarity at the later pole controls the
unweighted measure of an earlier pole by a fixed exponential weight of the
later pole. The threshold and coefficient precede all geometric data.
Connectedness and the required carrier slab are derived from the primary data. -/
theorem IsAlmostSelfsimilar.conjugate_measure_at_earlier_pole_le_weighted
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ r Y D β θ w : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular)
    (hβ : 0 < β) (hθ : θ ∈ Ioo (0 : ℝ) 1) (horder : U ≤ T)
    (hsmall : δ ≤ crossPoleTransferThreshold (Module.finrank ℝ E) (Y + 1) D β θ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - U| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (U - β⁻¹ * r ^ 2) U) (q : M) :
    let ho := splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le hTb)
    let hδβ := hsmall.trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ hθ.1).2.1
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha hsep
      (by simpa only [min_eq_right horder] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 (horder.trans hTb) q)).toReal
        ≤ D * r →
    ∀ s ∈ Icc (U - r ^ 2) (U - θ * r ^ 2),
      conjugateKernelMeasure S.base.metric K U q s ≤
        ENNReal.ofReal (crossPoleTransferBound (Module.finrank ℝ E) (Y + 1) D β θ) •
          (conjugateKernelMeasure S.base.metric K T p s).withDensity
            (fun x => ENNReal.ofReal (Real.exp (crossPoleTransferExponent (Module.finrank ℝ E) *
              kernelPotential S.base.metric K s T p x))) := by
  dsimp only
  intro hD s hs
  let n := Module.finrank ℝ E
  let σ := crossPoleTransferCutoff n β θ
  let v := U - σ * r ^ 2
  let Cd := distanceExpansionBound n (Y + 1) D σ
  let D' := crossPoleTransferTransportBudget n (Y + 1) D β θ
  let L₀ := crossPoleTransferLateBudget β θ
  let L₁ := crossPoleTransferEarlyBudget n β θ
  have hr := h.radius_pos
  have ho := splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one hr
  let : PreconnectedSpace M := hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le hTb)
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  have hK' := hK.restrict hg ha (ho.1.trans ho.2) hTb
  have hg' := hg.mono ha hTb
  have hflow' : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    fun t ht => hflow ⟨ha.trans_lt ht.1, ht.2⟩
  have hσ := crossPoleTransferCutoff_pos_le n hβ hθ.1
  have hσβ : σ ≤ β := by linarith only [hσ.2.1, hβ]
  have hσone : σ ≤ 1 := by linarith only [hσ.2.2.2.1]
  have hinv : β⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ.1 hσβ
  have hσinv : σ ≤ σ⁻¹ := hσone.trans ((one_le_inv₀ hσ.1).mpr hσone)
  have hsepσ : |T - U| ≤ σ⁻¹ * r ^ 2 :=
    hsep.trans (mul_le_mul_of_nonneg_right hinv (sq_nonneg r))
  have hwσ : w ∈ Icc (min T U - σ⁻¹ * r ^ 2) (min T U) := by
    rw [min_eq_right horder]
    exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_right hinv (sq_nonneg r)) U).trans hw.1,
      hw.2⟩
  have hvσ : v ∈ Icc (min T U - σ⁻¹ * r ^ 2) (min T U - σ * r ^ 2) := by
    rw [min_eq_right horder]
    exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_right hσinv (sq_nonneg r)) U, le_rfl⟩
  have hanchor' : -(Y + 1) ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p := by
    linarith only [hanchor]
  have hW := h.wassersteinOne_le_from_terminal_band hS hK' hg' hflow' h.time_domain
    le_rfl le_rfl horder hσ.1 hsmall hanchor' hsepσ hwσ hvσ q hD
  have hgap : T - U ≤ β⁻¹ * r ^ 2 := (le_abs_self _).trans hsep
  obtain ⟨hhalf, hupper, hsv, hvU, hlate, hearly, hsqrt⟩ :=
    transfer_scaled_time_budgets (T := U)
      ⟨hσ.1, le_min hσ.2.2.1 hσ.2.2.2.1⟩ hθ.1 hβ hr hgap hs
  have hΔ : 0 < v - s := sub_pos.mpr hsv
  have hδσ : δ ≤ σ / 8 := hsmall.trans
    (distanceExpansionThreshold_pos_le n (Y + 1) D hσ.1).2
  have hδθ : δ ≤ θ := by
    have hh := hsmall.trans (crossPoleTransferThreshold_pos_le n (Y + 1) D hβ hθ.1).2.2
    linarith only [hh, hθ.1]
  have hsσ : s ∈ Icc (min T U - σ⁻¹ * r ^ 2) (min T U) := by
    rw [min_eq_right horder]
    have hi : r ^ 2 ≤ σ⁻¹ * r ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((one_le_inv₀ hσ.1).mpr hσone) (sq_nonneg r)
    exact ⟨(sub_le_sub_left hi U).trans hs.1,
      hs.2.trans (sub_le_self _ (mul_nonneg hθ.1.le (sq_nonneg r)))⟩
  have hsδ : s ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    refine ⟨(distanceExpansion_initial_time_valid hσ.1 h.epsilon_pos hδσ
      (le_refl (splittingStart T δ r)) hsepσ hsσ).1, ?_⟩
    exact hs.2.trans ((sub_le_sub_right horder _).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hδθ (sq_nonneg r)) T))
  have hR (x : M) : -1 / (v - s) ≤ metricScalarAt (S.base.metric s) x := by
    have hh := h.scalar_lower s hsδ x
    have hc : δ * r⁻¹ ^ 2 * (v - s) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hupper (mul_nonneg h.epsilon_pos.le (sq_nonneg r⁻¹))
      have he : δ * r⁻¹ ^ 2 * r ^ 2 = δ := by field_simp
      rw [he] at hm
      exact hm.trans h.epsilon_lt_one.le
    have hb : -1 / (v - s) ≤ -δ * r⁻¹ ^ 2 := by
      apply (div_le_iff₀ hΔ).mpr
      nlinarith only [hc]
    exact hb.trans hh
  have hL₀ : T - v ≤ L₀ * (v - s) := by
    change T - v ≤ (2 * (|β⁻¹| + 1) / |θ|) * (v - s)
    rw [abs_of_pos (inv_pos.mpr hβ), abs_of_pos hθ.1]
    exact hlate
  have hL₁ : U - v ≤ L₁ * (v - s) := by
    change U - v ≤ (2 * σ / |θ|) * (v - s)
    rw [abs_of_pos hθ.1]
    exact hearly
  have hCv : 0 < Cd := distanceExpansionBound_pos _ _ _ _
  have hav : splittingStart T δ r ≤ v := hsδ.1.trans hsv.le
  have hW' : (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hK' hav (hvU.le.trans horder) le_rfl p)
      (conjugateKernelProbability S.base.metric K hK' hav hvU.le horder q)).toReal ≤
        D' * Real.sqrt (v - s) := by
    have hb : Cd * r ≤ D' * Real.sqrt (v - s) := by
      change Cd * r ≤ (2 * Cd / Real.sqrt |θ|) * Real.sqrt (v - s)
      rw [abs_of_pos hθ.1]
      have hm := mul_le_mul_of_nonneg_left hsqrt hCv.le
      convert hm using 1
      ring
    exact hW.trans hb
  have hNs : -(Y + 1) ≤ pointedNashEntropy S.base.metric K s T p := by
    have hh := h.pointedNashEntropy_ge hS hK' hg' le_rfl le_rfl hflow' h.time_domain hanchor hsδ
    simp only [SolutionOn.family_metric] at hh
    linarith only [hh, h.epsilon_lt_one]
  have hα := (crossPoleTransferExponent_spec n).1
  have hh := weighted_kernel_measure_comparison_bound hα.1 hα.2 (-1) (Y + 1) D' L₀ L₁
    (crossPoleTransfer_power_small n hβ hθ.1) S hS hK' hg' hflow' h.time_domain hsδ.1 hsv
    (hvU.le.trans horder) hvU.le le_rfl horder p q hR hL₀ hL₁ hW' (Or.inl hNs)
  simpa only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, withDensity_const, one_smul,
    SolutionOn.family_metric, crossPoleTransferBound, n, D', L₀, L₁] using hh

end RicciFlow.Bamler.Structure
