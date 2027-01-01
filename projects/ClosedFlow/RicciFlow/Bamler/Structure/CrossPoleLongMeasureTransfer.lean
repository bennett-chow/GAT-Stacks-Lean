/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CrossPoleTransferLongTimes
import RicciFlow.Bamler.Structure.CrossPoleLongTransferConstants
import RicciFlow.Bamler.Structure.SelfsimilarBounds

/-! # Actual cross-pole measure transfer on a longer backward interval -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original first-pole data dominate its conjugate measure by a fixed
small exponential weight of the later-pole measure throughout [T-L,T-θ].
The coefficient is independent of L; the threshold also controls δ*L.
Second-pole selfsimilarity is not needed for this change of measure. -/
theorem IsAlmostSelfsimilar.conjugate_measure_le_later_weighted_on_long_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D β θ w L : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hθ : 0 < θ) (horder : T ≤ U)
    (hsmall : δ ≤ crossPoleLongTransferThreshold (Module.finrank ℝ E) Y D β θ L)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hsep : |T - U| ≤ β⁻¹) (hw : w ∈ Icc (T - β⁻¹) T) (q : M) :
    let hδβ := (hsmall.trans (min_le_left _ _)).trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ hθ).2.1
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by simpa only [one_pow, mul_one] using hsep)
      (by simpa only [min_eq_left horder, one_pow, mul_one] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D →
    ∀ s ∈ Icc (T - L) (T - θ),
      conjugateKernelMeasure S.base.metric K T p s ≤
        ENNReal.ofReal (crossPoleTransferBound (Module.finrank ℝ E) (Y + 1) D β θ) •
          (conjugateKernelMeasure S.base.metric K U q s).withDensity
            (fun x => ENNReal.ofReal (Real.exp (crossPoleTransferExponent (Module.finrank ℝ E) *
              kernelPotential S.base.metric K s U q x))) := by
  dsimp only
  intro hD s hs
  let n := Module.finrank ℝ E
  have hsmall' : δ ≤ crossPoleTransferThreshold n (Y + 1) D β θ :=
    hsmall.trans (min_le_left _ _)
  have hδL : δ * L ≤ 1 := by
    have hd : 0 < 1 + |L| := by positivity
    have hb := (le_div_iff₀ hd).mp (hsmall.trans (min_le_right _ _))
    have hL := mul_le_mul_of_nonneg_left (le_abs_self L) h.epsilon_pos.le
    nlinarith only [hb, hL, h.epsilon_pos]
  have hanchor' : -(Y + 1) ≤ pointedNashEntropy S.base.metric K (T - 1) T p := by
    linarith only [hanchor]
  let σ := crossPoleTransferCutoff n β θ
  let v := T - σ
  let Cd := distanceExpansionBound n (Y + 1) D σ
  let D' := crossPoleTransferTransportBudget n (Y + 1) D β θ
  let L₀ := crossPoleTransferLateBudget β θ
  let L₁ := crossPoleTransferEarlyBudget n β θ
  have hσ := crossPoleTransferCutoff_pos_le n hβ hθ
  have hσβ : σ ≤ β := by linarith only [hσ.2.1, hβ]
  have hσone : σ ≤ 1 := by linarith only [hσ.2.2.2.1]
  have hinv : β⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ.1 hσβ
  have hσinv : σ ≤ σ⁻¹ := hσone.trans ((one_le_inv₀ hσ.1).mpr hσone)
  have hsepσ : |T - U| ≤ σ⁻¹ * (1 : ℝ) ^ 2 := by
    simpa only [one_pow, mul_one] using hsep.trans hinv
  have hwσ : w ∈ Icc (min T U - σ⁻¹ * (1 : ℝ) ^ 2) (min T U) := by
    simp only [min_eq_left horder, one_pow, mul_one]
    exact ⟨by linarith only [hw.1, hinv], hw.2⟩
  have hvσ : v ∈ Icc (min T U - σ⁻¹ * (1 : ℝ) ^ 2)
      (min T U - σ * (1 : ℝ) ^ 2) := by
    simp only [min_eq_left horder, one_pow, mul_one]
    exact ⟨sub_le_sub_left hσinv T, le_rfl⟩
  have hW := h.wassersteinOne_le_from_terminal_band hS hK hg hflow hcarrier ha hTb hUb
    hσ.1 hsmall' (by simpa only [one_pow] using hanchor') hsepσ hwσ hvσ q
    (by simpa only [mul_one] using hD)
  simp only [mul_one] at hW
  have hgap : U - T ≤ β⁻¹ := by linarith only [(abs_le.mp hsep).1]
  obtain ⟨hhalf, hupper, hsv, hvT, hlate, hearly, hsqrt⟩ :=
    cross_pole_transfer_time_budgets_of_length (T := T)
      ⟨hσ.1, le_min hσ.2.2.1 hσ.2.2.2.1⟩ hθ hβ hgap hs
  have hΔ : 0 < v - s := sub_pos.mpr hsv
  have hδθ : δ ≤ θ := by
    have hh := hsmall'.trans (crossPoleTransferThreshold_pos_le n (Y + 1) D hβ hθ).2.2
    linarith only [hh, hθ]
  have huδ : splittingStart T δ 1 ≤ T - L := by
    have hi : L ≤ δ⁻¹ := by
      rw [← one_div, le_div_iff₀ h.epsilon_pos]
      simpa only [mul_comm] using hδL
    simpa only [splittingStart, one_pow, mul_one] using sub_le_sub_left hi T
  have hsδ : s ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) := by
    refine ⟨huδ.trans hs.1, ?_⟩
    simpa only [splittingEnd, one_pow, mul_one] using hs.2.trans (sub_le_sub_left hδθ T)
  have has : a ≤ s := ha.trans hsδ.1
  have hR (x : M) : -1 / (v - s) ≤ metricScalarAt (S.base.metric s) x := by
    have hh := h.scalar_lower s hsδ x
    simp only [SolutionOn.family_metric, inv_one, one_pow, mul_one] at hh
    have hnorm := (mul_le_mul_of_nonneg_left hupper h.epsilon_pos.le).trans hδL
    have hdiv : -1 / (v - s) ≤ -δ :=
      (div_le_iff₀ hΔ).mpr (by nlinarith only [hnorm])
    exact hdiv.trans hh
  have hL₀ : U - v ≤ L₀ * (v - s) := by
    change U - v ≤ (2 * (|β⁻¹| + 1) / |θ|) * (v - s)
    rw [abs_of_pos (inv_pos.mpr hβ), abs_of_pos hθ]
    exact hlate
  have hL₁ : T - v ≤ L₁ * (v - s) := by
    change T - v ≤ (2 * σ / |θ|) * (v - s)
    rw [abs_of_pos hθ]
    exact hearly
  have hCv : 0 < Cd := distanceExpansionBound_pos _ _ _ _
  have hav : a ≤ v := has.trans hsv.le
  have hW' : (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hK hav (hvT.le.trans horder) hUb q)
      (conjugateKernelProbability S.base.metric K hK hav hvT.le hTb p)).toReal ≤
        D' * Real.sqrt (v - s) := by
    rw [riemannianWassersteinOne_comm]
    have hb : Cd ≤ D' * Real.sqrt (v - s) := by
      change Cd ≤ (2 * Cd / Real.sqrt |θ|) * Real.sqrt (v - s)
      rw [abs_of_pos hθ]
      have hm := mul_le_mul_of_nonneg_left hsqrt hCv.le
      calc
        Cd = Cd * 1 := (mul_one Cd).symm
        _ ≤ Cd * ((2 / Real.sqrt θ) * Real.sqrt (v - s)) := hm
        _ = _ := by ring
    exact hW.trans hb
  have hN := h.pointedNashEntropy_ge hS hK hg ha hTb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩)
    (by simpa only [one_pow, SolutionOn.family_metric] using hanchor) hsδ
  have hN' : -(Y + δ) ≤ pointedNashEntropy S.base.metric K s T p := by
    simpa only [SolutionOn.family_metric] using hN
  have hNs : -(Y + 1) ≤ pointedNashEntropy S.base.metric K s T p :=
    (by linarith only [h.epsilon_lt_one] : -(Y + 1) ≤ -(Y + δ)).trans hN'
  have hα := (crossPoleTransferExponent_spec n).1
  have hh := weighted_kernel_measure_comparison_bound hα.1 hα.2 (-1) (Y + 1) D' L₀ L₁
    (crossPoleTransfer_power_small n hβ hθ) S hS hK hg hflow hcarrier has hsv
    (hvT.le.trans horder) hvT.le hUb hTb q p hR hL₀ hL₁ hW' (Or.inr hNs)
  simpa only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, withDensity_const, one_smul,
    SolutionOn.family_metric, crossPoleTransferBound, n, D', L₀, L₁] using hh

end RicciFlow.Bamler.Structure
