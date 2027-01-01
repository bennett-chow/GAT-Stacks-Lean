/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.InitialCrossPotentialConstants

/-! # Initial cross-potential and entropy bounds in the original parameters -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original Nash and Wasserstein hypotheses and sufficient first-pole
selfsimilarity bound the later potential's mean against the first pole at
T-1 and bound the later pole's own Nash entropy from below at U-1.
The constants depend only on n,Y,D,β, independently of any later good-time
cutoff or second-pole selfsimilarity. -/
theorem IsAlmostSelfsimilar.initial_cross_potential_and_entropy_bounds
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D β w : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (horder : T ≤ U)
    (hsmall : δ ≤ initialCrossPotentialThreshold (Module.finrank ℝ E) Y D β)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hsep : |T - U| ≤ β⁻¹) (hw : w ∈ Icc (T - β⁻¹) T) (q : M) :
    let hδβ := hsmall.trans
      (initialCrossPotentialThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by simpa only [one_pow, mul_one] using hsep)
      (by simpa only [min_eq_left horder, one_pow, mul_one] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D →
    (∫ x, kernelPotential S.base.metric K (T - 1) U q x
      ∂conjugateKernelMeasure S.base.metric K T p (T - 1)) ≤
      initialCrossPotentialBound (Module.finrank ℝ E) Y D β ∧
    -initialCrossEntropyBound (Module.finrank ℝ E) Y D β ≤
      pointedNashEntropy S.base.metric K (U - 1) U q := by
  dsimp only
  intro hD
  let n := Module.finrank ℝ E
  let θ := initialCrossPotentialCutoff n β
  let u := T - 1
  let v := T - θ
  let Cd := distanceExpansionBound n Y D θ
  let D' := initialCrossPotentialTransportBudget n Y D β
  let L₀ := initialCrossPotentialLateBudget β
  let L₁ := initialCrossPotentialEarlyBudget n β
  have hθ := initialCrossPotentialCutoff_pos_le n hβ
  have hθβ : θ ≤ β := by linarith only [hθ.2.1, hβ]
  have hθone : θ ≤ 1 := by linarith only [hθ.2.2.1]
  have hinv : β⁻¹ ≤ θ⁻¹ := inv_anti₀ hθ.1 hθβ
  have hθinv : θ ≤ θ⁻¹ := hθone.trans ((one_le_inv₀ hθ.1).mpr hθone)
  have hsepθ : |T - U| ≤ θ⁻¹ * (1 : ℝ) ^ 2 := by
    simpa only [one_pow, mul_one] using hsep.trans hinv
  have hwθ : w ∈ Icc (min T U - θ⁻¹ * (1 : ℝ) ^ 2) (min T U) := by
    simp only [min_eq_left horder, one_pow, mul_one]
    exact ⟨by linarith only [hw.1, hinv], hw.2⟩
  have hvθ : v ∈ Icc (min T U - θ⁻¹ * (1 : ℝ) ^ 2)
      (min T U - θ * (1 : ℝ) ^ 2) := by
    simp only [min_eq_left horder, one_pow, mul_one]
    exact ⟨sub_le_sub_left hθinv T, le_rfl⟩
  have hW := h.wassersteinOne_le_from_terminal_band hS hK hg hflow hcarrier ha hTb hUb
    hθ.1 hsmall (by simpa only [one_pow] using hanchor) hsepθ hwθ hvθ q
    (by simpa only [mul_one] using hD)
  simp only [mul_one] at hW
  have hgap : U - T ≤ β⁻¹ := by linarith only [(abs_le.mp hsep).1]
  obtain ⟨hhalf, hupper, huv, hvT, hlate, hearly, hsqrt⟩ :=
    initial_cross_potential_time_budgets (T := T) ⟨hθ.1, hθ.2.2.1⟩ hβ hgap
  have hΔ : 0 < v - u := sub_pos.mpr huv
  have huδ : u ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) := by
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
    dsimp only [u, splittingStart, splittingEnd]
    simp only [one_pow, mul_one]
    exact ⟨sub_le_sub_left hi T, sub_le_sub_left h.epsilon_lt_one.le T⟩
  have hau : a ≤ u := ha.trans huδ.1
  have hR (x : M) : -1 / (v - u) ≤ metricScalarAt (S.base.metric u) x := by
    have hh := h.scalar_lower u huδ x
    simp only [SolutionOn.family_metric, inv_one, one_pow, mul_one] at hh
    have hdiv : -1 / (v - u) ≤ -1 := (div_le_iff₀ hΔ).mpr (by linarith only [hupper])
    exact hdiv.trans ((by linarith only [h.epsilon_lt_one] : (-1 : ℝ) ≤ -δ).trans hh)
  have hL₀ : U - v ≤ L₀ * (v - u) := by
    change U - v ≤ (2 * |β⁻¹| + 1) * (v - u)
    rw [abs_of_pos (inv_pos.mpr hβ)]
    exact hlate
  have hL₁ : T - v ≤ L₁ * (v - u) := hearly
  have hCv : 0 < Cd := distanceExpansionBound_pos _ _ _ _
  have hav : a ≤ v := hau.trans huv.le
  have hW' : (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hK hav (hvT.le.trans horder) hUb q)
      (conjugateKernelProbability S.base.metric K hK hav hvT.le hTb p)).toReal ≤
        D' * Real.sqrt (v - u) := by
    rw [riemannianWassersteinOne_comm]
    have hm := mul_le_mul_of_nonneg_left hsqrt hCv.le
    have hb : Cd ≤ D' * Real.sqrt (v - u) := by
      change Cd ≤ (2 * Cd) * Real.sqrt (v - u)
      nlinarith only [hm]
    exact hW.trans hb
  have hpower : 32 * (((1 / 2 : ℝ) / (1 - 1 / 2))) *
      (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 * L₁ ≤ 1 := by
    change 32 * (((1 / 2 : ℝ) / (1 - 1 / 2))) *
      (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 * (2 * θ) ≤ 1
    convert hθ.2.2.2 using 1
    ring
  have hh := integral_cross_potential_le_of_wassersteinOne_le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (-1) Y D' L₀ L₁ hpower S hS hK hg hflow hcarrier hau huv
    (hvT.le.trans horder) hvT.le hUb hTb q p hR hL₀ hL₁ hW' (Or.inr hanchor)
  refine ⟨hh.trans (le_max_right _ _), ?_⟩
  have hn : 0 < Module.finrank ℝ E := NeZero.pos _
  have hN := pointedNashEntropy_ge_of_wassersteinOne_le (-1) Y D' L₀ S hS hK hg
    hflow hcarrier hau huv hvT.le (hvT.le.trans horder) hTb hUb hn p q hR hL₀
    (by simpa only [riemannianWassersteinOne_comm] using hW') hanchor
  have hN' := pointedNashEntropy_ge_of_reference_le S hS hK hg hUb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩) hn hau
    (show u ≤ U - 1 from sub_le_sub_right horder 1)
    (show U - 1 < U by linarith) q hN
  exact (neg_le_neg (le_max_right _ _)).trans hN'

end RicciFlow.Bamler.Structure
