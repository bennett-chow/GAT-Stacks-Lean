/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceSourceSmallBudget

/-! # Small actual heat errors under the original mixed-time transport bounds -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The two original mixed-time transport bounds yield an arbitrarily
small ordinary heat-residual integral for the actual potential difference.
The already selected small-budget threshold suffices; no new choice or
measure-comparison premise is introduced. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_heat_error_of_source_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D θ L ζ : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hlength : θ ≤ L) (horder : T ≤ U)
    (hsmall : δ ≤ potentialDifferenceSourceSmallBudgetThreshold (Module.finrank ℝ E) Y D θ L ζ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hsep : |T - U| ≤ 1) :
    let hav : a ≤ T - 10 := by
      have hδ10 : δ ≤ 1 / 10 := hsmall.trans (min_le_left _ _)
      have hinv := inv_anti₀ h.epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ T - 1 := hav.trans (by linarith)
    let hwT : T - 1 ≤ T := by linarith
    let hvT : T - 10 ≤ T := by linarith
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw hwT hTb p)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans horder) hUb q)
      (conjugateKernelProbability S.base.metric K hK hav hvT hTb p)).toReal ≤ D →
    let u := kernelPotentialDifference S.base.metric K T U 1 p q
    let F := fun t => ∫ x, |deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (u t) x|
        ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (T - L) (T - θ)) ∧ (∫ t in (T - L)..(T - θ), F t) ≤ ζ := by
  dsimp only
  intro hD0 hD1
  let n := Module.finrank ℝ E
  let ρ := potentialDifferenceSmallBudgetErrorTolerance n θ L ζ
  have hρ := potentialDifferenceSmallBudgetErrorTolerance_spec n θ L hζ
  have hρζ : ρ ≤ ζ := by
    have hn : 0 ≤ (Real.sqrt θ)⁻¹ *
        (ρ + Real.sqrt (L - θ) * Real.sqrt ((n : ℝ) * ρ)) :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg θ))
        (add_nonneg hρ.1.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    exact (le_add_of_nonneg_left hn).trans hρ.2
  have hδ : δ ≤ potentialDifferenceSmallBudgetThreshold n Y (2 * D) 1 θ L ζ :=
    hsmall.trans (min_le_right _ _)
  have ht := potentialDifferenceSmallBudgetThreshold_spec n Y (2 * D) L
    (by norm_num : (0 : ℝ) < 1) hθ hζ
  have hδH : δ ≤ potentialDifferenceHessianThreshold n Y (2 * D) 1 θ L ρ :=
    hδ.trans (ht.2.1.trans (min_le_right _ _))
  have hH := potentialDifferenceHessianThreshold_spec n Y (2 * D) L
    (by norm_num : (0 : ℝ) < 1) hθ hρ.1
  have hδtr : δ ≤ potentialDifferenceTransferThreshold n Y (2 * D) 1 θ L :=
    hδH.trans (hH.2.1.trans (min_le_left _ _))
  have hδ10 : δ ≤ 1 / 10 := hsmall.trans (min_le_left _ _)
  have hinv := inv_anti₀ h.epsilon_pos hδ10
  norm_num at hinv
  have ha' : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
  have hav : a ≤ T - 10 := by linarith only [ha', hinv]
  have haw : a ≤ T - 1 := hav.trans (by linarith)
  have hwT : T - 1 ≤ T := by linarith
  have hW := kernel_common_time_wasserstein_le_of_mixed_time_bounds hK haw hav hwT
    (by linarith : T - 10 ≤ T) (hwT.trans horder) hTb hUb p q hD0 hD1
  have hW' : (riemannianWassersteinOne (S.base.metric (T - 1))
      (conjugateKernelProbability S.base.metric K hK haw hwT hTb p)
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans horder) hUb q)).toReal ≤
        2 * D := by linarith only [hW]
  have hh := h.kernelPotentialDifference_heat_error_on_long_band hsecond hS hK hg hflow
    hcarrier ha hTb hUb (by norm_num) hθ hlength horder hδtr hanchor hanchorU
    (by simpa only [inv_one] using hsep) (by simpa only [inv_one] using
      (show T - 1 ∈ Icc (T - 1) T from ⟨le_rfl, hwT⟩)) hW'
  exact ⟨hh.1, hh.2.trans ((ht.2.2 δ ⟨h.epsilon_pos, hδ⟩).trans hρζ)⟩

end RicciFlow.Bamler.Structure
