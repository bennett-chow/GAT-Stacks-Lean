/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceSmallBudget

/-! # Small actual heat errors under common-time transport bounds -/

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

/-- The shared small-budget threshold bounds the actual ordinary heat
residual by the requested tolerance. Transport may be measured anywhere
in the original common-time band; all integrability and comparison data
are derived from the original two selfsimilar poles. -/
theorem IsAlmostSelfsimilar.kernelPotentialDifference_heat_error_le_of_common_transport
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ Y D β θ L w ζ : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hθ : 0 < θ) (hζ : 0 < ζ) (hlength : θ ≤ L) (horder : T ≤ U)
    (hsmall : δ ≤ potentialDifferenceSmallBudgetThreshold (Module.finrank ℝ E) Y D β θ L ζ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hanchorU : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q)
    (hsep : |T - U| ≤ β⁻¹) (hw : w ∈ Icc (T - β⁻¹) T) :
    let hρ := (potentialDifferenceSmallBudgetErrorTolerance_spec
      (Module.finrank ℝ E) θ L hζ).1
    let hδcap := hsmall.trans
      (potentialDifferenceSmallBudgetThreshold_spec (Module.finrank ℝ E) Y D L hβ hθ hζ).2.1
    let hδH := hδcap.trans (min_le_right _ _)
    let hδtransfer := (hδH.trans
      (potentialDifferenceHessianThreshold_spec (Module.finrank ℝ E) Y D L hβ hθ hρ).2.1).trans
        (min_le_left _ _)
    let hδtr := hδtransfer.trans (min_le_left _ _)
    let hδβ := (hδtr.trans (min_le_left _ _)).trans
      (crossPoleTransferThreshold_pos_le (Module.finrank ℝ E) (Y + 1) D hβ hθ).2.1
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by simpa only [one_pow, mul_one] using hsep)
      (by simpa only [min_eq_left horder, one_pow, mul_one] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D →
    let u := kernelPotentialDifference S.base.metric K T U 1 p q
    let F := fun t => ∫ x, |deriv (fun r => u r x) t -
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (u t) x|
        ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (T - L) (T - θ)) ∧ (∫ t in (T - L)..(T - θ), F t) ≤ ζ := by
  dsimp only
  intro hD
  let n := Module.finrank ℝ E
  let ρ := potentialDifferenceSmallBudgetErrorTolerance n θ L ζ
  have hρ := potentialDifferenceSmallBudgetErrorTolerance_spec n θ L hζ
  have hρζ : ρ ≤ ζ := by
    have hn : 0 ≤ (Real.sqrt θ)⁻¹ *
        (ρ + Real.sqrt (L - θ) * Real.sqrt ((n : ℝ) * ρ)) :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg θ))
        (add_nonneg hρ.1.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    exact (le_add_of_nonneg_left hn).trans hρ.2
  have ht := potentialDifferenceSmallBudgetThreshold_spec n Y D L hβ hθ hζ
  have hδH : δ ≤ potentialDifferenceHessianThreshold n Y D β θ L ρ :=
    hsmall.trans (ht.2.1.trans (min_le_right _ _))
  have hH := potentialDifferenceHessianThreshold_spec n Y D L hβ hθ hρ.1
  have hδtr : δ ≤ potentialDifferenceTransferThreshold n Y D β θ L :=
    hδH.trans (hH.2.1.trans (min_le_left _ _))
  have hh := h.kernelPotentialDifference_heat_error_on_long_band hsecond hS hK hg hflow
    hcarrier ha hTb hUb hβ hθ hlength horder hδtr hanchor hanchorU hsep hw hD
  exact ⟨hh.1, hh.2.trans ((ht.2.2 δ ⟨h.epsilon_pos, hsmall⟩).trans hρζ)⟩

end RicciFlow.Bamler.Structure
