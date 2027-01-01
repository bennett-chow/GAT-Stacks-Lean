/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.CrossPotentialEvolution

/-! # A cutoff-independent bound for the cross-potential mean -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- Propagation budget after a unit initial-moment estimate, a lower entropy
anchor, and a unit integrated heat-error estimate. It contains no cutoff. -/
def crossPotentialPropagationBound (A Y β : ℝ) : ℝ := ((β⁻¹ + 1) * A + Y + 1) / β

theorem crossPotentialPropagationBound_pos {A Y β : ℝ}
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (hβ : 0 < β) :
    0 < crossPotentialPropagationBound A Y β := by
  unfold crossPotentialPropagationBound
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Propagate the initial mean by integrating τ_U f_U against ν_T and
then dividing by τ_U≥β. The first-pole measure is retained throughout.
The actual bracket-error budget remains explicit for the weighted
comparison theorem to supply; there is no assumed derivative identity. -/
theorem integral_cross_potential_le_of_error_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b v T U W A Y β : ℝ} (hflow : Ioo a U ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a < T - 1) (hv : v ∈ Ico (T - 1) T) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hsep : β ≤ U - T) (hgap : U - T ≤ β⁻¹)
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (hW : -Y ≤ W) (p q : M)
    (hinitial : (∫ x, kernelPotential S.base.metric K (T - 1) U q x
      ∂conjugateKernelMeasure S.base.metric K T p (T - 1)) ≤ A)
    (herror : (∫ t in (T - 1)..v, ∫ x,
      |perelmanDifferentialBracket (S.base.metric t) (U - t)
        (kernelPotential S.base.metric K t U q) x - W|
          ∂conjugateKernelMeasure S.base.metric K T p t) ≤ 1) :
    (∫ x, kernelPotential S.base.metric K v U q x
      ∂conjugateKernelMeasure S.base.metric K T p v) ≤
        crossPotentialPropagationBound A Y β := by
  have hTU : T < U := sub_pos.mp (hβ.trans_le hsep)
  have hτ : 0 < U - v := sub_pos.mpr (hv.2.trans hTU)
  have hβτ : β ≤ U - v := by linarith only [hsep, hv.2]
  have hi := mul_le_mul_of_nonneg_left hinitial
    (show 0 ≤ U - (T - 1) by linarith only [hTU])
  have hi' := mul_le_mul_of_nonneg_right
    (show U - (T - 1) ≤ β⁻¹ + 1 by linarith only [hgap]) hA
  have hdim : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have hc : -(Module.finrank ℝ E : ℝ) / 2 - W ≤ Y := by linarith only [hW, hdim]
  have hl : 0 ≤ v - (T - 1) := sub_nonneg.mpr hv.1
  have hl' : v - (T - 1) ≤ 1 := by linarith only [hv.2]
  have hd := (mul_le_mul_of_nonneg_left hc hl).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hl' hY)
  have hp := integral_scaled_cross_potential_le_add_error S hS hflow hg hK ha hv.1 hv.2
    (hv.2.trans hTU) hTb hUb p q (W := W)
  have hb : (U - v) * (∫ x, kernelPotential S.base.metric K v U q x
      ∂conjugateKernelMeasure S.base.metric K T p v) ≤ (β⁻¹ + 1) * A + Y + 1 := by
    linarith only [hp, hi, hi', hd, herror]
  have hB : 0 ≤ (β⁻¹ + 1) * A + Y + 1 := by positivity
  have hquot : (∫ x, kernelPotential S.base.metric K v U q x
      ∂conjugateKernelMeasure S.base.metric K T p v) ≤
      ((β⁻¹ + 1) * A + Y + 1) / (U - v) := by
    apply (le_div_iff₀ hτ).mpr
    simpa only [mul_comm] using hb
  exact hquot.trans (div_le_div_of_nonneg_left hB hβ hβτ)

end RicciFlow.Bamler.Structure
