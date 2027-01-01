/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJacobianChange

/-! # The projection branch is an immersion -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- An analytic lift expressed on the original chart by Z.
The section equation is imposed on the entire open window. -/
def nativeDiscSectionBranch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : E → E) (s : E → ℂ) (b : E → E) (W : Set E) : Prop :=
  IsOpen W ∧ AnalyticOnNhd ℂ Z W ∧ ∀ w ∈ W,
    AnalyticAt ℂ s (Z w) ∧ AnalyticAt ℂ b (Z w) ∧
    s (Z w) ≠ 0 ∧ s (Z w) • w = b (Z w)

/-- The lift differential is injective throughout its window,
without a prior lower bound on the Jacobian. -/
def nativeDiscImmersionContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Z : E → E) (s : E → ℂ) (b : E → E) (W : Set E),
    nativeDiscSectionBranch Z s b W → ∀ w ∈ W,
      Function.Injective (fderiv ℂ Z w) ∧ (fderiv ℂ Z w).det ≠ 0

/-- Differentiate the local left inverse given by the section
quotient. No uniform inverse estimate is required on this ball. -/
theorem native_disc_immersion : nativeDiscImmersionContract := by
  intro E _ _ _ Z s b W h w hw
  obtain ⟨ho, hz, he⟩ := h
  obtain ⟨hs, hb, hn, _⟩ := he w hw
  let P := fun z => (s z)⁻¹ • b z
  have hp : DifferentiableAt ℂ P (Z w) :=
    (hs.differentiableAt.inv hn).smul hb.differentiableAt
  have hi : P ∘ Z =ᶠ[𝓝 w] id := by
    filter_upwards [ho.mem_nhds hw] with y hy
    obtain ⟨_, _, hn', eq⟩ := he y hy
    change (s (Z y))⁻¹ • b (Z y) = y
    rw [← eq, inv_smul_smul₀ hn']
  have hd := hi.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp w hp (hz w hw).differentiableAt, fderiv_id] at hd
  have hl : Function.LeftInverse (fderiv ℂ P (Z w)) (fderiv ℂ Z w) := by
    intro v
    exact congrArg (fun L : E →L[ℂ] E => L v) hd
  refine ⟨hl.injective, ?_⟩
  change (fderiv ℂ Z w).toLinearMap.det ≠ 0
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  exact hl.injective

end DifferentialGeometry.PDE.RicciFlow
end
