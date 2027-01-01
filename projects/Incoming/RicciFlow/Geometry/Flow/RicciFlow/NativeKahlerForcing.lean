/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeJetPrecomposition

/-! # Stationary Kähler forcing in real coordinates -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- For L the logarithm of the physical chart volume, this is
minus twice the complex Hessian on the ordered pair (v,Jw).
The two slots are real coordinate vectors. -/
def nativeKahlerForcing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E → ℝ) (v w z : E) : ℝ :=
  -(fderiv ℝ (fderiv ℝ L) z v w + fderiv ℝ (fderiv ℝ L) z (Complex.I • w) (Complex.I • v))

/-- Control of L through order three gives the whole first jet
of the forcing, uniformly in the two unit directions. -/
def nativeKahlerForcingContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (L : E → ℝ) (C : ℝ), IsOpen U → nativeJetBound U C 3 L →
    ∀ v w : E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      nativeJetBound U (C + C) 1 (nativeKahlerForcing L v w)

open private jet_zero jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private jet_plus from RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts
open private jet_contract from RicciFlow.Geometry.Flow.RicciFlow.NativeCompactJets

/-- Evaluate the second derivative in each pair of directions,
retaining a derivative and its half-Hölder bound after evaluation. -/
theorem native_forcing_bound : nativeKahlerForcingContract := by
  intro E _ _ U L C hu h v w hv hw
  have he (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      nativeJetBound U C 1 (fun z => fderiv ℝ (fderiv ℝ L) z a b) := by
    refine jet_congr hu ((h.2 b hb).2 a ha) ?_
    intro z hz
    have hd : DifferentiableAt ℝ (fderiv ℝ L) z :=
      (((jet_zero h).1 z hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    dsimp only
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  have h₁ := he v w hv hw
  have h₂ := he (Complex.I • w) (Complex.I • v) (by simpa [norm_smul] using hw)
    (by simpa [norm_smul] using hv)
  exact jet_contract hu (-(ContinuousLinearMap.id ℝ ℝ)) (fun z => by simp)
    (jet_plus hu h₁ h₂)

end DifferentialGeometry.PDE.RicciFlow
end
