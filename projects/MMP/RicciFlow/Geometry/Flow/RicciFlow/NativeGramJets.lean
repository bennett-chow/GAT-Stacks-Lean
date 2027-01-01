/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialJetSource

/-! # Matrix jets in a fixed real basis -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A single constant converts operator jets to entrywise
matrix jets in the chosen basis, at every order. -/
def nativeGramJetsContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (V : Set E) (k : ℕ) (C : ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ),
      IsOpen V → nativeJetBound V C k G →
      nativeJetBound V (D * C) k (fun z => Matrix.of fun i j => G z (b i) (b j))

open private jet_contract from RicciFlow.Geometry.Flow.RicciFlow.NativeCompactJets

private theorem linear_jets {E F Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : F →L[ℝ] Z) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (V : Set E) (k : ℕ) (C : ℝ) (G : E → F),
      IsOpen V → nativeJetBound V C k G → nativeJetBound V (D * C) k (A ∘ G) := by
  let D := max 1 ‖A‖
  have hD : 1 ≤ D := le_max_left _ _
  have hd := zero_lt_one.trans_le hD
  have hT (H) : ‖(D⁻¹ • A) H‖ ≤ ‖H‖ := by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ D⁻¹)]
    exact (inv_mul_le_iff₀ hd).mpr ((A.le_opNorm H).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg H)))
  refine ⟨D, hD, ?_⟩
  intro V k C G ho hg
  have h := native_jet_smul D (jet_contract ho (D⁻¹ • A) hT hg)
  have he : D • ((D⁻¹ • A) ∘ G) = A ∘ G := by
    funext z
    simp only [Pi.smul_apply, Function.comp_apply, smul_apply,
      smul_inv_smul₀ hd.ne']
  rw [he, Real.norm_of_nonneg hd.le] at h
  exact h

/-- Divide the fixed matrix conversion by its operator bound
before using the contraction estimate on the entire jet. -/
theorem native_gram_jets : nativeGramJetsContract := by
  intro E _ _ _ b
  let T : (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    { toFun := fun H => Matrix.of fun i j => H (b i) (b j)
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let A : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := T.toContinuousLinearMap
  exact linear_jets (E := E) A

end DifferentialGeometry.PDE.RicciFlow
end
