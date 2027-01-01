/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass
import OriginalTerminalCompletionSources

/-! # The mixed trace mass on the open locus -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
variable [MeasurableSpace E] [BorelSpace E]
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯

/-- The unnormalized mixed top form with one reference factor. -/
def nativeOpenTraceMassContract (α η : Form E M 2) : Prop :=
  IsClosedReal11 α → (∀ x v, v ≠ 0 → 0 < α x ![v, J x v]) →
  IsClosedReal11 η → (∀ x v, v ≠ 0 → 0 < η x ![v, J x v]) →
  nativeSmallLeviCutoffs η →
  ∀ (H B : ℝ) (u : Sc), 0 ≤ H → 0 ≤ B → (∀ x, u x ∈ Icc (-B) 0) →
    IsSemipositive11 (H • η + manifoldDdc J u u.contMDiff - α) →
    ∀ (k : ℕ) (b : Module.Basis (Fin ((k + 1) * 2)) ℝ E), IsComplexOriented b →
      ∀ C : ℝ, nativeMassCeiling b (castForm (by omega) (formWedgePow η (k + 1))) C →
        nativeMassCeiling b (castForm (by omega) (wedge η (formWedgePow α k))) (H ^ k * C)

open private even_comm from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

variable [T2Space M] [SecondCountableTopology M]

/-- Take the reference factor itself as the closed tail. -/
theorem native_open_trace_mass (α η : Form E M 2) : nativeOpenTraceMassContract α η := by
  intro ha hap he hep cut H B u hh hB hu hd k b hb C hc
  have hs := PositiveCone.isStronglyPositive_formWedgePow η he.2 hep 1
  have hm : formWedgePow η 1 = η := by
    rw [formWedgePow, formWedgePow, castForm_wedge_right, castForm_castForm, wedge_oneForm]
    exact castForm_rfl _
  rw [hm] at hs
  have h := native_open_mass α η ha hap he hep cut H B u hh hB hu hd (k + 1) k 1
    (by omega) b hb η he.1 (jPullback_eq_self_of_isClosedReal11 jPullbackSmooth he) hs C (by
      rw [even_comm (formWedgePow η k) η, castForm_castForm]
      rw [formWedgePow, castForm_castForm] at hc
      exact hc)
  rw [even_comm (formWedgePow α k) η, castForm_castForm] at h
  exact h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_open_trace_mass))

end DifferentialGeometry.PDE.RicciFlow
end
