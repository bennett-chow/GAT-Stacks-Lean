/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted chart calculation for the weak initial current.
-/
import InitialWedge
import TestDdc
import ConstantTest
import GaugeCurrent

/-! # Compactly supported complementary forms

For a chart with real basis b, contract the determinant first by v
and then by w. Multiplying by the test function gives a test that
recovers the ordered (v,w) coefficient. Its complex Hessian recovers
the same ordered coefficient of the scalar complex Hessian.
-/

noncomputable section

open Bundle Manifold ComplexManifold Set Filter MeasureTheory ContinuousAlternatingMap
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
open FCapacityPotentialRicciFlowProof ComplexManifold.PotentialCurrent

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ}
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := E)

/-- Evaluate a top wedge on the frame b, with the two-form first. -/
def chartWedge (b : Module.Basis (Fin (m + 2)) ℝ E) (α : E [⋀^Fin 2]→L[ℝ] ℝ)
    (β : E [⋀^Fin m]→L[ℝ] ℝ) : ℝ :=
  domDomCongr (finCongr (Nat.add_comm 2 m))
    (wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ)) b

/-- In each real frame, a scalar test gives a form vanishing off its support.
It extracts the same coefficient from a two-form and from ddᶜ of the test. -/
theorem chart_complement (b : Module.Basis (Fin (m + 2)) ℝ E)
    (v w : E) (η : E → ℝ) (hη : ContDiff ℝ ∞ η) :
    ∃ τ : Form E E m, VanishesOff τ (tsupport η) ∧
      (∀ z, ∀ α : E [⋀^Fin 2]→L[ℝ] ℝ, chartWedge b α (τ z) = α ![v,w] * η z) ∧
      ∀ z, formDdc jPullbackSmooth τ z b = modelDdc η z v w := by
  have hd : Module.finrank ℝ E = m + 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let vol : E [⋀^Fin (m + 2)]→L[ℝ] ℝ := { b.det with cont := b.continuous_toMatrix.matrix_det }
  have hv : vol b = 1 := b.det_self
  let B := curryFin (curryFin vol v) w
  let β := constant_test B
  let f : C^∞⟮II, E; ℝ⟯ := ⟨η, hη.contMDiff⟩
  have hp (α : E [⋀^Fin 2]→L[ℝ] ℝ) : chartWedge b α B = α ![v,w] := by
    unfold chartWedge B
    rw [initial_wedge hd, ContinuousAlternatingMap.smul_apply, hv, smul_eq_mul, mul_one]
  refine ⟨f • β, ?_, ?_, ?_⟩
  · intro z hz
    change η z • β z = 0
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  · intro z α
    change chartWedge b α (η z • B) = _
    unfold chartWedge
    rw [ContinuousAlternatingMap.wedge_smul, domDomCongr_smul,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact (congrArg (η z * ·) (hp α)).trans (mul_comm _ _)
  intro z
  obtain ⟨hc, hj⟩ := constant_test_closed B
  rw [test_ddc_smul f β hc hj]
  let C := manifoldDdc J f f.contMDiff
  change chartWedge b (C z) B = _
  refine (hp (C z)).trans ?_
  have he := gauge_current_component f (ψ := id) (F := η)
    (z := z) contMDiffAt_id (EventuallyEq.rfl) v w
  unfold currentComponent at he
  rw [mfderiv_id] at he
  exact he.symm

end MMPCheck
end
