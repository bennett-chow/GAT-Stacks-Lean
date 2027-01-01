/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the prescribed volume in different bases.
-/
import WedgeOrder
import CanonicalMeasure

/-! # The canonical volume depends on the wedge of the rational basis -/

noncomputable section
open Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
variable {r : V → (Sℂ ⟶ X)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    {Q R : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}

/-- The coefficient of the local pluricanonical generator is unchanged
under every basis change with the prescribed top form. -/
theorem coefficient_of_wedge
    {v : V} (c : KltChart r E v) (ℓ : ℕ) (a : X.functionField) :
    exteriorPower.ιMulti X.functionField (Module.finrank ℂ F) Q =
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ F) R →
    rationalCoefficient c Q ℓ a = rationalCoefficient c R ℓ a := by
  intro h
  have hdet : Q.det R = 1 := by
    rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← h,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Q.det_self]
  unfold rationalCoefficient
  simp only [Projective.frame_det_change Q R, hdet, inv_one, one_mul]


/-- All the local volume tests agree as predicates on Borel measures,
including tests made with different choices of the regular tuple. -/
theorem volume_of_wedge
    (r : V → (Sℂ ⟶ X)) (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : X → X.Opens)
    (d : X → X.functionField) (S : X → (Sℂ ⟶ X) → ℝ) (C : ℝ) :
    exteriorPower.ιMulti X.functionField (Module.finrank ℂ F) Q =
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ F) R →
    IsCanonicalVolume r Q E ℓ U d S C = IsCanonicalVolume r R E ℓ U d S C := by
  intro h
  funext μ
  unfold IsCanonicalVolume
  simp only [coefficient_of_wedge _ _ _ h]

end MMPCheck
end
