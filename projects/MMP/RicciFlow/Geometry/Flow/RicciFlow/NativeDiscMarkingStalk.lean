/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingReturn

/-! # The projected local evaluation -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

/-- Equality of the projected point determines the full local
evaluation when both maps preserve the given complex scalars. -/
def nativeDiscMarkingStalkContract : Prop :=
  ∀ {M X : Scheme.{0}} (p : M ⟶ X) {Y : Type*} (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (b : ℂ →+* Γ(X, ⊤)),
    (∀ y a, ε y (M.presheaf.germ (p ⁻¹ᵁ ⊤) (m y) (by simp) (p.app ⊤ (b a))) = a) →
    let F : Y → Σ x : X, (X.presheaf.stalk x →+* ℂ) :=
      fun y => ⟨p (m y), (ε y).comp (p.stalkMap (m y)).hom⟩
    ∀ x y, F x = F y ↔ p (m x) = p (m y)

private lemma projected_local_ext {X : Scheme.{0}} (b : ℂ →+* Γ(X, ⊤))
    (t u : X) (f : X.presheaf.stalk t →+* ℂ) (g : X.presheaf.stalk u →+* ℂ)
    [IsLocalHom f] [IsLocalHom g]
    (hf : ∀ a, f (X.presheaf.germ ⊤ t (by simp) (b a)) = a)
    (hg : ∀ a, g (X.presheaf.germ ⊤ u (by simp) (b a)) = a) (h : t = u) :
    (⟨t, f⟩ : Σ x : X, X.presheaf.stalk x →+* ℂ) = ⟨u, g⟩ := by
  subst u
  suffices he : f = g by rw [he]
  apply RingHom.ext
  intro a
  let c := X.presheaf.germ ⊤ t (by simp) (b (g a))
  have hne : ¬IsUnit (a - c) := by
    rw [← isUnit_map_iff g, isUnit_iff_ne_zero, map_sub, show g c = g a from hg _, sub_self]
    exact not_not.mpr rfl
  rw [← isUnit_map_iff f, isUnit_iff_ne_zero, map_sub, show f c = g a from hf _] at hne
  exact sub_eq_zero.mp (not_not.mp hne)

/-- The scalar sections fix each local homomorphism into the base
field once the underlying point is known. -/
theorem native_disc_marking_stalk : nativeDiscMarkingStalkContract := by
  intro M X p Y m ε _ b hb F x y
  refine ⟨fun h => congrArg Sigma.fst h, ?_⟩
  have h (z : Y) (a : ℂ) :
      ((ε z).comp (p.stalkMap (m z)).hom)
        (X.presheaf.germ ⊤ (p (m z)) (by simp) (b a)) = a := by
    exact (congrArg (ε z) (p.germ_stalkMap_apply ⊤ (m z) (by simp) (b a))).trans (hb z a)
  exact projected_local_ext b _ _ _ _ (h x) (h y)

end DifferentialGeometry.PDE.RicciFlow
end
