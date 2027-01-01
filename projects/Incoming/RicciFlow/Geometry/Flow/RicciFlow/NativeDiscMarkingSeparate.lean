/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingLocus

/-! # Determining characters on one projective chart -/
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

/-- On a projective chart of a closed immersion the coefficient
and ratio values determine the entire section character. -/
def nativeDiscMarkingSeparateContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ k, v k ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ k,
      let V := Proj.basicOpen 𝒜 (v k)
      let W := i ⁻¹ᵁ V
      let r := Proj.awayToSection 𝒜 (v k) ≫ i.appLE V W le_rfl
      IsAffineOpen W ∧ ∀ f g : Γ(M, W) →+* ℂ,
        (∀ c : 𝒜 0, f (r (algebraMap (𝒜 0) (Away 𝒜 (v k)) c)) =
          g (r (algebraMap (𝒜 0) (Away 𝒜 (v k)) c))) →
        (∀ l, f (r (Away.isLocalizationElem (hv k) (hv l))) =
          g (r (Away.isLocalizationElem (hv k) (hv l)))) → f = g

/-- Lift through the two affine section maps and use the
degree-one generators in the homogeneous localization. -/
theorem native_disc_marking_separate : nativeDiscMarkingSeparateContract := by
  intro σ A _ _ _ 𝒜 _ M i _ β _ v hv hgen k V W r
  have ha := Proj.isAffineOpen_basicOpen 𝒜 (v k) (hv k) Nat.one_pos
  refine ⟨ha.preimage i, ?_⟩
  intro f g hc h
  apply RingHom.ext
  intro z
  obtain ⟨y, rfl⟩ := i.app_surjective V ha z
  obtain ⟨x, rfl⟩ := (Proj.basicOpenIsoAway 𝒜 (v k) (hv k)
    Nat.one_pos).commRingCatIsoToRingEquiv.surjective y
  rw [i.app_eq_appLE]
  change f (r x) = g (r x)
  have hx : x ∈ Algebra.adjoin (𝒜 0)
      (Set.range fun j => Away.isLocalizationElem (hv k) (hv j)) := by
    rw [native_disc_proj_span 𝒜 v hv hgen k]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap a => exact hc a
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

end DifferentialGeometry.PDE.RicciFlow
end
