/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrank
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! # Affine source rings from the normal projective variety -/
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

open DifferentialGeometry.Geometry

open scoped BoundedContinuousFunction

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

/-- The complex scalars of the given scheme over Spec ℂ. -/
def nativeDiscPointScalars {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ)) :
    ℂ →+* Γ(X, ⊤) :=
  s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom

/-- Pass from the normal stalks and function field dimension of
the projective source to every nonempty affine open, with the
same scalar action on each restriction. -/
def nativeDiscMarkingPointnormalContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}} [IsIntegral X]
    (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] {β : Type*} [Finite β] (v : β → A),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s] (n : ℕ),
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      let b := nativeDiscPointScalars s
      (letI : Algebra ℂ X.functionField :=
         ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp b).toAlgebra
       Algebra.trdeg ℂ X.functionField ≤ ↑n) →
      AlgebraicGeometry.IsNoetherian X ∧
      ∀ V : X.Opens, IsAffineOpen V → Nonempty V →
        IsNoetherianRing Γ(X, V) ∧ IsIntegrallyClosed Γ(X, V) ∧
        ∃ _ : Algebra ℂ Γ(X, V), (∀ a, algebraMap ℂ Γ(X, V) a =
          X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (b a)) ∧
          Algebra.trdeg ℂ Γ(X, V) ≤ ↑n

private lemma source_affine_normal (X : Scheme.{0}) [IsIntegral X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (V : X.Opens) (hv : IsAffineOpen V) [Nonempty V] :
    IsIntegrallyClosed Γ(X, V) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  let q : PrimeSpectrum Γ(X, V) := ⟨P, hP.isPrime⟩
  let y : V := hv.isoSpec.inv q
  have hy : hv.primeIdealOf y = q := by
    exact (Scheme.Hom.comp_apply hv.isoSpec.inv hv.isoSpec.hom q).symm.trans
      (congrArg (fun f : Spec Γ(X, V) ⟶ Spec Γ(X, V) => f q) hv.isoSpec.inv_hom_id)
  let := X.presheaf.algebra_section_stalk y
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk y.val) P := by
    have h := hv.isLocalization_stalk y
    rw [hy] at h
    exact h
  have := hn y.val
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk y.val)
      (Localization.AtPrime P)).toRingEquiv

private lemma source_affine_dimension (X : Scheme.{0}) [IsIntegral X]
    (b : ℂ →+* Γ(X, ⊤)) (V : X.Opens) [Nonempty V] (n : ℕ)
    (hd : letI : Algebra ℂ X.functionField :=
            ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp b).toAlgebra
          Algebra.trdeg ℂ X.functionField ≤ ↑n) :
    ∃ _ : Algebra ℂ Γ(X, V), (∀ a, algebraMap ℂ Γ(X, V) a =
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (b a)) ∧
      Algebra.trdeg ℂ Γ(X, V) ≤ ↑n := by
  let r := X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
  let : Algebra ℂ Γ(X, V) := (r.hom.comp b).toAlgebra
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp b).toAlgebra
  let G : Γ(X, V) →ₐ[ℂ] X.functionField :=
    { (X.germToFunctionField V).hom with
      commutes' := by
        intro a
        change X.germToFunctionField V (r (b a)) =
          X.presheaf.germ ⊤ (genericPoint X) (by simp) (b a)
        unfold Scheme.germToFunctionField r
        rw [X.presheaf.germ_res_apply] }
  exact ⟨inferInstance, fun _ => rfl,
    (trdeg_le_of_injective G (X.germToFunctionField_injective V)).trans hd⟩

/-- Finite homogeneous generation gives compactness via the
projective embedding. Finite type over ℂ gives local Noetherianity.
Normality and dimension then restrict along the actual germs. -/
theorem native_disc_marking_pointnormal : nativeDiscMarkingPointnormalContract := by
  classical
  intro σ A _ _ _ 𝒜 _ X _ i _ β _ v ha s _ n hn b hd
  have : Algebra.FiniteType (𝒜 0) A := by
    refine ⟨(Set.finite_range v).toFinset, ?_⟩
    rwa [Set.Finite.coe_toFinset]
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := QuasiCompact.compactSpace_of_compactSpace (i ≫ Proj.toSpecZero 𝒜)
  have hX : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  refine ⟨hX, ?_⟩
  intro V hv hV
  exact ⟨IsLocallyNoetherian.component_noetherian ⟨V, hv⟩, source_affine_normal X hn V hv,
    source_affine_dimension X b V n hd⟩

end DifferentialGeometry.PDE.RicciFlow
end
