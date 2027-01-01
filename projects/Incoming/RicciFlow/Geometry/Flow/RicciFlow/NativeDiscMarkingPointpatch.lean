/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointsections
import Mathlib.Geometry.Manifold.Complex

/-! # Projective coordinate germs from local sections -/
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

/-- A regular projective patch together with holomorphicity of
every degree-zero fraction, without a generation assumption. -/
def nativeDiscPointPatch {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}}
    (i : X ⟶ Proj 𝒜) {β : Type*} (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (c : OpenPartialHomeomorph Y F) (z : F) (b : β) : Prop :=
  nativeDiscRegularPatch 𝒜 i v hv (m ∘ c.symm) (fun t => ε (c.symm t)) z b ∧
    ∀ a : Away 𝒜 (v b), ContDiffAt ℂ ∞
      (nativeDiscPatchEval 𝒜 i (m ∘ c.symm) (fun t => ε (c.symm t)) (v b) a) z

/-- Every projective morphism has regular patch evaluations on
the given compact complex manifold. Its ground scalars need only
be locally constant. No embedding of the target is required. -/
def nativeDiscMarkingPointpatchContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}} (i : X ⟶ Proj 𝒜)
    {β : Type*} (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ),
    nativeDiscPointSections F m ε →
    ∀ c : OpenPartialHomeomorph Y F, c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y →
    ∀ z ∈ c.target, ∀ b, i (m (c.symm z)) ∈ Proj.basicOpen 𝒜 (v b) →
      nativeDiscPointPatch 𝒜 i v hv m ε c z b

/-- Evaluate the actual regular section representing each fraction.
Degree-zero coefficients come from global sections, so compactness
makes their values locally constant even on a disconnected carrier. -/
theorem native_disc_marking_pointpatch : nativeDiscMarkingPointpatchContract := by
  intro σ A _ _ _ 𝒜 _ X i β v hv F _ _ Y _ _ _ _ m ε hm c hc z hz b hb
  let U := Proj.basicOpen 𝒜 (v b)
  let V := i ⁻¹ᵁ U
  let T := nativeDiscPatchEval 𝒜 i (m ∘ c.symm) (fun t => ε (c.symm t)) (v b)
  have hnear : ∀ᶠ y in 𝓝 z, i (m (c.symm y)) ∈ Proj.basicOpen 𝒜 (v b) :=
    (i.continuous.continuousAt.comp
      (hm.1.1.continuousAt.comp (c.continuousAt_symm hz))).eventually
      (U.isOpen.eventually_mem hb)
  have hall (a : Away 𝒜 (v b)) : ContDiffAt ℂ ∞ (T a) z := by
    let f := nativeDiscPatchEval 𝒜 i m ε (v b) a
    have hs : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f (c.symm z) := by
      apply hm.2 V _ hb (i.app U (Proj.awayToSection 𝒜 (v b) a))
      filter_upwards with y hy
      have h : i (m y) ∈ Proj.basicOpen 𝒜 (v b) := hy
      unfold f nativeDiscPatchEval
      rw [dite_eq_left h]
    exact contMDiffAt_iff_contDiffAt.mp
      (hs.comp z (contMDiffAt_symm_of_mem_maximalAtlas hc hz))
  refine ⟨⟨hnear, ?_, fun k => hall (Away.isLocalizationElem (hv b) (hv k))⟩, hall⟩
  intro a
  obtain ⟨u, hu⟩ := native_disc_marking_base 𝒜 i a
  let g := fun y => ε y (X.presheaf.germ ⊤ (m y) (by simp) u)
  have hg : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ) g := by
    intro y
    exact (hm.2 ⊤ y (by simp) u g (Eventually.of_forall fun _ _ => rfl)).mdifferentiableAt
      (by simp)
  have he (y) (hy : i (m (c.symm y)) ∈ Proj.basicOpen 𝒜 (v b)) :
      T (algebraMap (𝒜 0) (Away 𝒜 (v b)) a) y = g (c.symm y) := by
    have h : m (c.symm y) ∈ V := hy
    have eq := congrArg (X.presheaf.germ V (m (c.symm y)) h) (hu (v b) (hv b) V le_rfl)
    rw [CommRingCat.comp_apply, ← i.app_eq_appLE, X.presheaf.germ_res_apply] at eq
    have hy' : i ((m ∘ c.symm) y) ∈ Proj.basicOpen 𝒜 (v b) := hy
    unfold T nativeDiscPatchEval
    rw [dite_eq_left hy']
    exact congrArg (ε (c.symm y)) eq
  filter_upwards [hnear,
    (c.continuousAt_symm hz).eventually (hg.isLocallyConstant.eventually_eq (c.symm z))]
    with y hy h
  exact (he y hy).trans (h.trans (he z hb).symm)

end DifferentialGeometry.PDE.RicciFlow
end
