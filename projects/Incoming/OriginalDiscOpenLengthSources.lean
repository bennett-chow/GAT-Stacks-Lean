/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLength
import OriginalDiscOpenLocalSources

/-! # Intrinsic isometry across an algebraic deletion -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

/-- On each dense projective open the metric restricts exactly.
The completed isometry is fixed on the given points. -/
def nativeDiscIsoOpenLengthContract : Prop :=
  ∀ {l : ℕ} (w : Fin l → A) (hw : ∀ j, w j ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range w) = ⊤ →
    ∀ {M : Scheme.{0}} (j : M ⟶ Proj 𝒜) [IsClosedImmersion j]
      {Y : Type*} [TopologicalSpace Y] [T2Space Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (k : Y → Fin l),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (k p)) →
      ∀ (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω] (W : TopologicalSpace.Opens Ω)
        (V : M.Opens), (∀ x : Ω, x ∈ W ↔ m x.val ∈ V) →
        Dense (W : Set Ω) → ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
        (∀ x y : W, riemannianEDistOf (g.restrictOpen W) x y = riemannianEDistOf g x y) ∧
        ∀ [PreconnectedSpace Ω] [PreconnectedSpace W],
          let : LocallyCompactSpace Ω := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
          let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
          let : PseudoMetricSpace W := (g.restrictOpen W).toPseudoMetricSpace
          let Z := UniformSpace.Completion W
          let : PseudoMetricSpace Ω := g.toPseudoMetricSpace
          ∃! e : Z ≃ᵢ UniformSpace.Completion Ω,
            ∀ x : W, e (x : Z) = (x.val : UniformSpace.Completion Ω)

/-- The same scheme open and ambient metric as in the local result. -/
theorem native_disc_iso_open_length : nativeDiscIsoOpenLengthContract 𝒜 := by
  intro l w hw hbw M j _ Y _ _ m ε _ E _ _ _ _ _ c U k hc hu hW Ω _ W V hV hd g
  exact native_disc_open_length W hd g
    (native_disc_iso_open_local 𝒜 w hw hbw j m ε c U k hc hu hW Ω W V hV g)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_open_length))

end DifferentialGeometry.PDE.RicciFlow
end
