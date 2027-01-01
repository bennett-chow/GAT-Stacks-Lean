/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointspread
import OriginalDiscMarkingPointcurveSources

/-! # The full completed gap and curve marking -/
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

open FCapacityCanonicalApproximation
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction

universe uChart uResolution

/-- The full completed gap and curve marking. -/
def nativeDiscIsoMarkingPointspreadContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (w : ι → A), (∀ i, w i ∈ 𝒜 1) →
    Algebra.adjoin (𝒜 0) (Set.range w) = ⊤ →
    ∀ {M X X' : Scheme.{0}} [IsIntegral M] [IsIntegral X] [IsIntegral X']
      (p₀ : M ⟶ X) (π : X ⟶ X') [IsSeparated π]
      (s' : X' ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s']
      [LocallyOfFiniteType (π ≫ s')] [IsProper ((p₀ ≫ π) ≫ s')]
      (f : X' ⟶ Spec (CommRingCat.of (𝒜 0))) [IsSeparated f]
      (j : M ⟶ Proj 𝒜) [IsClosedImmersion j],
      (p₀ ≫ π) ≫ f = j ≫ Proj.toSpecZero 𝒜 →
      (∃ O : X.Opens, Nonempty O ∧ IsIso (p₀ ∣_ O)) →
      (∃ V : X'.Opens, Nonempty V ∧ IsIso (π ∣_ V)) →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
        (pts : Y ≃ {g : Spec (CommRingCat.of ℂ) ⟶ M // g ≫ (p₀ ≫ π) ≫ s' = 𝟙 _}),
      let m := fun y => (pts y).val (IsLocalRing.closedPoint ℂ)
      nativeDiscPointDimension m 1 →
      ∀ {δ : Type*} (D₀ : δ → M.Opens) (z : δ → M),
      (∀ i, (D₀ i : Set M) = (closure {z i})ᶜ) →
      (∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ O : X.Opens, p₀ t ∈ O ∧ IsIso (p₀ ∣_ O)) →
      IsIso p₀ ∧ IsIso π ∧ nativeDiscPointDomain p₀ m = ⊤ ∧ IsEmpty δ ∧
      ∀ {N : Type*} [TopologicalSpace N] [T2Space N]
        (tar : N ≃ {g : Spec (CommRingCat.of ℂ) ⟶ X' // g ≫ s' = 𝟙 _}),
      let q := fun y => tar.symm
        ⟨(pts y).val ≫ (p₀ ≫ π), by rw [Category.assoc, (pts y).property]⟩
      Continuous q → ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
        (∀ a : N, {y | q y = a} = {e.symm a}) ∧
        ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
          [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y] [PreconnectedSpace Y]
          [MeasurableSpace Y] [BorelSpace Y]
          (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
          (ν : ℝ → N → Measure Y) (T : ℝ),
          let d := fun t x y => (riemannianEDistOf (g t) x y).toReal
          (∀ᶠ s in 𝓝[<] T, ∀ a, IsProbabilityMeasure (ν s a)) →
          nativeDiscPointSpread q d ν T →
          TendstoUniformly (fun s (p : Y × Y) => d s p.1 p.2)
            (fun p => (riemannianEDistOf h p.1 p.2).toReal) (𝓝[<] T) →
          let G := fun s y z =>
            let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
            nativeDiscCompletedGap (ν s y) (ν s z)
          let : PseudoMetricSpace Y := h.toPseudoMetricSpace
          nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G

/-- Apply the full completed gap estimate to the actual curve isomorphism. -/
theorem native_disc_iso_marking_pointspread :
    nativeDiscIsoMarkingPointspreadContract 𝒜 := by
  intro ι _ w hw hgen M X X' _ _ _ p₀ π _ s' _ _ _ f _ j _ he hO hV hn hn' Y _ _ pts m
    hdim δ D₀ z hz hD
  obtain ⟨hp, hπ, hall, hδ, hpoint⟩ := native_disc_iso_marking_pointcurve 𝒜 w hw hgen
    p₀ π s' f j he hO hV hn hn' pts hdim D₀ z hz hD
  refine ⟨hp, hπ, hall, hδ, ?_⟩
  intro N _ _ tar q hq
  obtain ⟨e, he, hf⟩ := hpoint tar hq
  refine ⟨e, he, hf, ?_⟩
  intro F _ _ _ _ _ _ _ _ _ g h ν T d hp hs hd
  have eq : q = ⇑e := (funext he).symm
  rw [eq] at hs ⊢
  exact native_disc_marking_pointspread.{0, _, _, _}.2 e g h ν T hp hs hd

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointspread))

end DifferentialGeometry.PDE.RicciFlow
end
