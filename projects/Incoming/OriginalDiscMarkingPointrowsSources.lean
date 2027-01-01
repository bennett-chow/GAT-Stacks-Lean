/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrows
import OriginalDiscMarkingPointpeakSources

/-! # Constructing the physical rows and marked limit on the compact curve -/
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
open DifferentialGeometry.Geometry

universe uChart uResolution

/-- Constructing the physical rows and marked limit on the compact curve. -/
def nativeDiscIsoMarkingPointrowsContract : Prop :=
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
        ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
          [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [PreconnectedSpace Y]
          {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
          (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (σ T : ℝ),
          σ < T → 0 < T → Ioo 0 T ⊆ D.regular → IsSolutionOn S →
          letI : MeasurableSpace Y := borel Y
          letI : BorelSpace Y := ⟨rfl⟩
          let g := S.family.metric
          let d := fun t x y => (riemannianEDistOf (g t) x y).toReal
          let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
          (∀ᶠ t in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (g t)) →
          (∀ x : Y, let r := chartAt F x
            ∀ V : Set F, IsCompact V → V ⊆ r.target →
              ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
                ‖pullbackMetricCoefficients h r.symm z -
                  pullbackMetricCoefficients (g t) r.symm z‖ ≤ B * (T - t)) →
          nativeDiscPointLength d (fun x y => (riemannianEDistOf h x y).toReal) T ∧
          nativeBumpGeometry S T univ ∧
          (∀ s ∈ Ioo 0 T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T) ∧
          nativeDiscHeatControl S T ∧
          ∃ P, nativeDiscPointHeat S T P ∧ nativeDiscPointCaloric d T P ∧
          nativeDiscPointPeak μ (Module.finrank ℝ F) T P ∧
          ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
            let ν := fun s y => nativeRowMeasure (μ s) (k s y)
            nativeDiscPointFocus S q T ν ∧ nativeDiscPointSpread q d ν T ∧
            let G := fun s y z =>
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscCompletedGap (ν s y) (ν s z)
            let : PseudoMetricSpace Y := h.toPseudoMetricSpace
            nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G

/-- Realize the same marked dual distance using the unique physical heat classes. -/
theorem native_disc_iso_marking_pointrows :
    nativeDiscIsoMarkingPointrowsContract 𝒜 := by
  intro ι _ w hw hgen M X X' _ _ _ p₀ π _ s' _ _ _ f _ j _ he hO hV hn hn' Y _ _ pts m
    hdim δ D₀ z hz hD
  obtain ⟨hp, hπ, hall, hδ, hpoint⟩ := native_disc_iso_marking_pointpeak 𝒜 w hw hgen
    p₀ π s' f j he hO hV hn hn' pts hdim D₀ z hz hD
  refine ⟨hp, hπ, hall, hδ, ?_⟩
  intro N _ _ tar q hq
  obtain ⟨e, he, hf, hstep⟩ := hpoint tar hq
  refine ⟨e, he, hf, ?_⟩
  intro F _ _ _ _ _ _ _ D S h σ T hσ ht hr hS g d μ hg hc
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : TopologicalSpace.MetrizableSpace Y := Manifold.metrizableSpace 𝓘(ℝ, F) Y
  obtain ⟨hl, hb, hsl, hv, P, hp, ht', hpeak, hrow⟩ := hstep S h σ T hσ ht hr hS hg hc
  have hlin (s) (hs : s ∈ Ioo 0 T) (t) (ht : t ∈ Ico s T) (x) :
      ∃ L : (Y →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ f, L f = P s t f x) ∧ L 1 = 1 ∧
        ∀ f : Y →ᵇ ℝ, (∀ y, 0 ≤ f y) → 0 ≤ L f := by
    have hi : Ico s T ⊆ Ioo 0 T := fun _ h => ⟨hs.1.trans_le h.1, h.2⟩
    obtain ⟨_, _, hL⟩ := native_proper_heat_operators S s T P hS
      (fun r h => hsl r (hi h)) (fun r h => hp.1 r (hi h))
    obtain ⟨L, he', h1, hpos, _⟩ := hL s ⟨le_rfl, hs.2⟩ t ht x
    exact ⟨L, he', h1, hpos⟩
  obtain ⟨k, hk⟩ := native_disc_marking_pointrows μ e T _ d P hv.2.1 hpeak ht' hp.2.2.2 hlin
  rw [show (⇑e : Y → N) = q from funext he] at hk
  exact ⟨hl, hb, hsl, hv, P, hp, ht', hpeak, k, hk, hrow k (fun s hs => (hk.1 s hs).1)⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointrows))

end DifferentialGeometry.PDE.RicciFlow
end
