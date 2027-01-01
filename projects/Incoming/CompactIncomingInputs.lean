/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu point and curve heat distances.
-/
import PointIncoming
import LocalCurveInputs
import SharpRowInputs

/-! # One distance statement for the point and the given analytic curve -/

noncomputable section
open AlgebraicGeometry CategoryTheory Manifold
open AlgebraicGeometry.AffineComplexCoordinates AlgebraicGeometry.ProjectiveComplexPoints
open Set Filter Metric GromovHausdorff MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "IC" => 𝓘(ℂ, PointModel)
local notation "II" => 𝓘(ℝ, PointModel)

/-- On a compact source the terminal metric lives on the whole manifold.
Both extrema use the actual rows and the marked proper completions. -/
def CompactIncoming {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y N W : Type} [TopologicalSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [ConnectedSpace Y]
    [CompactSpace Y] [TopologicalSpace N] [TopologicalSpace W]
    {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (p : Y → W) (r : W → N) : Prop :=
  let I := RealTimeInterval.openInterval 0 T τ hτ
  let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) I := { base := { metric := g } }
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let μ := fun s => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g s)
  IsSolutionOn S ∧ nativeDiscPointSource g T p r ∧
  ∃ h, nativeDiscPointLimit g h T ∧
  ∃ P, nativeDiscPointHeat S T P ∧
  ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ (r ∘ p) T P k ∧
    let ρ := fun s y => nativeRowMeasure (μ s) (k s y)
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    let C := UniformSpace.Completion Y
    ∃ D, SharpRows (F := F) T g ρ D ∧
      MarkedTarget (F := F) T g p r (fun x : Y => (x : C)) (r ∘ p) D

/-- The projective point branch, including the proper and terminal metrics
and their unique identification. -/
def SharpPoint : Prop :=
  ∀ {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X']
    (π : X ⟶ X') (s' : X' ⟶ Sℂ)
    (_ : HasProjectiveEmbedding (π ≫ s')) (_ : HasProjectiveEmbedding s')
    (_ : Order.krullDim X = 0)
    (_ : ∃ G : X'.Opens, Nonempty G ∧ IsIso (π ∣_ G)),
    IsIso π ∧ Order.krullDim X' = 0 ∧
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ∧
    (∀ y : X', IsRegularLocalRing (X'.presheaf.stalk y)) ∧
    (∀ G : X'.Opens, Nonempty G → G = ⊤) ∧
    let Y := OverPoint (π ≫ s')
    let N := OverPoint s'
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    let q := complexPointMap (π ≫ s') s' π rfl
    ∃ _ : Subsingleton Y, ∃ _ : Subsingleton N,
    ∃ _ : ConnectedSpace Y, ∃ _ : T2Space Y, ∃ _ : CompactSpace Y,
    ∃ _ : ConnectedSpace N, ∃ _ : T2Space N, ∃ _ : CompactSpace N,
    ∃ _ : ChartedSpace PointModel Y, ∃ _ : IsManifold IC ∞ Y,
    ∃ _ : ChartedSpace PointModel N, ∃ _ : IsManifold IC ∞ N,
    ∃ (h : SmoothRiemannianMetric II Y) (hN : SmoothRiemannianMetric II N),
    (∀ k : SmoothRiemannianMetric II Y, k = h) ∧
    (∀ k : SmoothRiemannianMetric II N, k = hN) ∧
    ∃ b : Y ≃ₘ⟮II, II⟯ N, (∀ x, b x = q x) ∧
    ContMDiff IC IC ∞ b ∧ ContMDiff IC IC ∞ b.symm ∧
    h = Diffeomorph.pullbackMetricCross hN b ∧
    (let : PseudoMetricSpace Y := h.toPseudoMetricSpace
     let : PseudoMetricSpace N := hN.toPseudoMetricSpace
     Isometry (q : Y → N) ∧
     ∃! e : UniformSpace.Completion Y ≃ᵢ UniformSpace.Completion N,
       ∀ x : Y, e x = (q x : UniformSpace.Completion N)) ∧
    ∀ (g : ℝ → SmoothRiemannianMetric II Y) (T τ : ℝ) (hτ : τ ∈ Ioo 0 T),
    g = (fun _ => h) ∧
    let I := RealTimeInterval.openInterval 0 T τ hτ
    let S : SolutionOn (I := II) (M := Y) I := { base := { metric := g } }
    IsSolutionOn S ∧ nativeDiscPointLimit g h T ∧
    PointHeat q h S T ∧ CompactIncoming (F := PointModel) hτ g id q

end MMPCheck
end

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints MMPCheck.Projective
namespace DifferentialGeometry.PDE.RicciFlow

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

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open MMPCheck _root_.Metric _root_.GromovHausdorff
open AlgebraicGeometry.AffineComplexCoordinates

set_option maxHeartbeats 2200000 in
-- All label and volume data use the same two projective point spaces.
/-- Use the given curve and its proper solution on the same labels. -/
def _root_.MMPCheck.Projective.SharpCurve : Prop :=
  ∀ {n t : ℕ} {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X']
    (π : X ⟶ X')
    (j : X ⟶ Proj (grading n)) [IsClosedImmersion j]
    (i' : X' ⟶ Proj (grading t)) [IsClosedImmersion i'] (s' : X' ⟶ Sℂ)
    (_ : i' ≫ projectiveBase t = s') (_ : j ≫ projectiveBase n = π ≫ s')
    (_ : Order.krullDim X = 1) (_ : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (_ : ∃ O : X'.Opens, Nonempty O ∧ IsIso (π ∣_ O))
    (_ : ∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)),
    IsIso π ∧ (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ∧
    let Y := OverPoint (π ≫ s')
    let N := OverPoint s'
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    let q := complexPointMap (π ≫ s') s' π rfl
    let m := fun y : Y => π (underlyingPoint (π ≫ s') y)
    ∃ _ : CompactSpace Y, ∃ _ : T2Space Y, ∃ _ : ConnectedSpace Y,
    ∃ _ : CompactSpace N, ∃ _ : T2Space N, ∃ _ : ConnectedSpace N,
    ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
    ∃ f : OverPoint (π ≫ s') → Projectivization ℂ (Fin (n + 1) → ℂ),
      ∃ hf : Topology.IsClosedEmbedding f,
      (∀ (y : OverPoint (π ≫ s')) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (j (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f y).rep P = 0)) ∧
    ∃ f' : OverPoint s' → Projectivization ℂ (Fin (t + 1) → ℂ),
      Topology.IsClosedEmbedding f' ∧
      (∀ (y : OverPoint s') (P : MvPolynomial (Fin (t + 1)) ℂ), P.IsHomogeneous 1 →
        (P ∈ (i' (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
          MvPolynomial.eval (f' y).rep P = 0)) ∧
    ∀ (F : Type uChart) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F],
      Module.finrank ℂ F = 1 →
    ∃ _ : ChartedSpace F Y, ∃ _ : IsManifold 𝓘(ℂ, F) ∞ Y,
      nativeDiscPointCompatible n j F (fun y : Y => y.val) ∧
      ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z]
        (p : Z → Y), Function.Bijective p → AnalyticGerms F (fun y => (f y).rep) p →
      ∃ a : Z ≃ₜ Y, (∀ z, a z = p z) ∧
        (∃! b : Z ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ Y, ∀ z, b z = p z) ∧
      ∃ _ : CompactSpace Z, ∃ _ : T2Space Z, ∃ _ : ConnectedSpace Z,
      ∀ {ι η : Type*} (A : KahlerCover (fun y => (f y).rep) ι)
        (B : KahlerCover (fun y => (f' y).rep) η),
      ∃ B₀ B₁ : Form F Z 2, ModelsCover A p B₀ ∧ ModelsCover B (q ∘ p) B₁ ∧
        (∀ C, ModelsCover A p C → C = B₀) ∧ (∀ C, ModelsCover B (q ∘ p) C → C = B₁) ∧
        letI : MeasurableSpace Z := borel Z
        letI : BorelSpace Z := ⟨rfl⟩
        ∀ T : ℝ, 0 < T →
        ∀ A' χ' : Form F Z 2,
        let D := ambientDdc (F := F) (id : Y → Y) f hf p
        D.mkQ B₀ = D.mkQ A' → D.mkQ B₁ = D.mkQ A' + T • D.mkQ χ' →
        ∀ (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F) (P : Z → F → ℝ)
          (φ : ℝ → C^∞⟮𝓘(ℝ, F), Z; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Z),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞
          (fun a : ℝ × Z => φ a.1 a.2) (Ioo 0 T ×ˢ univ) →
        (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
          canonicalFundamentalForm (g s) = A' + s • χ' +
            manifoldDdc (canonicalRealTangentJ (E := F) (M := Z)) (φ s) (φ s).contMDiff) →
        CurveInput.ChartEquation T E χ' P φ g →
        (∃! ν : Measure Z, ∀ v, HasVolumeGerm ν E v (Real.exp ∘ P v)) ∧
        (∀ ν : Measure Z, (∀ v, HasVolumeGerm ν E v (Real.exp ∘ P v)) →
          DensitySlope ν E χ' ∧
          ∃ a b : C^∞⟮𝓘(ℝ, F), Z; ℝ⟯,
            DensitySlope (gaugeVolume ν b) E (T⁻¹ • (B₁ - B₀)) ∧
            CurveSolution T B₀ B₁ (gaugeVolume ν b) (gaugePotential a b φ) g) ∧
        LabelledHeat g p q T (m ∘ p) ∧
        ∀ (τ : ℝ) (hτ : τ ∈ Ioo 0 T), CompactIncoming (F := F) hτ g p q

end DifferentialGeometry.PDE.RicciFlow
end
