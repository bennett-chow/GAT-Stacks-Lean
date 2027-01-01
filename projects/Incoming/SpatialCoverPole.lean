/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCoverInputs
import SpatialProjectivePole

/-! # Comparison pole for the original Kähler cover -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}

open DifferentialGeometry.DifferentialForm (pullback)
local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas

omit [T2Space G] in
/-- The model supplied by the cover agrees with the coordinate model
on the whole compact resolution by equality of germs. Only the last
step restricts the pole to the prescribed open. -/
theorem spatial_cover_pole [IsIntegral M] [TopologicalSpace.NoetherianSpace X]
    (s : X ⟶ Sℂ) (p : M ⟶ X) (b₀ b₁ : ℕ)
    (j : M ⟶ Proj (grading b₀)) [IsClosedImmersion j]
    (i : X ⟶ Proj (grading b₁)) [IsClosedImmersion i]
    (r : G → (Sℂ ⟶ M)) (h : Met) : SpatialCoverPole s p b₀ b₁ j i r h := by
  intro hj hi hin hr m ε him hh f hl
  let := ordinaryTopology s
  intro q hq hcont ι A D hD
  have h₀ := native_disc_marking_pointgrading b₀
  have : IsProper (projectiveBase b₀) := h₀.2.2.2.2.1
  have : IsProper (p ≫ s) := by rw [← hj]; infer_instance
  obtain ⟨_, hs, _, hpar⟩ := native_disc_marking_pointchartsplit (gradeℂ b₀)
    j MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ) h₀.2.1 (p ≫ s) E r hin hr him
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (r y)
  obtain ⟨f', a, _, hl', H⟩ := cover_projective_atlas s i hi
  have eq := atlas_lines_unique s i f' f hl' hl
  subst f'
  obtain ⟨P, hP, he⟩ := H A
  let v : Fin (b₁ + 1) → MvPolynomial (Fin (b₁ + 1)) ℂ := MvPolynomial.X
  let hv : ∀ l, v l ∈ grading b₁ 1 := MvPolynomial.isHomogeneous_X ℂ
  let u := fun y => r y ≫ p
  have hu (y : G) : u y ≫ s = 𝟙 _ := by
    dsimp only [u]
    rw [Category.assoc, hr]
  have hg := (native_disc_marking_pointatlas (grading b₁) p s i v hv a P hP r hu hs).1
  let b := a ∘ u
  let Q := fun y => P (u y)
  obtain ⟨B', hb, _⟩ :=
    native_disc_marking_pointcurveforms b₁ (p ≫ i) m ε b Q hs hg
  have same : B' = D := by
    refine ambient_model_germ_eq hb.1 ?_ (cover_centered hcont hD)
    intro y
    filter_upwards [hcont.continuousAt.eventually (he (q y))] with t ht
    change P (u y) (schemeRatios (p ≫ i) (a (u y)) (r t)) = A.atCenter (q y) (q t)
    have hrat : schemeRatios (p ≫ i) (a (u y)) (r t) =
        schemeRatios i (a (u y)) (q t).val := by
      rw [hq t]
      funext l
      exact atlas_patch (grading b₁) p i (r t) _
        (Away.isLocalizationElem (𝒜 := grading b₁) (hv (a (u y))) (hv l))
    rw [hrat, show u y = (q y).val from (hq y).symm]
    exact ht.2
  subst B'
  have had := (native_disc_marking_pointgrading b₁).2.1
  have hpos := (native_disc_marking_pointpositive (grading b₁) (p ≫ i) v hv had
    E m ε D hs hb.2).1.2
  exact ⟨hb.2, hpos, fun V Ω hV hΩ hn =>
    spatial_projective_pole p b₀ b₁ j i m ε Ω h D hs hpar hh hpos b Q hg hb.1 V hV hΩ hn⟩


end MMPCheck.Projective
end
