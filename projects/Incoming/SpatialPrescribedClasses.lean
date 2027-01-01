/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialPrescribedInputs
import SpatialCoverPole

/-! # A common resolution for the prescribed projective classes -/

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


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

open MeasureTheory.RegularMassChart

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

omit [T2Space G] in
/-- Use the same open and labelled map throughout. The class at
zero requires only its given semipositivity and closedness. -/
theorem spatial_prescribed_classes.{w} [IsIntegral M] [TopologicalSpace.NoetherianSpace X]
    (p : M ⟶ X) (base : X ⟶ Sℂ) (b₀ b₁ : ℕ)
    (j : M ⟶ Proj (gradeℂ b₀)) [IsClosedImmersion j]
    (i : X ⟶ Proj (gradeℂ b₁)) [IsClosedImmersion i]
    (pt : G → (Sℂ ⟶ M)) (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (P Y : Form E G 2) (b : ℝ) :
    SpatialPrescribedClasses.{_,_,w} p base b₀ b₁ j i pt Ω h P Y b := by
  unfold SpatialPrescribedClasses
  intro m ε hj hi hin hr him kh top hn closed semi path
  obtain ⟨⟨V,hV,hΩ⟩,f,lines,hq⟩ := path
  let := ordinaryTopology base
  obtain ⟨q,hq,cont,covers⟩ := hq
  have h₀ := native_disc_marking_pointgrading b₀
  have : IsProper (baseℂ b₀) := h₀.2.2.2.2.1
  have : IsProper (p ≫ base) := by rw [← hj]; infer_instance
  obtain ⟨_,sec,_,_⟩ := native_disc_marking_pointchartsplit (gradeℂ b₀)
    j MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ) h₀.2.1 (p ≫ base) E pt hin hr him
  have build {ι : Type w} (A : KahlerCover (fun y => (f y).rep) ι) :=
    spatial_cover_pole base p b₀ b₁ j i pt h hj hi hin hr him kh f lines q hq cont A
  obtain ⟨_,A,hA⟩ := covers (b / 2) ⟨half_pos top, half_lt_self top⟩
  refine ⟨sec,(build A _ hA).2.2 V Ω hV hΩ hn, ?_, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with e | e
    · subst t
      simpa using And.intro closed semi
    obtain ⟨_,B,hB⟩ := covers t ⟨e,ht.2⟩
    exact ⟨hB.1,hB.1.2,(build B _ hB).2.1⟩
  · intro t ht
    obtain ⟨_,B,hB⟩ := covers t ht
    exact (build B _ hB).1


end MMPCheck.Projective
end
