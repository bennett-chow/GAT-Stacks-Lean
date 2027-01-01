/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMarkingInputs
import SpatialMarkedMap
import SpatialOriginComparison

/-! # Recovery of the initial class and horizontal comparison -/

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

variable {Z : Scheme.{0}}

open private class_model from SpatialCoverGram

omit [T2Space B] [FiniteDimensional ℂ F] in
/-- The class path on the contraction at zero supplies both the
open where it is an isomorphism and the closed ambient form. -/
theorem spatial_marked_origin.{w} [IsIntegral M] (p : M ⟶ Z) (base : Z ⟶ Sℂ) (d a : ℕ)
    (j : M ⟶ Proj (gradeℂ d)) [IsClosedImmersion j]
    (i : Z ⟶ Proj (gradeℂ a)) [IsClosedImmersion i]
    (pt : G → (Sℂ ⟶ M)) (Ω : TopologicalSpace.Opens G) (P : Form E G 2)
    (l : G → Projectivization ℂ (Fin (a + 1) → ℂ))
    (e : Projectivization ℂ (Fin (a + 1) → ℂ) → B) (k : SmoothRiemannianMetric IF B) :
    SpatialMarkedOrigin.{_,_,_,_,w} p base d a j i pt Ω P l e k := by
  unfold SpatialMarkedOrigin
  intro m ε f hj hi hr hin him path line affine
  have localIso (y : Ω) : ∃ V : Z.Opens, p (m y.val) ∈ V ∧ IsIso (p ∣_ V) := by
    obtain ⟨V,hV,hΩ⟩ := path.1
    exact hV _ ((hΩ _).mp y.property)
  obtain ⟨ret,smooth,inj⟩ := spatial_marked_map (E := E) p base d a j i pt Ω l e hj hi hr hin him
    localIso line affine
  have sec := (native_disc_marking_pointcompatible d j E pt him).1
  have cl := (class_model p base a i pt Ω P 0 1 (1 / 2) hi hr sec path
    ⟨by norm_num,by norm_num⟩).1
  rw [smul_zero,add_zero] at cl
  obtain ⟨c,hc,low⟩ := spatial_origin_comparison p base a i pt Ω P k f hi hr sec path ret smooth
  refine ⟨cl,⟨cl.2,?_⟩,smooth,inj,c,hc,low⟩
  intro x v
  exact (mul_nonneg hc.le (metric_inner_self_nonneg k _ _)).trans (low x v)


end MMPCheck.Projective
end
