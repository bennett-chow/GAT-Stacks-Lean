/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialDistanceInputs
import HorizontalTensor
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # Control on the full regular locus before restricting distances -/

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

open DifferentialGeometry.Geometry.Riemannian
open scoped NNReal

variable {V : Type*} [TopologicalSpace V] [ChartedSpace E V]
  [IsManifold 𝓘(ℂ, E) ∞ V]

omit [T2Space G] [CompactSpace G] in
/-- Injectivity follows from the given metric identity. The two
tangent spaces have the same finite-dimensional real model. -/
theorem spatial_tangent_onto (j : G → V) (r : SmoothRiemannianMetric I G)
    (g : SmoothRiemannianMetric I V) : SpatialTangentOnto j r g := by
  intro iso x
  let A : E →L[ℝ] E := mfderiv I I j x
  have inj : Function.Injective (mfderiv I I j x) := by
    intro v w he
    by_contra hne
    have hp := r.pos x (v - w) (sub_ne_zero.mpr hne)
    rw [iso,map_sub,he,sub_self,_root_.map_zero] at hp
    exact lt_irrefl _ hp
  exact (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj

open private dense_pullback from HorizontalTensor

omit [CompactSpace G] [T2Space B] [FiniteDimensional ℂ F] in
/-- Transport the pointwise inequality through the actual mark.
Extend it on the tangent bundle by density, then compare distances
on the whole regular manifold. -/
theorem spatial_regular_distance [ConnectedSpace V] (j : G → V)
    (r : ℝ → SmoothRiemannianMetric I G) (g : ℝ → SmoothRiemannianMetric I V)
    (k : SmoothRiemannianMetric IF B) (l : G → B) (f : V → B) :
    SpatialRegularDistance j r g k l f := by
  rintro hj dense hf rfl inj iso ⟨δ,hδ,low⟩
  constructor
  · refine ⟨k.pullbackOfImmersion (f ∘ j) (hf.comp hj) inj,δ,hδ,?_,?_⟩
    · intro x v
      rw [SmoothRiemannianMetric.pullbackOfImmersion_inner]
      rfl
    filter_upwards [low] with t ht
    intro x v
    rw [SmoothRiemannianMetric.pullbackOfImmersion_inner]
    exact ht x v
  let L : ℝ≥0 := ⟨Real.sqrt δ⁻¹,Real.sqrt_nonneg _⟩
  have hL : 0 < L := NNReal.coe_pos.mp (Real.sqrt_pos.mpr (inv_pos.mpr hδ))
  have sq : (L : ℝ) ^ 2 = δ⁻¹ := Real.sq_sqrt (inv_pos.mpr hδ).le
  have hf₁ := hf.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  refine ⟨L,hL,?_⟩
  filter_upwards [low,iso] with t ht hi
  have quad : ∀ x v, SchwarzPotential.pullbackValue k f x v ≤ (L : ℝ) ^ 2 * (g t).inner x v v := by
    apply dense_pullback dense (g t) k f hf₁
    intro x v
    obtain ⟨w,rfl⟩ := spatial_tangent_onto j (r t) (g t) hi x v
    have h := ht x w
    unfold SchwarzPotential.pullbackValue at h
    rw [mfderiv_comp x (hf.mdifferentiable (by simp) _) (hj.mdifferentiable (by simp) x),
      ContinuousLinearMap.comp_apply,hi] at h
    rw [sq,le_inv_mul_iff₀ hδ]
    exact h
  have le := riemannianEDistOf_map_le_of_quad_bound (g t) k f L hL hf₁ quad
  refine ⟨quad,le,fun x y => ?_⟩
  have ne := ENNReal.mul_ne_top (a := (L : ENNReal)) ENNReal.coe_ne_top
    (riemannianEDistOf_ne_top (g t) x y)
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using ENNReal.toReal_mono ne (le x y)


end MMPCheck.Projective
end
