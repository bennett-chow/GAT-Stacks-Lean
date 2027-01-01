/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialSliceInputs
import SpatialDiskPatches

/-! # A local strict margin for the fixed disk scale -/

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

/-- The trace of the inclusion into the compact reference metric
controls that metric on a neighborhood of the given point. -/
theorem spatial_point_margin (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (g : SmoothRiemannianMetric I Ω) (R : Form E G 2) : SpatialPointMargin Ω h g R := by
  intro kh cl x
  obtain ⟨b,hb,up⟩ := (native_disc_class_bounds h isCompact_univ kh).2.2.2 R R cl cl
  have major : ∀ y, SemiposAt (b • canonicalFundamentalForm h - R) y := by
    simpa using (up 1 one_pos 0 (by simp)).1 0 (by simp) |>.1
  let i := (Subtype.val : Ω → G)
  let B := 2 * energy g h i x + 1
  have he := CurvedMapEnergy.energy_nonneg g h i x
  have hp : 0 < B := by unfold B; positivity
  have cont : Continuous (fun y => 2 * energy g h i y) :=
    continuous_const.mul (energy_contMDiff g h i contMDiff_subtype_val).continuous
  refine ⟨1 / (b * B),by positivity,?_⟩
  filter_upwards [cont.continuousAt.eventually
    (gt_mem_nhds (show 2 * energy g h i x < B by unfold B; linarith))] with y hy
  intro v
  have hv := SchwarzPotential.pullbackValue_le_energy g h i y v
  unfold SchwarzPotential.pullbackValue i at hv
  erw [mfderiv_subtype_val_apply Ω y v] at hv
  have cap : h.inner y.val v v ≤ B * g.inner y v v :=
    hv.trans (mul_le_mul_of_nonneg_right (le_of_lt hy) (metric_inner_self_nonneg g y v))
  have top := major y.val v
  erw [form_sub_apply,form_smul_apply,canonicalFundamentalForm_apply _ kh.1,kh.1] at top
  rw [one_div,inv_mul_le_iff₀ (mul_pos hb hp),mul_assoc]
  exact (sub_nonneg.mp top).trans (mul_le_mul_of_nonneg_left cap hb.le)


end MMPCheck.Projective
end
