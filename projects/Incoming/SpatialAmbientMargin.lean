/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialTargetInputs
import HorizontalTensor

/-! # A positive margin in the ambient coordinates -/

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

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
local notation "IU" => 𝓘(ℝ, U)

open Metric
open private continuous_length from HorizontalTensor

omit [T2Space B] [FiniteDimensional ℂ F] [FiniteDimensional ℂ U] in
private theorem affine_continuous (k : SmoothRiemannianMetric IF B) (b : U → B)
    (hb : ContMDiff IU IF ∞ b) :
    Continuous (fun z : U × U => SchwarzPotential.pullbackValue k b z.1 z.2) := by
  have tc := (continuous_length k).comp (hb.continuous_tangentMap (by simp))
  exact tc.comp (tangentBundleModelSpaceHomeomorph IU).symm.continuous

omit [T2Space B] [FiniteDimensional ℂ F] [FiniteDimensional ℂ U] in
private theorem rescale_value (k : SmoothRiemannianMetric IF B) (b : U → B)
    (x : U) (v : TangentSpace IU x) (r : ℝ) :
    SchwarzPotential.pullbackValue k b x (r • v) =
      r ^ 2 * SchwarzPotential.pullbackValue k b x v := by
  unfold SchwarzPotential.pullbackValue
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  ring

omit [T2Space B] [FiniteDimensional ℂ F] in
/-- Work on the compact sphere of the ambient coordinate space.
A vanishing derivative after composition is allowed. -/
theorem spatial_ambient_margin (k : SmoothRiemannianMetric IF B) (b : U → B) (P : U → ℝ)
    (x : U) : SpatialAmbientMargin k b P x := by
  intro hb hp pos
  have : ProperSpace U := FiniteDimensional.proper ℂ U
  let R := fun (z : ℝ × U) (v : U) =>
    z.1 * SchwarzPotential.pullbackValue k b z.2 v < nativeDiscLevi P z.2 v
  have near : ∀ᶠ z in 𝓝 ((0 : ℝ),x), ∀ v ∈ sphere (0 : U) 1, R z v := by
    apply (isCompact_sphere (0 : U) 1).eventually_forall_of_forall_eventually
    intro v hv
    let y := (((0 : ℝ),x),v)
    have hc := ((hp.fderiv_right (m := 1) (by decide)).fderiv_right
      (m := 0) (by decide)).continuousAt
    have hz : ContinuousAt (fun p : (ℝ × U) × U => p.1.2) y :=
      (continuous_snd.comp continuous_fst).continuousAt
    have hw : ContinuousAt (fun p : (ℝ × U) × U => p.2) y := continuous_snd.continuousAt
    have hi := hw.const_smul Complex.I
    have hk := hc.comp_of_eq hz rfl
    have upper := (((hk.clm_apply hw).clm_apply hw).add
      ((hk.clm_apply hi).clm_apply hi)).div_const 2
    have lower := ((continuous_fst.comp continuous_fst).continuousAt (x := y)).mul
      ((affine_continuous k b hb).continuousAt.comp (hz.prodMk_nhds hw))
    apply lower.eventually_lt upper
    change 0 * _ < nativeDiscLevi P x v
    rw [zero_mul]
    exact pos v (Metric.ne_of_mem_sphere hv one_ne_zero)
  rw [nhds_prod_eq] at near
  obtain ⟨c,hc,ok⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds near.curry)).exists
  refine ⟨c,hc,?_⟩
  filter_upwards [ok] with z hz
  change ∀ v : U, c * SchwarzPotential.pullbackValue k b z v ≤ nativeDiscLevi P z v
  intro v
  by_cases hv : v = 0
  · subst v
    have zero : SchwarzPotential.pullbackValue (E := U) k b z 0 = 0 := by
      simp [SchwarzPotential.pullbackValue]
    erw [zero]
    simp [nativeDiscLevi]
  let r : ℝ := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have unit : (r : ℂ) • v ∈ sphere (0 : U) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have le := (hz _ unit).le
  change c * SchwarzPotential.pullbackValue k b z ((r : ℂ) • v) ≤
    nativeDiscLevi P z ((r : ℂ) • v) at le
  erw [native_disc_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    Complex.coe_smul,rescale_value,mul_left_comm] at le
  exact le_of_mul_le_mul_left le (sq_pos_of_pos hr)


end MMPCheck.Projective
end
