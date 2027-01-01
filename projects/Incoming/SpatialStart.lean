/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialStartInputs

/-! # One incoming comparison for all outgoing nodes -/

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

local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G


omit [CompactSpace G] [T2Space B] [FiniteDimensional ℂ F] in
/-- Match the actual incoming terminal form and its comparison
with the marked map after restriction to the common open. -/
theorem spatial_start (Ω : Op) [SigmaCompactSpace Ω] (A τ : Form E Ω 2)
    (H g : SmoothRiemannianMetric I Ω) (m U : Ω → ℝ) (r c C : ℝ)
    (P : Form E G 2) (k : SmoothRiemannianMetric IF B) (f : G → B) (a : ℝ) :
    SpatialStart Ω A τ H g m U r c C P k f a := by
  unfold SpatialStart
  rintro f₀ ⟨_,hc,_,_,kg,_,_,_,_,_,hu,_,form,_,_,low,_⟩ hf agree init
  refine ⟨hc,kg.1,⟨⟨U,hu⟩,rfl,form⟩,?_⟩
  intro x v
  have h := low x v
  erw [form_sub_apply,form_smul_apply,canonicalFundamentalForm_apply _ kg.1,kg.1] at h
  have d := (SchwarzPotential.contMDiff_real_of_complex hf).mdifferentiable (by simp)
  have hi : ContMDiff I I ∞ (Subtype.val : Ω → G) := contMDiff_subtype_val
  have same : SchwarzPotential.pullbackValue k f₀ x v =
      SchwarzPotential.pullbackValue k f x.val v := by
    unfold SchwarzPotential.pullbackValue f₀
    rw [mfderiv_comp x (d _) (hi.mdifferentiable (by simp) x),
      ContinuousLinearMap.comp_apply,mfderiv_subtype_val_apply]
    rfl
  rw [same,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (init x.val v) hc.le).trans ?_
  erw [agree x v]
  exact sub_nonneg.mp h

omit [CompactSpace G] [T2Space G] [T2Space B] [FiniteDimensional ℂ F]
  [FiniteDimensional ℂ E] in
/-- Interpolate with a later proper class. The coefficient
depends on the node, which is allowed for preliminary bounds. -/
theorem spatial_target_floor (P Y : Form E G 2) (k : SmoothRiemannianMetric IF B)
    (f : G → B) (a b : ℝ) : SpatialTargetFloor P Y k f a b := by
  intro ha init semi t ht
  let s := (t + b) / 2
  have hs : t < s := by unfold s; linarith [ht.2]
  have hp := ht.1.trans hs
  have hsb : s < b := by unfold s; linarith [ht.2]
  have div := div_pos ht.1 hp
  have lt : t / s < 1 := (div_lt_one hp).mpr hs
  refine ⟨(1 - t / s) * a,mul_pos (sub_pos.mpr lt) ha,fun x v => ?_⟩
  have h := (semi s ⟨hp,hsb⟩).2 x v
  erw [form_add_apply,form_smul_apply] at h
  have low := mul_le_mul_of_nonneg_left (init x v) (sub_nonneg.mpr lt.le)
  rw [mul_assoc]
  refine low.trans ?_
  erw [form_add_apply,form_smul_apply]
  have plus := mul_nonneg div.le h
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at plus
  linarith


end MMPCheck.Projective
end
