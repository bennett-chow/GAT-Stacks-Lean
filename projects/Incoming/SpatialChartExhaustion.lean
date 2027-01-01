/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialClockInputs
import SpatialEquation

/-! # Chart inequalities at the initial and proper clocks -/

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

open private smooth_chart from CompactJet

omit [FiniteDimensional ℂ E] in
private theorem semipos_frame (e : Module.Basis κ ℂ E) (H : Matrix κ κ ℂ)
    (hh : H.IsHermitian) (pair : ∀ v, 0 ≤ H.chartValue (star (e.equivFun v))) :
    H.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, ?_⟩
  intro w
  have pos := pair (e.equivFun.symm (star w))
  rw [e.equivFun.apply_symm_apply, star_star, Matrix.chartValue] at pos
  exact Complex.le_def.mpr ⟨by simpa only [Complex.zero_re] using pos,
    (hh.im_star_dotProduct_mulVec_self w).symm⟩

omit [FiniteDimensional ℂ E] [T2Space G] [CompactSpace G]
  [T2Space S] [CompactSpace S] [BorelSpace S]
  [TopologicalSpace S] [MeasurableSpace S] in
/-- Transfer semipositivity at the actual chart center. -/
theorem spatial_chart_nonneg (Ω : TopologicalSpace.Opens G) (C : RegularMassChart Ω S n)
    (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E) : SpatialChartNonneg Ω C A e := by
  intro chart symm sem x
  refine semipos_frame (e x) _ (symm x) ?_
  intro v
  have hv := sem x v
  rw [(chart x).2 v] at hv
  exact nonneg_of_mul_nonneg_right hv two_pos

omit [T2Space G] [CompactSpace G] [T2Space S] [CompactSpace S] [BorelSpace S]
  [TopologicalSpace S] [MeasurableSpace S] in
/-- A strict pole on the resolution supplies the initial chart pole
without a bound uniform over times approaching the origin. -/
theorem spatial_chart_exhaustion (Ω : TopologicalSpace.Opens G)
    (C : RegularMassChart Ω S n) (A : Form E Ω 2) (e : Ω → Module.Basis κ ℂ E)
    (h : SmoothRiemannianMetric I G) (P : Form E G 2) :
    SpatialChartExhaustion Ω C A e h P := by
  rintro chart symm agree ⟨ℓ,c,hc,neg,comp,lower⟩
  have smooth (x : Ω) : ContDiffAt ℝ ∞ (ℓ ∘ C.chart x) 0 := by
    rw [show C.chart x = _ from funext (chart x).1]
    exact smooth_chart x (e x) ℓ ℓ.contMDiff
  obtain ⟨_,eq⟩ := centered_levi C A e chart ℓ smooth
  refine ⟨ℓ,ℓ.contMDiff.continuous,neg,comp,smooth,fun x =>
    semipos_frame (e x) _ ((symm x).add (Real.chartLevi_isHermitian _ _ _)) ?_⟩
  intro v
  have lo := (mul_nonneg hc.le (metric_inner_self_nonneg h x.val v)).trans (lower x v)
  rw [agree x v] at lo
  have step := eq x v
  erw [form_add_apply, manifoldDdc_eq_localDdc] at step
  exact nonneg_of_mul_nonneg_right (lo.trans step.le) two_pos


end MMPCheck.Projective
end
