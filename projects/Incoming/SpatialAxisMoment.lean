/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialMomentInputs

/-! # Discrepancy moment on the given regular open -/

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


open FCapacityDistinctPrimeDensity FCapacityDistinctPrimeDensity.Proof

/-- Straighten all incident axes simultaneously, then restrict the
integrable power. No branch is assigned to an extra deleted point. -/
theorem spatial_axis_moment {ι : Type*} [Fintype ι] (Ω : Op) [SigmaCompactSpace Ω]
    (h : Met) (D : ι → Sc) (a : ι → ℝ) (q : Sc) (W : Ω → ℝ) (d : ℕ) :
    SpatialAxisMoment Ω h D a q W d := by
  intro hd axes ha pos eq
  have : Nontrivial E := (Module.finrank_pos_iff_of_free ℂ E).mp (by omega)
  let t := fun y i => D i y
  let b := fun y => Real.exp (q y)
  have cb : Continuous b := q.contMDiff.continuous.rexp
  obtain ⟨sm,charts⟩ := native_disc_marking_pointaxes t d hd axes
  have ct := fun i => (sm i).continuous
  obtain ⟨p,hp,all⟩ := native_disc_adapted_lp h isCompact_univ a ha
  obtain ⟨_,lp⟩ := all t b ct cb (fun _ => Real.exp_pos _) d hd charts
  let Z := FCapacityDistinctPrimeDensity.density (fun i y => t y i) a b
  have he (x : Ω) : Z x.val = W x :=
    (density_eq_product_of_pos (fun i y => t y i) a b x.val (pos x)).trans (eq x).symm
  have hz : Measurable Z := measurable_density (fun i y => t y i) a b ct cb
  have pw (x) : 0 < W x := by
    rw [eq]
    exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (pos x i) _)
  refine ⟨?_,pw,p,hp.1,?_⟩
  · rw [show W = Z ∘ (Subtype.val : Ω → G) from funext fun x => (he x).symm]
    exact hz.comp continuous_subtype_val.measurable
  have pp : 0 < p := zero_lt_one.trans hp.1
  have hi := lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr pp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal pp.le] at hi
  refine (integrable_on_open_metric Ω h hi).congr (ae_of_all _ fun x => ?_)
  change ‖Z x.val‖ ^ p = W x ^ p
  rw [he, Real.norm_of_nonneg (pw x).le]


end MMPCheck.Projective
end
