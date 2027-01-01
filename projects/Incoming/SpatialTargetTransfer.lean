/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialTargetChart

/-! # Transfer of chart bounds to the whole tangent bundle -/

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

omit [T2Space B] [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] in
private theorem pullback_germ (k : SmoothRiemannianMetric IF B) (g h : E → B) (x : E)
    (eq : g =ᶠ[𝓝 x] h) (v : E) :
    SchwarzPotential.pullbackValue k g x v = SchwarzPotential.pullbackValue k h x v := by
  unfold SchwarzPotential.pullbackValue
  rw [eq.mfderiv_eq («I» := I) (I' := IF)]
  let u : F := mfderiv I IF h x v
  exact congrArg (fun y => k.inner y u u) eq.self_of_nhds

omit [T2Space B] [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] [T2Space G] [CompactSpace G] in
private theorem chart_transfer (k : SmoothRiemannianMetric IF B) (f : G → B)
    (hf : ContMDiff I IF ∞ f) (R : Form E G 2) (y : G) (g : E → B)
    (H : E → ℝ) (d : ℝ) :
    let c := chartAt E y
    (f ∘ c.symm =ᶠ[𝓝 (c y)] g) →
    (∀ᶠ z in 𝓝 (c y), ∀ w,
      let u := mfderiv I I c.symm z w
      nativeDiscLevi H z w = R (c.symm z) ![u,J (c.symm z) u]) →
    (∀ᶠ z in 𝓝 (c y), ∀ w,
      d * SchwarzPotential.pullbackValue k g z w ≤ nativeDiscLevi H z w) →
    ∀ᶠ x in 𝓝 y, ∀ v, d * SchwarzPotential.pullbackValue k f x v ≤ R x ![v, J x v] := by
  intro c eq fromChart bound
  have hy : y ∈ c.source := mem_chart_source E y
  have hc : c.MDifferentiable I I := mdifferentiable_chart y
  have loc : ∀ᶠ z in 𝓝 (c y), ∀ v, d * SchwarzPotential.pullbackValue k f (c.symm z) v ≤
      R (c.symm z) ![v, J (c.symm z) v] := by
    filter_upwards [c.open_target.eventually_mem (c.map_source hy),eq.eventuallyEq_nhds,
      fromChart,bound] with z hz hz' hR hb
    intro v
    obtain ⟨w,rfl⟩ := hc.symm.mfderiv_surjective hz v
    have h := hb w
    rw [← pullback_germ k (f ∘ c.symm) g z hz' w,hR w] at h
    unfold SchwarzPotential.pullbackValue at h
    rw [mfderiv_comp z (hf.mdifferentiable (by simp) _) (hc.mdifferentiableAt_symm hz)] at h
    exact h
  filter_upwards [c.open_source.eventually_mem hy,(c.continuousAt hy).eventually loc] with x hx h
  rwa [c.left_inv hx] at h

omit [T2Space B] [FiniteDimensional ℂ F] [T2Space G] [FiniteDimensional ℂ E] in
private theorem common_margin (k : SmoothRiemannianMetric IF B) (f : G → B)
    (R : Form E G 2)
    (hloc : ∀ y, ∃ d : ℝ, 0 < d ∧ ∀ᶠ x in 𝓝 y, ∀ v,
      d * SchwarzPotential.pullbackValue k f x v ≤ R x ![v, J x v]) :
    ∃ d : ℝ, 0 < d ∧ ∀ x v, d * SchwarzPotential.pullbackValue k f x v ≤ R x ![v, J x v] := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ (univ : Set G), ∀ v,
      t * SchwarzPotential.pullbackValue k f x v ≤ R x ![v, J x v] := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    obtain ⟨d,hd,ok⟩ := hloc y
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hd),
      continuousAt_snd.eventually ok] with z hz h
    intro v
    exact (mul_le_mul_of_nonneg_right hz.le (metric_inner_self_nonneg k _ _)).trans (h v)
  obtain ⟨d,hd,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds near)).exists
  exact ⟨d,hd,fun x => h x (mem_univ _)⟩


end MMPCheck.Projective
end
