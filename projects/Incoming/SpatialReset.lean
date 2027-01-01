/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialStartInputs

/-! # Set the terminal value only at zero -/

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


omit [CompactSpace G] in
/-- The solution is defined by open-time conditions. The new scalar
agrees with the given scalar in a full neighborhood of every positive
clock, including for the derivative in the volume equation. -/
theorem spatial_reset (Ω : Op) [SigmaCompactSpace Ω] (A χ : Form E Ω 2) (μ : Measure Ω)
    (φ : ℝ → C^∞⟮I, Ω; ℝ⟯) (Q : ℝ → SmoothRiemannianMetric I Ω) (β : ℝ)
    (u : C^∞⟮I, Ω; ℝ⟯) (g : SmoothRiemannianMetric I Ω) :
    SpatialReset Ω A χ μ φ Q β u g := by
  rintro sol ⟨ε,lim,trace⟩
  let ψ := Function.update φ 0 u
  let r := Function.update Q 0 g
  have zero : ψ 0 = u := Function.update_self _ _ _
  have eq (t : ℝ) (ht : t ≠ 0) : ψ t = φ t ∧ r t = Q t :=
    ⟨Function.update_of_ne ht _ _,Function.update_of_ne ht _ _⟩
  refine ⟨ψ,r,zero,Function.update_self _ _ _,eq,⟨?_,?_,?_,?_⟩,?_⟩
  · apply sol.1.congr
    intro z hz
    exact congrArg (fun f : C^∞⟮I, Ω; ℝ⟯ => f z.2) (eq z.1 hz.1.1.ne').1
  · intro a c ha ac hc
    obtain ⟨M,hM⟩ := sol.2.1 a c ha ac hc
    refine ⟨M,fun t ht x => ?_⟩
    rw [(eq t (ha.trans_le ht.1).ne').1]
    exact hM t ht x
  · intro t ht
    change CanonicalKahler.Hermitian (r t) ∧ canonicalFundamentalForm (r t) =
      A + t • χ + manifoldDdc J _ (ψ t).contMDiff
    rw [(eq t ht.1.ne').1,(eq t ht.1.ne').2]
    exact sol.2.2.1 t ht
  · intro t ht
    rw [(eq t ht.1.ne').2,sol.2.2.2 t ht]
    congr 1
    funext x
    have same : (fun s => φ s x) =ᶠ[𝓝 t] (fun s => ψ s x) := by
      filter_upwards [lt_mem_nhds ht.1] with s hs
      rw [(eq s hs.ne').1]
    rw [same.deriv_eq]
  · rw [zero]
    apply Metric.tendstoUniformly_iff.mpr
    intro η hη
    filter_upwards [trace,lim.eventually (gt_mem_nhds hη),self_mem_nhdsWithin] with t ht hlt hp
    intro x
    rw [(eq t (show 0 < t from hp).ne').1,dist_comm,Real.dist_eq]
    exact (ht x).trans_lt hlt


end MMPCheck.Projective
end
