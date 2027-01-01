/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialProjectiveInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLeviMargin

/-! # The normalized Fubini–Study logarithm near an immersion -/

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

open DifferentialGeometry.DifferentialForm (pullback)
local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G

open private log_strict from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscReverseMargin
open private disc_local_margin from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLeviMargin

/-- The normalized coordinate is constant on an open neighborhood.
The remaining derivative is nonzero in each nonzero direction.
Pass to a common neighborhood before choosing the finite atlas. -/
theorem spatial_log_neighborhood {β : Type*} [Fintype β] (W : E → β → ℂ) (k : β) (x : E)
    (h : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : SpatialLogNeighborhood W k x h U := by
  intro ho hx hh hp hc hi
  let Q := fun y : β → ℂ => Real.log (∑ i, ‖y i‖ ^ 2)
  have hq (z) (hz : z ∈ U) : ContDiffAt ℝ 2 Q (W z) :=
    (native_disc_log_sum (fun i (y : β → ℂ) => y i) (W z)
      (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) i).contDiff.contDiffAt)
      ⟨k, fun ht => one_ne_zero ((hc z hz).2.symm.trans ht)⟩).1
  have hs : ContDiffOn ℝ 2 (Q ∘ W) U :=
    fun z hz => (native_disc_pullback W Q z (hc z hz).1 (hq z hz)).1.contDiffWithinAt
  have ht (u : E) (hu : u ≠ 0) : 0 < nativeDiscLevi (Q ∘ W) x u := by
    let L : (β → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj k
    have hL := L.hasFDerivAt.comp x ((hc x hx).1.differentiableAt (by decide)).hasFDerivAt
    have h' : HasFDerivAt (L ∘ W) (0 : E →L[ℂ] ℂ) x := by
      apply (hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) x).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hx] with z hz
      exact (hc z hz).2
    have hzero : fderiv ℂ W x u k = 0 := DFunLike.congr_fun (hL.unique h') u
    rw [(native_disc_pullback W Q x (hc x hx).1 (hq x hx)).2]
    exact log_strict _ _ k (hc x hx).2 hzero fun e => hu (hi (e.trans (map_zero _).symm))
  obtain ⟨V,r,o,a,b,hr,hv⟩ := disc_local_margin U x (Q ∘ W) h ho hx hh hs ht
  exact ⟨V,o,b,a,fun z hz u hu =>
    (mul_pos hr (hp z (b hz) u hu)).trans_le (hv r ⟨hr,le_rfl⟩ z hz u)⟩


end MMPCheck.Projective
end
