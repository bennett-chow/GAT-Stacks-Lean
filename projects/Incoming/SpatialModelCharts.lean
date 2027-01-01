/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLogNeighborhood
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgrading

/-! # Positive model patches for the actual projective immersion -/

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

omit [T2Space G] in
/-- Choose the projective model coordinates in the given atlas.
Injectivity at the center is supplied by the stalk parameters. -/
theorem spatial_model_charts [IsIntegral M] (b₀ : ℕ) (j : M ⟶ Proj (gradeℂ b₀))
    [IsClosedImmersion j] (m : G → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    [∀ y, IsLocalHom (ε y)] (h : Met) : SpatialModelCharts (E := E) b₀ j m ε := by
  unfold SpatialModelCharts
  intro c w hw hs hp
  have ha := (native_disc_marking_pointgrading b₀).2.1
  have cover := native_disc_proj_cover (gradeℂ b₀) w hw ha
  choose k hk using fun y => cover.1 (j (m y))
  have hc (y : G) : c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G ∧ y ∈ (c y).source :=
    ⟨IsManifold.chart_mem_maximalAtlas y, mem_chart_source E y⟩
  have hreg (y : G) : nativeDiscRegularPatch (gradeℂ b₀) j w hw (m ∘ (c y).symm)
      (fun t => ε ((c y).symm t)) (c y y) (k y) := by
    apply (native_disc_marking_pointpatch (gradeℂ b₀) j w hw E m ε hs (c y) (hc y).1
      (c y y) ((c y).map_source (hc y).2) (k y) _).1
    rw [(c y).left_inv (hc y).2]
    exact hk y
  let W := fun y z l => nativeDiscPatchEval (gradeℂ b₀) j (m ∘ (c y).symm)
    (fun t => ε ((c y).symm t)) (w (k y)) (Away.isLocalizationElem (hw (k y)) (hw l)) z
  have hi := (native_disc_marking_pointrank (gradeℂ b₀) j w hw ha E m ε c k hc hreg).1.mpr hp
  choose U sub op hu using fun y => mem_nhds_iff.mp
    (inter_mem ((c y).open_target.mem_nhds ((c y).map_source (hc y).2)) (hreg y).1)
  have reg (y : G) (z : E) (hz : z ∈ U y) : nativeDiscRegularPatch (gradeℂ b₀) j w hw
      (m ∘ (c y).symm) (fun t => ε ((c y).symm t)) z (k y) :=
    (native_disc_marking_pointpatch (gradeℂ b₀) j w hw E m ε hs (c y) (hc y).1
      z (sub y hz).1 (k y) (sub y hz).2).1
  have norm (y : G) (z : E) (hz : z ∈ U y) :
      ContDiffAt ℂ 2 (W y) z ∧ W y z (k y) = 1 := by
    refine ⟨contDiffAt_pi.mpr fun l => ((reg y z hz).2.2 l).of_le (by simp), ?_⟩
    unfold W nativeDiscPatchEval
    have hone : Proj.awayToSection (gradeℂ b₀) (w (k y))
        (Away.isLocalizationElem (hw (k y)) (hw (k y))) = 1 := cover.2.1 (k y)
    rw [dite_eq_left (reg y z hz).1.self_of_nhds, hone, map_one, map_one, map_one]
  have hm (y : G) := native_disc_pullback_metric h (c y) (hc y).1
  choose V ho hv hy hv' using fun y =>
    spatial_log_neighborhood (W y) (k y) (c y y) (pullbackMetricCoefficients h (c y).symm)
      (U y) (op y) (hu y) ((hm y).2.1.continuousOn.mono fun _ hz => (sub y hz).1)
      (fun z hz => ((hm y).2.2.1 z (sub y hz).1).2) (norm y) (hi y)
  exact ⟨V, k, fun y => ⟨ho y, fun _ hz => (sub y (hv y hz)).1, hy y⟩,
    fun y z hz => reg y z (hv y hz), hv'⟩


end MMPCheck.Projective
end
