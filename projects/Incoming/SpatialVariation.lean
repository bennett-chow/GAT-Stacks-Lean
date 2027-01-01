/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialVelocityInputs

/-! # Variation of the real chart matrix at arbitrary order -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

local notation "d" => Module.finrank ℝ E
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

open IsManifold Manifold ContinuousLinearMap
open private constant_jets from RicciFlow.Geometry.Flow.RicciFlow.NativeTraceJets

/-- Apply the metric derivative estimate with zero background.
The symmetry used for polarization follows from the closed real
(1,1)-form of w. No positivity is required for this variation. -/
theorem spatial_variation (x : G) (V : Set E) (k : ℕ) :
    SpatialVariation x V k := by
  unfold SpatialVariation
  intro c op sub C hc w hw
  let η := manifoldDdc J w w.contMDiff
  let α := DifferentialForm.chartPullback c η
  have cl : DifferentialForm.exteriorDerivative η = 0 := DifferentialForm.exteriorDerivative_sq _
  have sym := (native_chart_swap η (isReal11_manifoldDdc w.contMDiff) cl x).1.2.2.1
  have hr : c ∈ maximalAtlas I ∞ G := chart_mem_maximalAtlas x
  have hd (z) (hz : z ∈ V) : ContDiffAt ℝ ∞ α z :=
    (DifferentialForm.contDiffOn_chartPullback c
      (contMDiffOn_symm_of_mem_maximalAtlas hr) η).contDiffAt (c.open_target.mem_nhds (sub hz))
  have hz := constant_jets op le_rfl k (0 : Bilin) (norm_zero).le
  have h := native_metric_jet_lift E V (spatialTensor x η) (fun _ => 0) (w ∘ c.symm) op
    (fun z h => (chart_twist (E := E)).contDiff.contDiffAt.comp z (hd z h))
    (fun z h => sym z (sub h)) (fun _ _ _ _ => rfl)
    (fun z h v => by
      rw [zero_apply, zero_apply, zero_add]
      exact (native_chart_ddc x w z (sub h)).2 v)
    k C 0 hc le_rfl hw hz
  rwa [zero_add] at h


end MMPCheck.Projective
end
