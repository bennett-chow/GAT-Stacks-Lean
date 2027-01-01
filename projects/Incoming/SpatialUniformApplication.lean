/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialAtlasOrder
import SpatialFixedAtlas
import SpatialVelocityCap

/-! # Uniform correction data at each fixed order -/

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

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open private jet_lower from OriginalPotentialJetSourceSources
open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- The atlas, class, order and right side are fixed before any
tolerance, subdivision, intermediate potential or velocity. -/
theorem spatial_uniform_application [Nontrivial E] [T2Space G] [CompactSpace G]
    [ConnectedSpace G] {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ)
    (b : Frame) (k : ℕ) (θ : Form₂) (l : ℝ) (z : Sc) :
    SpatialUniformApplication x r b k θ l z := by
  unfold SpatialUniformApplication
  intro c U p hr cov ht pt cl hl
  obtain ⟨B,hB,hz,source,bg,ctrl⟩ := spatial_fixed_atlas x r b (k + 3) θ z hr cov ht pt
  obtain ⟨R,hR,hb,orders⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_all.mpr fun i => eventually_ge_atTop ‖b i‖).and
      (spatial_atlas_order x r θ l B hr cov ht pt cl hl (zero_le_one.trans hB)))).exists
  let C := max B (B / l)
  have bc : B ≤ C := le_max_left _ _
  have dc : B / l ≤ C := le_max_right _ _
  refine ⟨R,C,hR,hb,hB.trans bc,?_,?_⟩
  · intro i
    exact jet_mono (native_jet_restrict
      (ball_subset_ball (by linarith [(hr i).1] : 2 * r i ≤ 3 * r i)) (source i)) bc
  intro t htime u Ω ho po g e he err
  obtain ⟨jet,cap,density⟩ := ctrl t htime _ e he.2 err
  have order := orders u po (fun i => jet_lower (by omega) (jet i))
  have hu := spatial_potential_cap θ l u B ht pt hl po cap
  refine ⟨?_,fun w eq y => (spatial_velocity_cap g l w z B hl hz eq y).trans dc⟩
  intro i
  refine ⟨ht,pt,ht,cl,ho,po,rfl,?_,jet_mono (density i) bc,jet_mono (bg i) bc,
    order i,fun y _ => (hu (p i y)).1.trans dc⟩
  intro y _
  change volumeRatio Ω θ (p i y) = Real.exp (spatialLogMap θ l u (p i y) + l * u (p i y))
  rw [spatialLogMap,sub_add_cancel,Real.exp_log (volumeRatio_pos ho (po _) ht (pt _))]


end MMPCheck.Projective
end
