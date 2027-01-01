/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialAtlasControl
import SpatialLogTracking
import SpatialCoverEnlarge

/-! # Finite positive approximation with uniform potential bounds -/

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

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Set the tolerance at most one before using the final
estimate. The last clock is covered by exactly the same data. -/
theorem spatial_atlas_approximation [Nontrivial E] [T2Space G] [CompactSpace G]
    {N : ℕ} (x : Fin N → G) (r : Fin N → ℝ) (b : Frame) (k : ℕ)
    (θ : Form₂) (l : ℝ) (z : Sc) : SpatialAtlasApproximation x r b k θ l z := by
  unfold SpatialAtlasApproximation
  intro c U p hr cover ht pt cl hl data
  obtain ⟨hz,add,point⟩ := spatial_cover_errors U p (k + 3) (fun _ => isOpen_ball) cover
  have control := spatial_atlas_control x r b k θ l z hr cover hl.le data
  obtain ⟨R,C,hR,hb,hC,_,all⟩ := data
  choose D _hD bound using fun i => spatial_no_loss (x i) b (r i) l R C k (hr i).1
    (ball_subset_closedBall.trans (hr i).2) hl.le hR hb hC (r i) (by linarith [(hr i).1])
  obtain ⟨L,hL,le⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (D i))).exists
  refine ⟨L,hL,?_⟩
  intro τ hτ
  obtain ⟨u,e,po,he,err⟩ := spatial_log_tracking θ l z _ ht pt cl hl hz add control
    (min 1 τ) (lt_min one_pos hτ)
  have ho : IsReal11 (spatialMAForm θ u) := isReal11_add ht (isReal11_manifoldDdc u.contMDiff)
  have small := he.2.trans (min_le_right _ _)
  have last := all 1 ⟨zero_le_one,le_rfl⟩ u ho po e
    ⟨he.1,he.2.trans (min_le_left _ _)⟩ (by simpa only [one_mul] using err)
  refine ⟨u,e,po,⟨he.1,small⟩,err,?_,fun y => (point _ _ err y).trans small⟩
  exact fun i => jet_mono (bound i θ θ _ u _ (last.1 i)) (le i)


end MMPCheck.Projective
end
