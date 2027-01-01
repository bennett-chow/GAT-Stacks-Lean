/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialChartStep
import SpatialShiftAtlas

/-! # Common positive steps from a priori control in one atlas -/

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

/-- The determinant floor, error constant and step threshold all
precede the clock, the potential and its linear correction. -/
theorem spatial_atlas_control [Nontrivial E] [T2Space G] {N : ℕ}
    (x : Fin N → G) (r : Fin N → ℝ) (b : Frame) (k : ℕ) (θ : Form₂) (l : ℝ) (z : Sc) :
    SpatialAtlasControl x r b k θ l z := by
  unfold SpatialAtlasControl
  intro c U p hr cover hl data
  obtain ⟨R,C,hR,hb,hC,src,all⟩ := data
  obtain ⟨L,_,bounds⟩ := spatial_shift_atlas b l R C k x r hr cover hl hR hb hC
  obtain ⟨B,δ,hB,hδ,step⟩ := spatial_chart_step (G := G) b (k + 3) L
    (Real.exp (2 * (-(C + ‖l‖ * C)))) (Real.exp_pos _)
  have sub (i) : U i ⊆ (c i).target := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith [(hr i).1] : r i ≤ 3 * r i)).trans (hr i).2)
  refine ⟨1,B,δ,one_pos,hB,hδ,?_⟩
  intro t ht u Ω ho po q e he err w eq V
  obtain ⟨jets,cap⟩ := all t ht u ho po e he err
  have h := bounds θ θ Ω u (spatialLogMap θ l u) jets ho po w z eq (cap w eq) src
  have chart (i) := step (x i) (U i) isOpen_ball (sub i) Ω V ho po
    (isReal11_manifoldDdc w.contMDiff) (h i).1 (h i).2.1 (h i).2.2.2
  constructor
  · intro y
    obtain ⟨i,v,hv,rfl⟩ := cover y
    exact (chart i).1 v hv
  · exact fun s hs hp i => (chart i).2 s hs hp


end MMPCheck.Projective
end
