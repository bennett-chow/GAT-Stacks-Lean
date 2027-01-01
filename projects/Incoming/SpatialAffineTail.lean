/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialUniformInputs

/-! # The affine tail from two old approximants -/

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

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ G] in
/-- Use the exact post-threshold formula twice on the same set.
Only the resulting smooth functions are used off that set. -/
theorem spatial_affine_tail {X : Type*} (y : X → G) (U : Set X) (δ : ℕ → ℝ)
    (r : ℕ → Sc) : SpatialAffineTail y U δ r := by
  rintro pos lim ⟨f, g, tail⟩
  obtain ⟨i, hi⟩ := tail.exists
  obtain ⟨m, hm, lt⟩ := (tail.and (lim.eventually (gt_mem_nhds (pos i)))).exists
  have ne := sub_ne_zero.mpr (show δ i ≠ δ m from (show δ m < δ i from lt).ne')
  let v : Sc := (δ i - δ m)⁻¹ • (r i - r m)
  let w : Sc := r i - δ i • v
  refine ⟨w, v, ?_⟩
  filter_upwards [tail] with j hj
  intro z hz
  have eq : v (y z) = g z := by
    change (δ i - δ m)⁻¹ * (r i (y z) - r m (y z)) = _
    rw [hi z hz, hm z hz]
    field_simp
    ring
  change r j (y z) = r i (y z) - δ i * v (y z) + δ j * v (y z)
  rw [eq, hj z hz, hi z hz]
  ring


end MMPCheck.Projective
end
