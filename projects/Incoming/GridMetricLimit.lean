/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ContactLimit
import MetricTraceMesh
import HorizontalRecurrence

/-! # A horizontal lower bound for the prescribed smooth limit -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
open FCapacityCanonicalApproximation
local notation "JJ" => canonicalRealTangentJ (E := E) (M := G)

open private continuous_diagonal from ContactLimit
local notation "n" => Module.finrank ℝ E

/-- Pass directly from the scalar recurrence to a bound on every tangent
vector. The compact sets used for contact are chosen at fixed final time. -/
theorem grid_metric_limit [T2Space G] [SigmaCompactSpace G] [T2Space B]
    (q : SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B) (f : G → B) :
    GridMetricLimit q h f := by
  intro herm kh hf a κ t hn ha hκ ht short A p hp eq u conv chains
  let c := a / n - 2 * κ * t
  let R := SchwarzPotential.pullbackForm h f hf
  let L := fun v : TangentBundle I G =>
    c * R v.1 ![v.2, JJ v.1 v.2] - A v.1 ![v.2, JJ v.1 v.2]
  have hc : Continuous L := ((continuous_diagonal R).const_mul c).sub (continuous_diagonal A)
  have identify (x : G) (v : TangentSpace I x) (k : SmoothRiemannianMetric I G)
      (hk : CanonicalKahler.Hermitian k) (b : G → ℝ) (hb : ContMDiff I 𝓘(ℝ) ∞ b)
      (same : canonicalFundamentalForm k = A + manifoldDdc JJ b hb) :
      L ⟨x, v⟩ ≤ manifoldDdc JJ b hb x ![v, JJ x v] ↔
        c * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ k.inner x v v := by
    change c * SchwarzPotential.pullbackForm h f hf x ![v, JJ x v] - A x ![v, JJ x v] ≤ _ ↔ _
    rw [SchwarzPotential.pullbackForm_twisted h f hf kh, sub_le_iff_le_add, add_comm,
      ← form_add_apply, ← same, canonicalFundamentalForm_apply k hk, hk]
    rfl
  intro x v
  refine (identify x v q herm p hp eq).mp (contact_limit (G := G) (E := E) L hc u p hp conv ?_ x v)
  filter_upwards [chains, eventually_gt_atTop (0 : ℕ)] with N chain hN
  obtain ⟨g, hu, ⟨initial, nodes⟩, final⟩ := chain
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hstep := div_pos ht hNr
  have last : CanonicalKahler.Hermitian (g N) := by
    have hk := (nodes (N - 1) (by omega)).1.1
    rwa [Nat.sub_add_cancel hN] at hk
  obtain ⟨Z, tests, tangent⟩ :=
    metric_trace_mesh g h f kh hf κ hκ N _ a hN hstep ha initial nodes
  have time : (N : ℝ) * (t / N) = t := mul_div_cancel₀ _ hNr.ne'
  have length := (horizontal_recurrence G n N a (2 * κ) (t / N) _ Z hn hN ha
    (mul_nonneg (by norm_num) hκ.1) hstep (by rwa [time]) tests).2
  rw [time] at length
  refine ⟨hu, fun y w => (identify y w (g N) last (u N) hu final).mpr ?_⟩
  exact length y _ _ (metric_inner_self_nonneg (g N) y w) (tangent y w)

end MMPCheck.Projective
end
