/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import TraceContractions
import MetricTraceNode

/-! # The horizontal recurrence on the original metric grid -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
private theorem lower_contraction {X : Type*} [TopologicalSpace X] {C τ : ℝ}
    {S Z Y : X → ℝ} (ht : 0 < τ) (node : HorizontalNode C τ S Z)
    (hy : ∀ x, Y x ≤ Z x) : HorizontalNode C τ S Y := by
  obtain ⟨hs, pos, bd, ψ, Δ, K, cs, neg, pole, cost, diff, contact⟩ := node
  refine ⟨hs, pos, bd, ψ, Δ, K, cs, neg, pole, cost, ?_, contact⟩
  intro x
  refine le_trans ?_ (diff x)
  have hp := pos x
  gcongr
  exact hy x

/-- Use the real frame at each node. After the first step the scalar
witnesses use the common ratio of traces, justified by the old-metric
Cauchy inequality. They do not require an adapted choice of eigenframe. -/
theorem metric_trace_mesh [T2Space G] [SigmaCompactSpace G] [T2Space B]
    (g : ℕ → SmoothRiemannianMetric I G) (h : SmoothRiemannianMetric J B)
    (f : G → B) : MetricTraceMesh g h f := by
  intro kh hf κ hκ N τ a hN ht ha initial data S
  have node (k : ℕ) (hk : k < N) : HorizontalNode (2 * κ) τ (S (k+1))
      (previousTrace (g k) (g (k+1)) h f) := by
    obtain ⟨kg, pos, bd, step, ψ, K, cs, neg, pole, cost⟩ := data k hk
    exact metric_trace_node (g k) (g (k+1)) h f kg kh hf κ hκ pos bd τ ht step
      ψ cs neg pole K cost
  have pos (k : ℕ) (hk : 0 < k) (le : k ≤ N) (x : G) : 0 < S k x := by
    cases k with
    | zero => exact False.elim (lt_irrefl _ hk)
    | succ k => exact (node k le).2.1 x
  let Z := fun k x => if k = 1 then previousTrace (g 0) (g 1) h f x
    else S k x / S (k - 1) x * S k x
  refine ⟨Z, ⟨?_, ?_, ?_⟩, fun x v => SchwarzPotential.pullbackValue_le_energy (g N) h f x v⟩
  · intro k hk le
    cases k with
    | zero => exact False.elim (lt_irrefl _ hk)
    | succ k =>
      refine lower_contraction ht (node k le) ?_
      intro x
      by_cases hz : k = 0
      · subst k
        simp [Z]
      · have hp := pos k (Nat.pos_of_ne_zero hz) (by omega) x
        have cs : S (k+1) x ^ 2 ≤ previousTrace (g k) (g (k+1)) h f x * S k x :=
          (trace_contractions (g k) (g (k+1)) h f x).2.2
        simp only [Z, ite_eq_right (show k + 1 ≠ 1 by omega), Nat.add_sub_cancel,
          div_mul_eq_mul_div, ← pow_two]
        exact (div_le_iff₀ hp).mpr cs
  · intro x
    refine ⟨_, marked_diagonal (g 1) h f x, ?_⟩
    simpa only [Z, ite_true] using first_diagonal (g 0) (g 1) h f x a ha (initial x)
  · intro k hk le x
    have hp := pos k hk le.le x
    have hq := pos (k + 1) (by omega) le x
    refine ⟨fun _ => S (k+1) x / S k x, _, fun _ => div_pos hq hp, ?_,
      marked_diagonal (g (k+1)) h f x, ?_, ?_⟩
    · exact fun _ => metric_inner_self_nonneg h (f x) _
    · rw [← Finset.mul_sum, marked_diagonal]
      simp only [Z, ite_eq_right (show k + 1 ≠ 1 by omega), Nat.add_sub_cancel]
      rfl
    · rw [← Finset.sum_div, marked_diagonal]
      change S (k+1) x / (S (k+1) x / S k x) = S k x
      field_simp

end MMPCheck.Projective
end
