/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the central implicit grid comparison.
-/
import CentralConsistency

/-! # Compact-uniform convergence for the actual profile at parameter zero

Use the original implicit equations, the same end times and the same final
values as in fixed_grid_profiles. No solutions for the outer parameters
enter the comparison with the prescribed flow.
-/

open Filter Set MeasureTheory Real
open scoped Topology

namespace MMPCheck

/-- The central convergence required by averaged_of_mesh. Regularity
of the nodes is expressed by their local disk and determinant equations.
An affine lower mass bound suffices, with no upper comparison class. -/
theorem central_terminal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {n : ℕ} {t T b a B C M : ℝ} (ht : t ∈ Ioc 0 T) (hb : T < b) (ha : 0 < a)
    {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X}
    (fixed : ∀ r ∈ Ioc 0 T, IsLocalFixedMass (P r) (m r))
    {F v : ℝ → X → ℝ} {A ℓ : X → ℝ}
    (reg : Complex.HasRegularTimes b (Function.uncurry F) (Function.uncurry v))
    (bound : ∀ r ∈ Ico 0 b, ∀ x, |F r x| ≤ M)
    (trace : TendstoUniformly F (F 0) (𝓝[>] 0))
    (h₀ : Continuous (F 0)) (hA : Measurable A)
    (cost : ∀ x, -B ≤ A x ∧ A x ≤ C + 2 * log a)
    (low : ∀ r ∈ Ioc 0 T, (fun x => F 0 x + r * A x) ∈ P r ∧
      μ.withDensity (fun _ => ENNReal.ofReal (a * r ^ n)) ≤ m r (fun x => F 0 x + r * A x))
    (hc : ∀ᵐ x ∂μ, ConcaveOn ℝ (Ioo 0 b) (fun s => F s x - 2 * n * s * log s))
    (flow : ∀ r ∈ Ioc 0 T, F r ∈ P r ∧
      m r (F r) = μ.withDensity (fun x => ENNReal.ofReal (exp (v r x / 2))))
    (pole : Continuous ℓ) (neg : ∀ x, ℓ x ≤ 0) (compact : ∀ r, IsCompact {x | r ≤ ℓ x})
    {s : ℕ → ℕ → ℝ} {V : ℕ → ℕ → X → ℝ} {u : ℕ → X → ℝ → ℝ}
    (grid : ∀ i, IsImplicitGrid μ (F 0) T P m (i + 1) (s i) (V i))
    (mesh : ∀ h : ℝ, 0 < h → ∀ᶠ i in atTop, ∀ j < i + 1, s i (j + 1) - s i j < h)
    (last : ∀ i, s i (i + 1) = t) (same : ∀ i x, V i (i + 1) x = u i x 0)
    (steps : ∀ i, ∀ k ≤ i + 1, ∀ j ∈ Ico k (i + 1),
      Complex.HasRegularTimeStep n b (s i k) (s i j) (s i (j + 1))
        (Function.uncurry F) (Function.uncurry v) ℓ (V i j) (V i (j + 1))) :
    ∀ K, IsCompact K → TendstoUniformlyOn (fun i x => u i x 0) (F t) atTop K := by
  have hv (r : ℝ) (hr : r ∈ Ioc 0 T) :
      ∀ᵐ x ∂μ, HasDerivAt (fun y => F y x) (v r x) r :=
    Eventually.of_forall (reg.deriv _ ⟨hr.1, hr.2.trans_lt hb⟩)
  have htr : ∀ᵐ x ∂μ, Tendsto (fun r => F r x) (𝓝[>] 0) (𝓝 (F 0 x)) :=
    Eventually.of_forall fun x => trace.tendsto_at x
  intro K hk
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨δ, hd, cmp⟩ := central_grid_comparison n B C ht.1 (ht.2.trans_lt hb)
    reg bound trace pole neg compact hk (half_pos he)
  filter_upwards [mesh δ hd] with i fine
  have cont (j : ℕ) (hj : j ≤ i + 1) : Continuous (V i j) := by
    cases j with
    | zero => rwa [(grid i).init]
    | succ k =>
      have hki : k < i + 1 := hj
      exact (fixed _ ((grid i).time hki)).continuous _ ((grid i).solve _ hki).1
  have est := central_grid_bounds hb ha fixed h₀.measurable hA cost low hc htr hv flow (grid i)
  have h := cmp (grid i).start (last i) (fun j hj => ⟨(grid i).inc j hj, fine j hj⟩)
    cont est (steps i)
  intro x hx
  rw [Real.dist_eq, ← same]
  exact (abs_sub_comm _ _).le.trans_lt ((h x hx).trans_lt (half_lt_self he))

end MMPCheck
