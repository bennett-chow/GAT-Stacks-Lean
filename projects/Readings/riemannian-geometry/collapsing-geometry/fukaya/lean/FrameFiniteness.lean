/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite families of targets for frame manifolds

Compactness and local fibrations, the metric comparison and the topological inputs
to the dimension count are supplied by the written proof.
-/

namespace RicciFlow.FrameFiniteness

/-- A compact set of targets and a local conclusion for actual sources suffice. -/
theorem finite_targets {X : Type*} [TopologicalSpace X] (K S : Set X) (R : X → X → Prop)
    (hc : IsCompact K) (hs : S ⊆ K) (U : X → Set X)
    (ho : ∀ y ∈ K, IsOpen (U y)) (hy : ∀ y ∈ K, y ∈ U y)
    (hl : ∀ y ∈ K, ∀ x ∈ S, x ∈ U y → R x y) :
    ∃ F ⊆ K, Set.Finite F ∧ ∀ x ∈ S, ∃ y ∈ F, R x y := by
  have h : K ⊆ ⋃ y ∈ K, U y := by
    intro y hK
    exact Set.mem_iUnion₂.mpr ⟨y, hK, hy y hK⟩
  obtain ⟨F, hF, hf, cov⟩ := hc.elim_finite_subcover_image ho h
  refine ⟨F, hF, hf, ?_⟩
  intro x hx
  obtain ⟨y, hK, hxy⟩ := Set.mem_iUnion₂.mp (cov (hs hx))
  exact ⟨y, hK, hl y (hF hK) x hx hxy⟩

/-- Compare two different minimizing lifts by testing each norm on the other lift. -/
theorem lift_costs {V : Type*} (a b : V → ℝ) (S : Set V) (x y : V) (L : ℝ)
    (hx : x ∈ S) (hy : y ∈ S)
    (ha : ∀ z ∈ S, a x ≤ a z) (hb : ∀ z ∈ S, b y ≤ b z)
    (hc : ∀ z ∈ S, a z ≤ L * b z ∧ b z ≤ L * a z) :
    a x ≤ L * b y ∧ b y ≤ L * a x := by
  exact ⟨(ha y hy).trans (hc y hy).1, (hb x hx).trans (hc x hx).2⟩

/-- Combine two errors in the distance of the original frames. -/
theorem distance_budget (a b c e : ℝ) (h : |a - b| ≤ e / 2) (g : |b - c| ≤ e / 2) :
    |a - c| ≤ e := by
  apply (abs_sub_le a b c).trans
  linarith

/-- Every point is covered at its own dimension or by an earlier core. -/
theorem core_alternative {X : Type*} [MetricSpace X] (K A : ℕ → Set X) (r : ℕ → ℝ)
    (hA : ∀ m x, x ∈ A m ↔ x ∈ K m ∧ ¬∃ i < m, ∃ y ∈ A i, dist x y < r i)
    (hr : ∀ m, 0 < r m) (m : ℕ) (x : X) (hx : x ∈ K m) :
    ∃ i ≤ m, ∃ y ∈ A i, dist x y < r i := by
  by_cases h : ∃ i < m, ∃ y ∈ A i, dist x y < r i
  · obtain ⟨i, hi, y, hy, hxy⟩ := h
    exact ⟨i, hi.le, y, hy, hxy⟩
  · exact ⟨m, le_rfl, x, (hA m x).mpr ⟨hx, h⟩, by simpa using hr m⟩

/-- The second derivative of the squared speed from the three jets at zero. -/
theorem speed_second (f g h : ℝ → ℝ) (L k : ℝ)
    (hf : HasDerivAt f 0 0) (hg : HasDerivAt g 0 0) (hh : HasDerivAt h (-3 * k / 8) 0)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0) :
    HasDerivAt (fun x => f x * g x + L * (1 + L * g x) * h x) (-3 * L * k / 8) 0 := by
  have e := (hf.mul hg).add ((((hg.const_mul L).const_add 1).const_mul L).mul hh)
  convert e using 1
  rw [hg0, hh0]
  ring

/-- A long enough segment makes the quadratic coefficient strictly negative. -/
theorem shorter (L k s : ℝ) (hs : 0 < s) (h : 16 * Real.pi ^ 2 < 3 * L * k * s ^ 2) :
    s / 2 * ((Real.pi / s) ^ 2 - 3 * L * k / 16) < 0 := by
  have e : (Real.pi / s) ^ 2 < 3 * L * k / 16 := by
    rw [div_pow]
    field_simp
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr e)

/-- At least three fiber dimensions would be required in the four-sphere example. -/
theorem fiber_range (b r : ℕ) (hd : b + r = 10) (hb : b ≤ 7) : 3 ≤ r := by
  omega

/-- More quartics than the allowed sum of the dimensions of the two obstruction spaces. -/
theorem quartic_count (r : ℕ) (hr : 3 ≤ r) :
    1 + r * (r + 1) / 2 < r * (r + 1) * (r + 2) * (r + 3) / 24 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h : 24 * (1 + (3 + s) * (3 + s + 1) / 2 + 1) ≤
      (3 + s) * (3 + s + 1) * (3 + s + 2) * (3 + s + 3) := by
    have e : 2 * ((3 + s) * (3 + s + 1) / 2) ≤ (3 + s) * (3 + s + 1) := Nat.mul_div_le _ _
    nlinarith [Nat.zero_le (s ^ 4), Nat.zero_le (s ^ 3), Nat.zero_le (s ^ 2)]
  omega

end RicciFlow.FrameFiniteness
