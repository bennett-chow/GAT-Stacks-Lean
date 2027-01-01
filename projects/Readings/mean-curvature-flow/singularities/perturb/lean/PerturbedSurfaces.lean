/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Sequences
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small perturbations of an initial surface

We check the passage from isolation of marked events to countably many
exceptional parameters, the selection of surfaces on either side, exclusion of
collisions, control of a phase and comparisons after magnification.
Geometric compactness, first singular times, the gap and the classification
of the limiting models remain inputs to these deductions.
-/

open Filter Set TopologicalSpace
open scoped Topology

namespace RicciFlow.MeanCurvature


/-- Isolation follows from the impossibility of approaching a mark
by other marks. No assertion that the set of marks is closed is needed. -/
-- BEGIN READER perturb_isolated
theorem perturb_isolated {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (A : Set Y)
    (h : ∀ y ∈ A, ∀ u : ℕ → Y, (∀ n, u n ∈ A ∧ u n ≠ y) →
      Tendsto u atTop (𝓝 y) → False) : IsDiscrete A := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  have hn : y ∉ closure (A \ {y}) := by
    intro hc
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hc
    exact h y hy u hu ht
  refine ⟨(closure (A \ {y}))ᶜ, isClosed_closure.isOpen_compl, ?_⟩
  apply le_antisymm
  · intro z hz
    by_contra he
    exact hz.1 (subset_closure (show z ∈ A \ {y} from ⟨hz.2, he⟩))
  · exact singleton_subset_iff.mpr ⟨hn, hy⟩
-- END READER perturb_isolated

/-- Project a discrete subset of a second countable space to the
parameter axis. There need not be a common isolation radius. -/
-- BEGIN READER perturb_exceptional
theorem perturb_exceptional {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {A : Set Y} (ha : IsDiscrete A) (parameter : Y → ℝ) (bad : Set ℝ)
    (cover : ∀ s ∈ bad, ∃ y ∈ A, parameter y = s) : bad.Countable := by
  have hc := (HereditarilyLindelofSpace.isLindelof A).countable_of_isDiscrete ha
  exact (hc.image parameter).mono cover
-- END READER perturb_exceptional

/-- The countable exceptional parameters can be avoided inside every
open interval. -/
-- BEGIN READER perturb_inside
theorem perturb_inside {bad : Set ℝ} (h : bad.Countable) {a b : ℝ} (hab : a < b) :
    ∃ s, a < s ∧ s < b ∧ s ∉ bad := by
  obtain ⟨x, hx, hy⟩ := exists_between hab
  obtain ⟨s, ⟨hs, ht⟩, hn⟩ := (h.dense_compl ℝ).inter_open_nonempty
    (Ioo a b) isOpen_Ioo ⟨x, hx, hy⟩
  exact ⟨s, hs, ht, hn⟩
-- END READER perturb_inside

/-- Choose one good parameter on each side of zero and in each member
of a prescribed shrinking sequence of neighborhoods. -/
-- BEGIN READER perturb_both_sides
theorem perturb_both_sides {bad : Set ℝ} (h : bad.Countable)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (hz : Tendsto e atTop (𝓝 0)) :
    ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
      ∀ n, -e n < u n ∧ u n < 0 ∧ 0 < v n ∧ v n < e n ∧ u n ∉ bad ∧ v n ∉ bad := by
  choose u hu using fun n ↦ perturb_inside h (neg_lt_zero.mpr (he n))
  choose v hv using fun n ↦ perturb_inside h (he n)
  refine ⟨u, v, ?_, ?_, fun n ↦
    ⟨(hu n).1, (hu n).2.1, (hv n).1, (hv n).2.1, (hu n).2.2, (hv n).2.2⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hz.neg)
      tendsto_const_nhds (fun n ↦ (hu n).1.le) (fun n ↦ (hu n).2.1.le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun n ↦ (hv n).1.le) (fun n ↦ (hv n).2.1.le)
-- END READER perturb_both_sides

/-- The whole ball is covered if its center can be displaced by all
sufficiently small translations. -/
-- BEGIN READER perturb_ball
theorem perturb_ball {V : Type*} [NormedAddCommGroup V]
    (x : V) (R : Set V) (d : ℝ) (h : ∀ w : V, ‖w‖ < d → x + w ∈ R) :
    Metric.ball x d ⊆ R := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  simpa using h (z - x) hz
-- END READER perturb_ball

/-- A collision would put an open cylinder into a single closed phase.
The boundary information is needed only at one strictly earlier point. -/
-- BEGIN READER perturb_no_collision
theorem perturb_no_collision {V : Type*} [MetricSpace V] (x : V)
    (T a d : ℝ) (C : Set (V × ℝ)) (N : ℝ → Set V)
    (tube : ∀ t ∈ Ioo a T, ∀ y ∈ N t, ∀ z, dist z y < d → (z, t) ∈ C)
    (edge : ∃ t ∈ Ioo a T, ∃ z ∈ Metric.ball x (d / 2), (z, t) ∈ frontier C) :
    ¬ (∀ t ∈ Ioo a T, ∃ y ∈ N t, dist y x < d / 2) := by
  intro near
  have inside : Metric.ball x (d / 2) ×ˢ Ioo a T ⊆ C := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    obtain ⟨y, hy, hd⟩ := near t ht
    apply tube t ht y hy z
    change dist z x < d / 2 at hz
    linarith [dist_triangle z x y, dist_comm x y]
  obtain ⟨t, ht, z, hz, hm⟩ := edge
  exact hm.2 (interior_maximal inside (Metric.isOpen_ball.prod isOpen_Ioo) ⟨hz, ht⟩)
-- END READER perturb_no_collision

/-- In a connected patch avoiding the common boundary, a single point
outside the chosen phase excludes the entire patch from that phase. -/
-- BEGIN READER perturb_path
theorem perturb_path {Y : Type*} [TopologicalSpace Y] (C K : Set Y)
    (closed : IsClosed C) (chain : IsPreconnected K)
    (avoid : ∀ y ∈ K, y ∉ frontier C) (x : Y) (hx : x ∈ K) (hc : x ∉ C) :
    ∀ y ∈ K, y ∉ C := by
  have side (y : Y) (hy : y ∈ K) (hz : y ∈ C) : y ∈ interior C := by
    by_contra h
    exact avoid y hy ⟨subset_closure hz, h⟩
  have cover : K ⊆ Cᶜ ∪ interior C := by
    intro y hy
    by_cases h : y ∈ C
    · exact Or.inr (side y hy h)
    · exact Or.inl h
  intro y hy h
  obtain ⟨z, _, hz, hi⟩ := chain _ _ closed.isOpen_compl isOpen_interior cover
    ⟨x, hx, hc⟩ ⟨y, hy, side y hy h⟩
  exact hz (interior_subset hi)
-- END READER perturb_path

/-- If one whole neighborhood is eventually forbidden, limits of marked
points cannot lie in that neighborhood. -/
-- BEGIN READER perturb_forbidden
theorem perturb_forbidden {Y : Type*} [TopologicalSpace Y] (C : ℕ → Set Y)
    (U : Set Y) (openU : IsOpen U) (x : Y) (hx : x ∈ U)
    (empty : ∀ᶠ n in atTop, ∀ y ∈ U, y ∉ C n)
    (u : ℕ → Y) (hu : ∀ᶠ n in atTop, u n ∈ C n) :
    ¬ Tendsto u atTop (𝓝 x) := by
  intro ht
  obtain ⟨n, hn, he, hc⟩ :=
    ((ht.eventually (openU.mem_nhds hx)).and (empty.and hu)).exists
  exact he (u n) hn hc
-- END READER perturb_forbidden

/-- An earlier point of the first track lies on the spacetime frontier.
A whole ball around the other lies in the chosen region at that time. -/
-- BEGIN READER perturb_margin
theorem perturb_margin {V : Type*} [MetricSpace V] (x y : V)
    (t d : ℝ) (C : Set (V × ℝ)) (ht : 0 < t)
    (past : ∀ u ∈ Ioo 0 t, ∃ p q : V,
      dist p x ≤ 2 * Real.sqrt (t - u) ∧ dist q y ≤ 2 * Real.sqrt (t - u) ∧
      (p, u) ∈ frontier C ∧ (∀ z, dist z q < d → (z, u) ∈ C)) :
    d ≤ dist x y := by
  by_contra! h
  let e := (d - dist x y) / 3
  have he : 0 < e := by dsimp [e]; linarith
  let a := max 0 (t - (e / 2) ^ 2)
  have ha : a < t := max_lt ht (sub_lt_self _ (by positivity))
  have small : ∀ u ∈ Ioo a t, 2 * Real.sqrt (t - u) < e := by
    intro u hu
    have hsq := (le_max_right 0 (t - (e / 2) ^ 2)).trans_lt hu.1
    have bound : Real.sqrt (t - u) < e / 2 := by
      apply (Real.sqrt_lt (sub_nonneg.mpr hu.2.le) (by positivity)).mpr
      linarith
    linarith
  have cover : Metric.ball x e ×ˢ Ioo a t ⊆ C := by
    rintro ⟨z, u⟩ ⟨hz, hu⟩
    obtain ⟨_, q, _, hq, _, ball⟩ :=
      past u ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, hu.2⟩
    apply ball
    change dist z x < e at hz
    have sum : 3 * e = d - dist x y := by dsimp [e]; ring
    linarith [dist_triangle z x q, dist_triangle x y q, dist_comm y q, small u hu]
  obtain ⟨u, hu⟩ := exists_between ha
  obtain ⟨p, _, hp, _, edge, _⟩ :=
    past u ⟨lt_of_le_of_lt (le_max_left _ _) hu.1, hu.2⟩
  exact edge.2 (interior_maximal cover (Metric.isOpen_ball.prod isOpen_Ioo)
    ⟨hp.trans_lt (small u hu), hu⟩)
-- END READER perturb_margin

/-- Two nearby observation points can be chosen at every common earlier time.
Let that time tend to the earlier of the two marked events. -/
-- BEGIN READER perturb_reach
theorem perturb_reach {V : Type*} [MetricSpace V] (x y : V) (T U d : ℝ)
    (hT : 0 < T) (hU : 0 < U) (hd : 0 ≤ d)
    (past : ∀ t ∈ Ioo 0 (min T U), ∃ p q : V,
      dist p x ≤ 2 * Real.sqrt (T - t) ∧ dist q y ≤ 2 * Real.sqrt (U - t) ∧
      d ≤ dist p q) :
    d ≤ dist x y + 2 * Real.sqrt |U - T| ∧
    d ^ 2 ≤ 5 * (dist x y ^ 2 + |U - T|) := by
  let m := min T U
  let f := fun t => dist x y + 2 * Real.sqrt (T - t) + 2 * Real.sqrt (U - t)
  have hf : Continuous f := continuous_const.add
    ((continuous_const.sub continuous_id).sqrt.const_mul 2) |>.add
      ((continuous_const.sub continuous_id).sqrt.const_mul 2)
  have hm : d ≤ f m := by
    apply ge_of_tendsto (hf.continuousWithinAt (s := Iio m)).tendsto
    filter_upwards [Ioo_mem_nhdsLT (lt_min hT hU)] with t ht
    obtain ⟨p, q, hp, hq, lower⟩ := past t ht
    dsimp [f]
    linarith [dist_triangle p x q, dist_triangle x y q, dist_comm y q]
  have bound : d ≤ dist x y + 2 * Real.sqrt |U - T| := by
    rcases le_total T U with h | h
    · simpa [f, m, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)] using hm
    · simpa [f, m, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)] using hm
  refine ⟨bound, ?_⟩
  have sq := pow_le_pow_left₀ hd bound 2
  nlinarith [sq_nonneg (2 * dist x y - Real.sqrt |U - T|), Real.sq_sqrt (abs_nonneg (U - T))]
-- END READER perturb_reach

/-- For two distinct marks use a homogeneous parabolic radius.
It is positive even if the spatial displacement vanishes. -/
-- BEGIN READER perturb_scale
theorem perturb_scale (a t : ℝ) (ne : a ≠ 0 ∨ t ≠ 0) :
    0 < Real.sqrt (a ^ 2 + |t|) := by
  rw [Real.sqrt_pos]
  rcases ne with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (abs_nonneg t)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (abs_pos.mpr h)
-- END READER perturb_scale

/-- Normalization makes all displacements live on the same bounded
surface. The time coordinate uses the square of the scale. -/
-- BEGIN READER perturb_normalize
theorem perturb_normalize (a t r : ℝ) (hr : 0 < r) (he : r ^ 2 = a ^ 2 + |t|) :
    (a / r) ^ 2 + |t / r ^ 2| = 1 := by
  rw [div_pow, abs_div, abs_of_pos (sq_pos_of_pos hr), ← add_div, ← he]
  exact div_self (by positivity)
-- END READER perturb_normalize

/-- The normalized mark stays different from the origin after taking a
subsequence. All the displacement may be in the time coordinate. -/
-- BEGIN READER perturb_nonzero
theorem perturb_nonzero (b s : ℕ → ℝ) (x t : ℝ)
    (hb : Tendsto b atTop (𝓝 x)) (hs : Tendsto s atTop (𝓝 t))
    (norm : ∀ i, b i ^ 2 + |s i| = 1) : x ≠ 0 ∨ t ≠ 0 := by
  have eq : x ^ 2 + |t| = 1 := tendsto_nhds_unique ((hb.pow 2).add hs.abs)
    (by simp only [norm]; exact tendsto_const_nhds)
  by_contra! h
  simp [h.1, h.2] at eq
-- END READER perturb_nonzero

/-- The two bounds meet. Marked densities converge to F. Each marked
density compares to the reading on an earlier slice. The limit of these
earlier readings is the new density and cannot exceed the entropy. -/
-- BEGIN READER perturb_match
theorem perturb_match (d : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (F density entropy : ℝ) (marks : Tendsto d atTop (𝓝 F))
    (past : ∀ j, ∀ᶠ i in atTop, d i ≤ A j i)
    (first : ∀ j, Tendsto (A j) atTop (𝓝 (B j)))
    (second : Tendsto B atTop (𝓝 density))
    (upper : density ≤ entropy) (total : entropy ≤ F) :
    density = F ∧ entropy = F := by
  have lo : F ≤ density := ge_of_tendsto second (Eventually.of_forall fun j ↦
    le_of_tendsto_of_tendsto marks (first j) (past j))
  exact ⟨le_antisymm (upper.trans total) lo, le_antisymm total (lo.trans upper)⟩
-- END READER perturb_match

/-- The transported time in the shrinking profile is the original
time shifted by minus the displacement of the pole. -/
-- BEGIN READER perturb_delay
theorem perturb_delay (t a : ℝ) :
    Real.sqrt (-(t - a)) = Real.sqrt (a - t) := by rw [neg_sub]
-- END READER perturb_delay

/-- Compare a time translate with the same closed phase, in either
direction of local nesting. The earlier or the later boundary can be used. -/
-- BEGIN READER perturb_nesting
theorem perturb_nesting {Y : Type*} (C W : ℝ → Set Y)
    (boundary : ∀ t : ℝ, t < 0 → W t ⊆ C t)
    (order : (∀ a b : ℝ, a < b → b < 0 → C b ⊆ C a) ∨
             (∀ a b : ℝ, a < b → b < 0 → C a ⊆ C b)) :
    ∃ d : ℝ, (d = -1 ∨ d = 1) ∧ ∀ t < -1, W (t - d) ⊆ C t := by
  rcases order with h | h
  · refine ⟨-1, Or.inl rfl, fun t ht ↦ ?_⟩
    exact (boundary _ (by linarith)).trans (h t _ (by linarith) (by linarith))
  · refine ⟨1, Or.inr rfl, fun t ht ↦ ?_⟩
    exact (boundary _ (by linarith)).trans (h _ t (by linarith) (by linarith))
-- END READER perturb_nesting


/-- Strict local nesting before magnification implies weak nesting of
the limiting closed regions. One first compares interior points only. -/
-- BEGIN READER perturb_inclusion
theorem perturb_inclusion {Y : Type*} [TopologicalSpace Y] (A B : Set Y)
    (a b : ℕ → Set Y) (regular : closure (interior A) = A) (closed : IsClosed B)
    (inside : ∀ x ∈ interior A, ∀ᶠ i in atTop, x ∈ a i)
    (outside : ∀ x ∉ B, ∀ᶠ i in atTop, x ∉ b i)
    (order : ∀ x, ∀ᶠ i in atTop, x ∈ a i → x ∈ b i) : A ⊆ B := by
  have h : interior A ⊆ B := by
    intro x hx
    by_contra h
    obtain ⟨i, ha, hb, ho⟩ := ((inside x hx).and ((outside x h).and (order x))).exists
    exact hb (ho ha)
  rw [← regular]
  exact closure_minimal h closed
-- END READER perturb_inclusion

/-- Both normalized displacements have limits along one subsequence,
and at least one limit is nonzero. The input vectors and times are the
differences from the central event before magnification. -/
-- BEGIN READER perturb_subsequence
theorem perturb_subsequence {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ProperSpace V] (x : ℕ → V) (t : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (ne : ∀ i, x i ≠ 0 ∨ t i ≠ 0) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ i, 0 < r i) ∧
      (∀ i, r i ^ 2 = ‖x i‖ ^ 2 + |t i|) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : V, ∃ s : ℝ, (b ≠ 0 ∨ s ≠ 0) ∧
        Tendsto (fun j ↦ (r (φ j))⁻¹ • x (φ j)) atTop (𝓝 b) ∧
        Tendsto (fun j ↦ t (φ j) / r (φ j) ^ 2) atTop (𝓝 s) := by
  let r (i : ℕ) := Real.sqrt (‖x i‖ ^ 2 + |t i|)
  have hr (i : ℕ) : 0 < r i :=
    perturb_scale _ _ ((ne i).imp_left norm_ne_zero_iff.mpr)
  have hsq (i : ℕ) : r i ^ 2 = ‖x i‖ ^ 2 + |t i| :=
    Real.sq_sqrt (by positivity)
  have hz : Tendsto r atTop (𝓝 0) := by
    simpa only [norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide), abs_zero,
      add_zero, Real.sqrt_zero] using ((hx.norm.pow 2).add ht.abs).sqrt
  let u (i : ℕ) := ((r i)⁻¹ • x i, t i / r i ^ 2)
  have hu (i : ℕ) : ‖(u i).1‖ ^ 2 + |(u i).2| = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr i), ← div_eq_inv_mul]
    exact perturb_normalize _ _ _ (hr i) (hsq i)
  have hin (i : ℕ) : u i ∈ Metric.closedBall (0 : V × ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by nlinarith [hu i, abs_nonneg (u i).2])
      (by linarith [hu i, sq_nonneg ‖(u i).1‖])
  obtain ⟨⟨b, s⟩, _, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hin
  have hb : Tendsto (fun j ↦ (u (φ j)).1) atTop (𝓝 b) := hlim.fst_nhds
  have hs : Tendsto (fun j ↦ (u (φ j)).2) atTop (𝓝 s) := hlim.snd_nhds
  refine ⟨r, hz, hr, hsq, φ, hφ, b, s, ?_, hb, hs⟩
  exact (perturb_nonzero _ _ _ _ hb.norm hs fun j ↦ hu (φ j)).imp_left norm_ne_zero_iff.mp
-- END READER perturb_subsequence

end RicciFlow.MeanCurvature
