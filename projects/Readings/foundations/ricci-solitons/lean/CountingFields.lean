/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Two dimension bounds from propagation between successive levels

Think of rⱼ = r₀ τ⁻ʲ. Multiply the entire trace at level j by (τ^q)^j
so that growth O(r^q) becomes boundedness. Both equations in the three-dimensional
Bryant argument obey the same normalized inequalities with different q.

A compact operator transfers a normalized vector boundary value one level inward.
All such values extend across the inner domain. No tensor extension operator is
assumed. For the tensor argument we only need a priori estimates on solutions.
The geometric estimates producing these data are separate from this file.
-/

noncomputable section

open Filter Topology Module

namespace RicciFlow.Geometry.CountingFields

/-- The two estimates after multiplying each boundary value by its growth weight.
The first pair of numbers belongs to the inner level, the second to the outer. -/
structure Step (C a l b m : ℝ) : Prop where
  low : 2 * m ≤ l + b / (2 * C)
  high : a ≤ C * l + b / 4

variable {C a l b m : ℝ}

-- BEGIN READER normalize_step
theorem normalize_step {α d w : ℝ} (hC : 1 ≤ C) (hd : 0 < d)
    (hdC : 4 * C * d = 1) (hw : 0 ≤ w) (hl : 0 ≤ l)
    (low : α * m ≤ l + α * b / (4 * C))
    (high : a ≤ C * l + C * d ^ 2 * α * b) :
    Step C (w * a) (w * l) (w * (d * α) * b) (w * (d * α) * m) := by
  have half : 2 * d ≤ 1 := by nlinarith
  constructor
  · have aux := mul_le_mul_of_nonneg_left low (show 0 ≤ 2 * d * w by positivity)
    have aux' := mul_le_mul_of_nonneg_right half (show 0 ≤ w * l by positivity)
    calc
      _ ≤ 2 * d * w * (l + α * b / (4 * C)) := by
        convert aux using 1
        ring
      _ = 2 * d * (w * l) + w * (d * α) * b / (2 * C) := by ring
      _ ≤ _ := by linarith
  · have exactHigh : w * (C * l + C * d ^ 2 * α * b) =
        C * (w * l) + w * (d * α) * b / 4 := by
      linear_combination w * d * α * b / 4 * hdC
    rw [← exactHigh]
    exact mul_le_mul_of_nonneg_left high hw
-- END READER normalize_step

-- BEGIN READER inward
theorem inward (hC : 0 < C) (hl : 0 ≤ l) (hs : Step C a l b m) (ho : b ≤ 2 * C * m) :
    a ≤ 2 * C * l ∧ m ≤ l := by
  have small : b / (2 * C) ≤ m := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hm : m ≤ l := by linarith [hs.low]
  have hb : b ≤ 2 * C * l := ho.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  exact ⟨by nlinarith [hs.high], hm⟩
-- END READER inward

-- BEGIN READER outward
theorem outward (hC : 0 < C) (hl : 0 ≤ l) (hs : Step C a l b m) (hi : 2 * C * l < a) :
    2 * C * m < b ∧ 2 * a ≤ b := by
  refine ⟨lt_of_not_ge (fun h => hi.not_ge (inward hC hl hs h).1), ?_⟩
  linarith [hs.high]
-- END READER outward

-- BEGIN READER bounded_control
theorem bounded_control {A L : ℕ → ℝ} (hC : 0 < C) (hL : ∀ j, 0 ≤ L j)
    (hs : ∀ j, Step C (A j) (L j) (A (j + 1)) (L (j + 1)))
    (bounded : ∃ K, ∀ j, A j ≤ K) (j : ℕ) :
    A j ≤ 2 * C * L j := by
  by_contra! fail
  obtain ⟨K, hK⟩ := bounded
  have grow : ∀ k : ℕ, 2 * C * L (j + k) < A (j + k) ∧
      2 ^ k * A j ≤ A (j + k) := by
    intro k
    induction k with
    | zero => simpa using fail
    | succ k ih =>
      obtain ⟨more, twice⟩ := outward hC (hL (j + k)) (hs (j + k)) ih.1
      refine ⟨more, ?_⟩
      rw [pow_succ']
      exact (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left ih.2
        (by norm_num : (0 : ℝ) ≤ 2)).trans twice)
  have pos : 0 < A j := lt_of_le_of_lt (mul_nonneg (by positivity) (hL j)) fail
  obtain ⟨k, large⟩ := pow_unbounded_of_one_lt (K / A j) (by norm_num : (1 : ℝ) < 2)
  exact ((div_lt_iff₀ pos).mp large).not_ge ((grow k).2.trans (hK (j + k)))
-- END READER bounded_control

private theorem low_bound {A L : ℕ → ℝ} {n : ℕ} (hC : 0 < C)
    (hL : ∀ i, 0 ≤ L i)
    (hs : ∀ i < n, Step C (A i) (L i) (A (i + 1)) (L (i + 1)))
    (ho : A n ≤ 2 * C * L n) :
    ∀ i ≤ n, A i ≤ 2 * C * L i ∧ L n ≤ L i := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨ho, le_rfl⟩
  | of_succ i hi ih =>
    obtain ⟨hc, hm⟩ := inward hC (hL i) (hs i hi) ih.1
    exact ⟨hc, ih.2.trans hm⟩

-- BEGIN READER zero_of_first_zero
theorem zero_of_first_zero {A L : ℕ → ℝ} (hC : 0 < C) (hA : ∀ j, 0 ≤ A j)
    (hL : ∀ j, 0 ≤ L j) (hs : ∀ j, Step C (A j) (L j) (A (j + 1)) (L (j + 1)))
    (bounded : ∃ K, ∀ j, A j ≤ K) (hzero : L 0 = 0) (j : ℕ) : A j = 0 := by
  have hj := bounded_control hC hL hs bounded j
  have hl := (low_bound hC hL (fun i _ => hs i) hj 0 (Nat.zero_le j)).2
  rw [hzero] at hl
  exact le_antisymm (hj.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl)) (hA j)
-- END READER zero_of_first_zero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounded traces fitting the successive inward restriction operators. -/
def traces (T : ℕ → S →L[ℝ] S) : Submodule ℝ (ℕ → S) where
  carrier := {u | (∀ i, T i (u (i + 1)) = u i) ∧ ∃ M, ∀ i, ‖u i‖ ≤ M}
  zero_mem' := ⟨by simp, 0, by simp⟩
  add_mem' := by
    intro u v hu hv
    obtain ⟨hu, M, hM⟩ := hu
    obtain ⟨hv, N, hN⟩ := hv
    refine ⟨fun i => ?_, M + N, fun i => ?_⟩
    · simp [hu i, hv i]
    · exact (norm_add_le (u i) (v i)).trans (add_le_add (hM i) (hN i))
  smul_mem' := by
    intro c u hu
    obtain ⟨hu, M, hM⟩ := hu
    refine ⟨fun i => ?_, ‖c‖ * M, fun i => ?_⟩
    · simp [hu i]
    · simp only [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hM i) (norm_nonneg c)

/-- The low coefficients on the first sphere. -/
def initial (T : ℕ → S →L[ℝ] S) (P : ℕ → S →L[ℝ] E) : traces T →ₗ[ℝ] E where
  toFun u := P 0 (u.val 0)
  map_add' := by intros; simp
  map_smul' := by intros; simp

/-- Inward transfer between two successive spheres, on arbitrary smooth boundary data. -/
def Estimates (C : ℝ) (T : ℕ → S →L[ℝ] S) (P : ℕ → S →L[ℝ] E) : Prop :=
  ∀ i u, Step C ‖T i u‖ ‖P i (T i u)‖ ‖u‖ ‖P (i + 1) u‖

variable {T : ℕ → S →L[ℝ] S} {P : ℕ → S →L[ℝ] E}

-- BEGIN READER initial_injective
theorem initial_injective (hC : 0 < C) (hs : Estimates C T P) :
    Function.Injective (initial T P) := by
  apply (LinearMap.ker_eq_bot.mp)
  rw [eq_bot_iff]
  intro u hu
  have hz : P 0 (u.val 0) = 0 := hu
  change u = 0
  apply Subtype.ext
  funext i
  apply norm_eq_zero.mp
  apply zero_of_first_zero (A := fun j => ‖u.val j‖) (L := fun j => ‖P j (u.val j)‖)
    hC (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) _ u.property.2
    (by simp only [hz, norm_zero]) i
  exact fun j => by simpa only [u.property.1 j] using hs j (u.val (j + 1))
-- END READER initial_injective

private def iterates (T : ℕ → S →L[ℝ] S) (J : E →ₗ[ℝ] S) (n : ℕ) : ℕ → E →ₗ[ℝ] S
  | 0 => J
  | j + 1 => (T (n - (j + 1))).toLinearMap.comp (iterates T J n j)

private def row (T : ℕ → S →L[ℝ] S) (J : E →ₗ[ℝ] S) (n i : ℕ) :=
  iterates T J n (n - i)

private theorem row_last (J : E →ₗ[ℝ] S) (n : ℕ) : row T J n n = J := by
  simp only [row, Nat.sub_self, iterates]

private theorem row_transfer (J : E →ₗ[ℝ] S) {n i : ℕ} (hi : i < n) (x : E) :
    T i (row T J n (i + 1) x) = row T J n i x := by
  unfold row
  have e : n - i = n - (i + 1) + 1 := by omega
  have f : n - (n - (i + 1) + 1) = i := by omega
  rw [e, iterates, f]
  rfl

private theorem row_bounds (hC : 0 < C) (hs : Estimates C T P)
    (n : ℕ) (J : E →ₗ[ℝ] S) (hJ : ∀ x, P n (J x) = x)
    (hb : ∀ x, ‖J x‖ ≤ 2 * C * ‖x‖) (x : E) :
    let u := fun i => row T J n i x
    ‖x‖ ≤ ‖P 0 (u 0)‖ ∧ ∀ i ≤ n, ‖u i‖ ≤ 2 * C * ‖P 0 (u 0)‖ := by
  let u := fun i => row T J n i x
  have last : P n (u n) = x := by simp only [u, row_last, hJ x]
  have big : ‖u n‖ ≤ 2 * C * ‖P n (u n)‖ := by
    rw [last]
    simpa only [u, row_last] using hb x
  have step : ∀ i < n, Step C ‖u i‖ ‖P i (u i)‖ ‖u (i + 1)‖ ‖P (i + 1) (u (i + 1))‖ :=
    fun i hi => by simpa only [u, row_transfer J hi x] using hs i (u (i + 1))
  have all := low_bound (A := fun i => ‖u i‖) (L := fun i => ‖P i (u i)‖)
    hC (fun _ => norm_nonneg _) step big
  refine ⟨by simpa only [last] using (all 0 (Nat.zero_le n)).2, ?_⟩
  intro i hi
  have inside := low_bound (A := fun j => ‖u j‖) (L := fun j => ‖P j (u j)‖)
    hC (fun _ => norm_nonneg _) (fun j hj => step j (hj.trans_le hi)) (all i hi).1
  exact (all i hi).1.trans (mul_le_mul_of_nonneg_left
    (inside 0 (Nat.zero_le i)).2 (by positivity))

-- BEGIN READER finite_extension
theorem finite_extension [FiniteDimensional ℝ E] (hC : 0 < C) (hs : Estimates C T P)
    (n : ℕ) (J : E →ₗ[ℝ] S) (hJ : ∀ x, P n (J x) = x)
    (hb : ∀ x, ‖J x‖ ≤ 2 * C * ‖x‖) (e : E) :
    ∃ u : ℕ → S, P 0 (u 0) = e ∧ (∀ i < n, T i (u (i + 1)) = u i) ∧
      ∀ i ≤ n, ‖u i‖ ≤ 2 * C * ‖e‖ := by
  let f := (P 0).toLinearMap.comp (row T J n 0)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hfx : P 0 (row T J n 0 x) = 0 := hx
    have hu := (row_bounds hC hs n J hJ hb x).1
    rw [hfx, norm_zero] at hu
    exact norm_le_zero_iff.mp hu
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective inj e
  change P 0 (row T J n 0 x) = e at hx
  refine ⟨fun i => row T J n i x, hx, fun _ hi => row_transfer J hi x, ?_⟩
  simpa only [hx] using (row_bounds hC hs n J hJ hb x).2
-- END READER finite_extension

-- BEGIN READER extend_limit
theorem extend_limit (hT : ∀ i, IsCompactOperator (T i)) {M : ℝ} {e : E}
    (he : ∀ n : ℕ, ∃ u : ℕ → S, P 0 (u 0) = e ∧ (∀ i < n, T i (u (i + 1)) = u i) ∧
      ∀ i ≤ n, ‖u i‖ ≤ M) :
    ∃ u : traces T, initial T P u = e ∧ ∀ j, ‖u.val j‖ ≤ M := by
  choose u first along bound using he
  have hM := (norm_nonneg _).trans (bound 0 0 le_rfl)
  let K (i : ℕ) := closure (T i '' Metric.closedBall (0 : S) M)
  have comp : ∀ i, IsCompact (K i) := fun i =>
    IsCompactOperator.isCompact_closure_image_closedBall
      (f := (T i).toLinearMap) (hT i) M
  let v (n i : ℕ) := if i < n then u n i else 0
  have member (n i : ℕ) : v n i ∈ K i := by
    apply subset_closure
    by_cases hi : i < n
    · refine ⟨u n (i + 1), ?_, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right] using bound n (i + 1) hi
      · simpa only [v, ite_eq_left hi] using along n i hi
    · exact ⟨0, by simpa using hM, by simp [v, hi]⟩
  obtain ⟨x, _, φ, hφ, lim⟩ := (isCompact_pi_infinite comp).tendsto_subseq member
  have conv (i : ℕ) : Tendsto (fun n => u (φ n) i) atTop (𝓝 (x i)) := by
    apply (tendsto_pi_nhds.mp lim i).congr'
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
    simp only [Function.comp_apply, v, ite_eq_left hn]
  have compat (i : ℕ) : T i (x (i + 1)) = x i := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (((T i).continuous.tendsto _).comp (conv (i + 1))) (conv i)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
    exact along (φ n) i hn
  have size (i : ℕ) : ‖x i‖ ≤ M := by
    apply le_of_tendsto (conv i).norm
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
    exact bound (φ n) i hn
  refine ⟨⟨x, compat, M, size⟩, ?_, size⟩
  change P 0 (x 0) = e
  exact tendsto_nhds_unique_of_eventuallyEq (((P 0).continuous.tendsto _).comp (conv 0))
    tendsto_const_nhds (.of_forall fun n => first (φ n))
-- END READER extend_limit

-- BEGIN READER initial_bijective
theorem initial_bijective [FiniteDimensional ℝ E] (hC : 0 < C) (hs : Estimates C T P)
    (hT : ∀ i, IsCompactOperator (T i))
    (J : ℕ → E →ₗ[ℝ] S) (hJ : ∀ n x, P n (J n x) = x)
    (hb : ∀ n x, ‖J n x‖ ≤ 2 * C * ‖x‖) : Function.Bijective (initial T P) := by
  refine ⟨initial_injective hC hs, fun e => ?_⟩
  obtain ⟨u, hu, _⟩ := extend_limit (P := P) hT (fun n =>
    finite_extension hC hs n (J n) (hJ n) (hb n) e)
  exact ⟨u, hu⟩
-- END READER initial_bijective

variable {B G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The normalized estimates on a sequence of tensor traces. -/
def Controlled (C : ℝ) (Q : ℕ → B →ₗ[ℝ] G) (y : ℕ → B) : Prop :=
  (∀ i, Step C ‖y i‖ ‖Q i (y i)‖ ‖y (i + 1)‖ ‖Q (i + 1) (y (i + 1))‖) ∧
    ∃ K, ∀ i, ‖y i‖ ≤ K

-- BEGIN READER tensor_bound
theorem tensor_bound [FiniteDimensional ℝ G]
    (hC : 0 < C) (Q : ℕ → B →ₗ[ℝ] G) (Y : Submodule ℝ (ℕ → B))
    (hY : ∀ y ∈ Y, Controlled C Q y) :
    FiniteDimensional ℝ Y ∧ finrank ℝ Y ≤ finrank ℝ G := by
  let f : Y →ₗ[ℝ] G :=
    { toFun := fun y => Q 0 (y.val 0)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    have hz : Q 0 (y.val 0) = 0 := hy
    obtain ⟨step, size⟩ := hY y.val y.property
    change y = 0
    apply Subtype.ext
    funext i
    apply norm_eq_zero.mp
    exact zero_of_first_zero (A := fun j => ‖y.val j‖) (L := fun j => ‖Q j (y.val j)‖)
      hC (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) step size (by simp [hz]) i
  exact ⟨Module.Finite.of_injective f inj, LinearMap.finrank_le_finrank_of_injective inj⟩
-- END READER tensor_bound

-- BEGIN READER dimension_gap
theorem dimension_gap [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (hC : 0 < C) (hs : Estimates C T P) (hT : ∀ i, IsCompactOperator (T i))
    (J : ℕ → E →ₗ[ℝ] S) (hJ : ∀ n x, P n (J n x) = x)
    (hb : ∀ n x, ‖J n x‖ ≤ 2 * C * ‖x‖) (Q : ℕ → B →ₗ[ℝ] G)
    (L : traces T →ₗ[ℝ] (ℕ → B)) (hL : ∀ u, Controlled C Q (L u)) :
    finrank ℝ E ≤ finrank ℝ G + finrank ℝ (LinearMap.ker L) := by
  have bij := initial_bijective hC hs hT J hJ hb
  let eqv := LinearEquiv.ofBijective (initial T P) bij
  let : FiniteDimensional ℝ (traces T) := eqv.symm.finiteDimensional
  have hY : ∀ y ∈ LinearMap.range L, Controlled C Q y := by
    rintro _ ⟨u, rfl⟩
    exact hL u
  calc
    _ = finrank ℝ (traces T) := eqv.symm.finrank_eq
    _ = _ := (LinearMap.finrank_range_add_finrank_ker L).symm
    _ ≤ _ := Nat.add_le_add_right (tensor_bound hC Q _ hY).2 _
-- END READER dimension_gap

private theorem independent_pair {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y)
    (size : 2 ≤ finrank ℝ (LinearMap.ker L)) :
    ∃ u : Fin 2 → X, LinearIndependent ℝ u ∧ ∀ i, L (u i) = 0 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank size
  let K := LinearMap.ker L
  exact ⟨K.subtype ∘ v, hv.map' K.subtype K.ker_subtype, fun i => (v i).property⟩

-- BEGIN READER two_directions
theorem two_directions [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (hC : 0 < C) (hs : Estimates C T P) (hT : ∀ i, IsCompactOperator (T i))
    (J : ℕ → E →ₗ[ℝ] S) (hJ : ∀ n x, P n (J n x) = x)
    (hb : ∀ n x, ‖J n x‖ ≤ 2 * C * ‖x‖) (Q : ℕ → B →ₗ[ℝ] G)
    (L : traces T →ₗ[ℝ] (ℕ → B)) (hL : ∀ u, Controlled C Q (L u))
    (h7 : finrank ℝ E = 7) (h5 : finrank ℝ G = 5) :
    ∃ u : Fin 2 → traces T, LinearIndependent ℝ u ∧ ∀ i, L (u i) = 0 := by
  have gap := dimension_gap hC hs hT J hJ hb Q L hL
  rw [h7, h5] at gap
  exact independent_pair L (by omega)
-- END READER two_directions

open Matrix

-- BEGIN READER bracket_axis
theorem bracket_axis (a b x : Fin 3 → ℝ) :
    b ⨯₃ (a ⨯₃ x) - a ⨯₃ (b ⨯₃ x) = (b ⨯₃ a) ⨯₃ x := by
  rw [leibniz_cross b a x, add_sub_cancel_right]
-- END READER bracket_axis

-- BEGIN READER all_axes
theorem all_axes {a b : Fin 3 → ℝ} (h : LinearIndependent ℝ ![a, b]) :
    Submodule.span ℝ (Set.range ![b ⨯₃ a, b, a]) = ⊤ := by
  have hn : b ⨯₃ a ≠ 0 := by
    rw [← cross_anticomm, neg_ne_zero, crossProduct_ne_zero_iff_linearIndependent]
    exact h
  have det : Matrix.det ![b ⨯₃ a, b, a] ≠ 0 := by
    rw [← triple_product_eq_det]
    exact fun hzero => hn (dotProduct_self_eq_zero.mp hzero)
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero det
  apply hi.span_eq_top_of_card_eq_finrank
  rw [finrank_pi]
-- END READER all_axes

end RicciFlow.Geometry.CountingFields
