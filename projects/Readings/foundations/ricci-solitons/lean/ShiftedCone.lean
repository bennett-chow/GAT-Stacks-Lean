/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform limits of moving distances

Packing is only required eventually at each fixed resolution.
The limiting pseudometric need not separate the points of the original set.
-/

set_option autoImplicit false

open Filter Topology

namespace RicciFlow.DistanceLimit

variable {X ι : Type*} {l : Filter ι} {d : ι → X → X → ℝ} {D : X → X → ℝ}

-- BEGIN READER packing_limit
/-- Test a finite separated set at one sufficiently late time. -/
theorem packing_limit [l.NeBot]
    (hlim : ∀ x y, Tendsto (fun i => d i x y) l (𝓝 (D x y)))
    {r : ℝ} (hr : 0 < r) {N : ℕ}
    (hpack : ∀ᶠ i in l, ∀ s : Finset X,
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r / 2 ≤ d i x y) → s.card ≤ N)
    (s : Finset X) (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ D x y) :
    s.card ≤ N := by
  have hsep : ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r / 2 ≤ d i x y := by
    refine (eventually_all_finset s).2 fun x hx => (eventually_all_finset s).2 fun y hy => ?_
    by_cases h : x = y
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    have hlt := lt_of_lt_of_le (half_lt_self hr) (hs x hx y hy h)
    filter_upwards [(tendsto_order.1 (hlim x y)).1 _ hlt] with i hi
    exact fun _ => hi.le
  obtain ⟨i, hi, hi'⟩ := (hpack.and hsep).exists
  exact hi s hi'
-- END READER packing_limit

-- BEGIN READER finite_net
/-- A maximum-cardinality packing covers at the same radius, even for an empty space. -/
theorem finite_net (hrefl : ∀ x, D x x = 0) (hsym : ∀ x y, D x y = D y x)
    {r : ℝ} (hr : 0 < r) {N : ℕ}
    (hpack : ∀ s : Finset X, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ D x y) → s.card ≤ N) :
    ∃ s : Finset X, s.card ≤ N ∧ ∀ x, ∃ y ∈ s, D x y < r := by
  classical
  let P (n : ℕ) := ∃ s : Finset X, s.card = n ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ D x y
  have hz : P 0 := ⟨∅, rfl, by simp⟩
  obtain ⟨s, he, hs⟩ := Nat.findGreatest_spec (Nat.zero_le N) hz
  refine ⟨s, hpack s hs, fun x => ?_⟩
  by_contra! h
  have hx : x ∉ s := fun hx => (not_le.mpr hr) ((hrefl x) ▸ h x hx)
  have hnew : ∀ a ∈ insert x s, ∀ b ∈ insert x s, a ≠ b → r ≤ D a b := by
    intro a ha₀ b hb₀ hab
    rcases Finset.mem_insert.mp ha₀ with rfl | ha <;>
      rcases Finset.mem_insert.mp hb₀ with rfl | hb
    · exact (hab rfl).elim
    · exact h b hb
    · rw [hsym]
      exact h a ha
    · exact hs a ha b hb hab
  have hle := Nat.le_findGreatest (P := P) (hpack _ hnew) ⟨_, rfl, hnew⟩
  rw [Finset.card_insert_of_notMem hx, he] at hle
  exact (Nat.not_succ_le_self _) hle
-- END READER finite_net

-- BEGIN READER uniform_of_packing
/-- One-sided comparison makes the same limiting net work for all sufficiently late metrics. -/
theorem uniform_of_packing [l.NeBot]
    (hrefl : ∀ i x, d i x x = 0) (hsym : ∀ i x y, d i x y = d i y x)
    (htri : ∀ i x y z, d i x z ≤ d i x y + d i y z)
    (hlim : ∀ x y, Tendsto (fun i => d i x y) l (𝓝 (D x y)))
    (hupper : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∀ x y, d i x y ≤ D x y + r)
    (hpack : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ᶠ i in l, ∀ s : Finset X,
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ d i x y) → s.card ≤ N) :
    TendstoUniformly (fun i (p : X × X) => d i p.1 p.2) (fun p => D p.1 p.2) l := by
  have hz : ∀ x, D x x = 0 := fun x =>
    tendsto_nhds_unique (hlim x x) (by simp only [hrefl]; exact tendsto_const_nhds)
  have hs : ∀ x y, D x y = D y x := fun x y =>
    tendsto_nhds_unique (hlim x y) ((hlim y x).congr (fun i => hsym i y x))
  have ht : ∀ x y z, D x z ≤ D x y + D y z := fun x y z =>
    le_of_tendsto_of_tendsto (hlim x z) ((hlim x y).add (hlim y z))
      (Eventually.of_forall fun i => htri i x y z)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  let r := ε / 8
  have hr : 0 < r := by unfold r; linarith
  obtain ⟨N, hN⟩ := hpack (r / 2) (half_pos hr)
  obtain ⟨s, _, hnet⟩ := finite_net hz hs hr (packing_limit hlim hr hN)
  have hc : ∀ᶠ i in l, ∀ u ∈ s, ∀ v ∈ s, D u v < d i u v + r := by
    refine (eventually_all_finset s).2 fun u _ => (eventually_all_finset s).2 fun v _ => ?_
    filter_upwards [(tendsto_order.1 (hlim u v)).1 (D u v - r) (by linarith)] with i hi
    linarith
  filter_upwards [hc, hupper r hr] with i hi hu
  rintro ⟨x, y⟩
  obtain ⟨u, hu', hx⟩ := hnet x
  obtain ⟨v, hv', hy⟩ := hnet y
  rw [Real.dist_eq, abs_lt]
  have he : ε = 8 * r := by unfold r; linarith
  constructor
  · linarith only [he, hr, hu x y]
  · have h1 := ht u v y
    rw [hs v y] at h1
    have h2 := htri i u x v
    rw [hsym i u x] at h2
    linarith only [he, hr, hx, hy, hi u hu' v hv', ht x u y, h1, h2, htri i x y v,
      hu x u, hu y v]
-- END READER uniform_of_packing

-- BEGIN READER corrected_limit
/-- The corrected distances are monotone. Their supremum controls every earlier distance. -/
theorem corrected_limit [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {e f : ι → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hm : Monotone fun i => f i - e i) (hb : BddAbove (Set.range fun i => f i - e i)) :
    Tendsto f atTop (𝓝 (⨆ i, f i - e i)) ∧ ∀ i, f i ≤ (⨆ j, f j - e j) + e i := by
  constructor
  · simpa only [sub_add_cancel, add_zero] using (tendsto_atTop_ciSup hm hb).add he
  · intro i
    exact sub_le_iff_le_add.mp (le_ciSup hb i)
-- END READER corrected_limit

-- BEGIN READER monotone_uniform
/-- The limit is constructed, with no fixed ambient topology on the point set. -/
theorem monotone_uniform [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (hrefl : ∀ i x, d i x x = 0) (hsym : ∀ i x y, d i x y = d i y x)
    (htri : ∀ i x y z, d i x z ≤ d i x y + d i y z)
    {e : ι → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ x y, Monotone fun i => d i x y - e i)
    (hb : ∀ x y, BddAbove (Set.range fun i => d i x y - e i))
    (hpack : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ᶠ i in atTop, ∀ s : Finset X,
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ d i x y) → s.card ≤ N) :
    TendstoUniformly (fun i (p : X × X) => d i p.1 p.2)
      (fun p => ⨆ i, d i p.1 p.2 - e i) atTop := by
  have h := fun x y => corrected_limit (f := fun i => d i x y) he (hm x y) (hb x y)
  apply uniform_of_packing hrefl hsym htri (fun x y => (h x y).1) _ hpack
  intro r hr
  filter_upwards [(tendsto_order.1 he).2 r hr] with i hi x y
  exact (h x y).2 i |>.trans (add_le_add_right hi.le _)
-- END READER monotone_uniform

end RicciFlow.DistanceLimit

/-!
# Recovering cone angles by changing the scale

Comparison with two different boundary levels controls the same chord after
two changes of variable. Inverting a unit chord loses a square root near π.
-/

set_option autoImplicit false

open Filter Topology Real

namespace RicciFlow.ConeAngle

variable {X : Type*} {a b : ℝ}

-- BEGIN READER ordered_angle
/-- Inverse chord estimate in the ordered case, including the antipodal endpoint. -/
theorem ordered_angle (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    (b - a) ^ 2 ≤ π ^ 2 * (2 * sin (b / 2) - 2 * sin (a / 2)) := by
  let u := (b / 2 - a / 2) / 2
  let v := (b / 2 + a / 2) / 2
  have hu : 0 ≤ u := by unfold u; linarith
  have huv : v ≤ π / 2 - u := by unfold u v; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have h₁ : 2 / π * u ≤ sin u := mul_le_sin hu (by linarith)
  have h₂ : sin u ≤ cos v := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hv (by linarith [pi_pos]) huv
  have h₃ := mul_le_mul h₁ (h₁.trans h₂) (by positivity) ((by positivity : 0 ≤ 2 / π * u).trans h₁)
  calc
    (b - a) ^ 2 = π ^ 2 * (4 * ((2 / π * u) * (2 / π * u))) := by
      unfold u
      field_simp
      ring
    _ ≤ π ^ 2 * (4 * (sin u * cos v)) := by gcongr
    _ = _ := by
      rw [← mul_sub, sin_sub_sin]
      unfold u v
      ring
-- END READER ordered_angle

-- BEGIN READER angle_error
/-- Swapping the endpoints gives the bound for arbitrary angles in the closed interval. -/
theorem angle_error (ha : a ∈ Set.Icc 0 π) (hb : b ∈ Set.Icc 0 π) :
    (b - a) ^ 2 ≤ π ^ 2 * |2 * sin (b / 2) - 2 * sin (a / 2)| := by
  rcases le_total a b with h | h
  · exact (ordered_angle ha.1 h hb.2).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))
  · rw [sub_sq_comm, abs_sub_comm]
    exact (ordered_angle hb.1 h ha.2).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))
-- END READER angle_error

-- BEGIN READER recover_angles
/-- Derive the inverse formula and uniform angle convergence from convergence of chords. -/
theorem recover_angles {ι : Type*} {l : Filter ι} [l.NeBot]
    {θ : ι → X → ℝ} {D : X → ℝ}
    (hθ : ∀ᶠ i in l, ∀ x, θ i x ∈ Set.Icc 0 π)
    (hc : TendstoUniformly (fun i x => 2 * sin (θ i x / 2)) D l) :
    (∀ x, D x ∈ Set.Icc 0 2) ∧
    TendstoUniformly θ (fun x => 2 * arcsin (D x / 2)) l := by
  have hd : ∀ x, D x ∈ Set.Icc 0 2 := by
    intro x
    apply isClosed_Icc.mem_of_tendsto (hc.tendsto_at x)
    filter_upwards [hθ] with i hi
    obtain ⟨h₁, h₂⟩ := hi x
    exact ⟨mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith)), by linarith [sin_le_one (θ i x / 2)]⟩
  refine ⟨hd, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  have hp : 0 < π ^ 2 := by positivity
  filter_upwards [hθ, Metric.tendstoUniformly_iff.mp hc (ε ^ 2 / π ^ 2)
    (by positivity)] with i hi hu x
  obtain ⟨h₁, h₂⟩ := hd x
  have ha : 2 * arcsin (D x / 2) ∈ Set.Icc 0 π :=
    ⟨mul_nonneg (by norm_num) (arcsin_nonneg.mpr (by linarith)),
      by linarith [arcsin_le_pi_div_two (D x / 2)]⟩
  have hs := angle_error (hi x) ha
  rw [mul_div_cancel_left₀ _ two_ne_zero, sin_arcsin (by linarith) (by linarith),
    mul_div_cancel₀ _ two_ne_zero] at hs
  have ht := hu x
  rw [Real.dist_eq, lt_div_iff₀ hp, mul_comm] at ht
  rw [Real.dist_eq]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [sq_abs]; exact hs.trans_lt ht)
-- END READER recover_angles

-- BEGIN READER change_scale
/-- Reindex each comparison separately, keeping the chosen cutoff fixed. -/
theorem change_scale {c F : ℝ → X → ℝ} {D : X → ℝ} (hb : 0 < b)
    (hF : TendstoUniformly F D atTop)
    (hcmp : ∀ a : ℝ, 0 < a → a < 1 → ∀ e : ℝ, 0 < e → ∀ᶠ t in atTop,
      ∀ x, c (b ^ 2 * t) x - 2 * a - e ≤ F t x ∧ F t x ≤ c (a ^ 2 * t) x + 2 * a + e) :
    TendstoUniformly c D atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  let a := min (ε / 8) (1 / 2)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsmall : a ≤ ε / 8 := min_le_left _ _
  have h := (hcmp a ha ha' (ε / 4) (by positivity)).and
    (Metric.tendstoUniformly_iff.mp hF (ε / 4) (by positivity))
  have h1 : Tendsto (fun t : ℝ => t / a ^ 2) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have h2 : Tendsto (fun t : ℝ => t / b ^ 2) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  filter_upwards [h1.eventually h, h2.eventually h] with t ht ht' x
  have hl := (ht.1 x).2
  have hu := (ht'.1 x).1
  rw [mul_div_cancel₀ _ (by positivity : a ^ 2 ≠ 0)] at hl
  rw [mul_div_cancel₀ _ (by positivity : b ^ 2 ≠ 0)] at hu
  have h3 := ht.2 x
  have h4 := ht'.2 x
  rw [Real.dist_eq, abs_lt] at h3 h4 ⊢
  constructor <;> linarith
-- END READER change_scale

-- BEGIN READER angular_limit
/-- Neither family of angles in the comparison is assumed to converge. -/
theorem angular_limit {θ F : ℝ → X → ℝ} {D : X → ℝ} (hb : 0 < b)
    (hθ : ∀ᶠ t in atTop, ∀ x, θ t x ∈ Set.Icc 0 π)
    (hF : TendstoUniformly F D atTop)
    (hcmp : ∀ a : ℝ, 0 < a → a < 1 → ∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, ∀ x,
      2 * sin (θ (b ^ 2 * t) x / 2) - 2 * a - e ≤ F t x ∧
      F t x ≤ 2 * sin (θ (a ^ 2 * t) x / 2) + 2 * a + e) :
    (∀ x, D x ∈ Set.Icc 0 2) ∧
    TendstoUniformly θ (fun x => 2 * arcsin (D x / 2)) atTop :=
  recover_angles hθ (change_scale hb hF hcmp)
-- END READER angular_limit

end RicciFlow.ConeAngle

/-!
# Angular distances from a family of rescaled metrics

The hypotheses are distance inequalities, packing bounds and comparison
on annuli. The real scale parameter can be held fixed below a starting scale.
-/

set_option autoImplicit false

open Filter Topology Real

namespace RicciFlow.ConeAngle

variable {M X : Type*} {d : ℝ → M → M → ℝ} {p : X → M × M} {b : ℝ}

-- BEGIN READER transfer
/-- Move the two endpoints, allowing an error tending uniformly to zero. -/
theorem transfer {D : M × M → ℝ} {F : ℝ → X → ℝ}
    (hd : TendstoUniformly (fun t (z : M × M) => d t z.1 z.2) D atTop)
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x,
      |F t x - d t (p x).1 (p x).2| < ε) :
    TendstoUniformly F (fun x => D (p x)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hd _ (half_pos hε),
    herr _ (half_pos hε)] with t ht he x
  have h := ht (p x)
  rw [Real.dist_eq, abs_lt] at h ⊢
  have h' := abs_lt.mp (he x)
  constructor <;> linarith
-- END READER transfer

-- BEGIN READER angle_of_packing
/-- Uniform convergence from packing and geometric comparisons alone.
Neither the ambient limit nor the limiting angle is an input. -/
theorem angle_of_packing {θ F : ℝ → X → ℝ}
    (hrefl : ∀ t x, d t x x = 0) (hsym : ∀ t x y, d t x y = d t y x)
    (htri : ∀ t x y z, d t x z ≤ d t x y + d t y z)
    {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ x y, Monotone fun t => d t x y - e t)
    (hbdd : ∀ x y, BddAbove (Set.range fun t => d t x y - e t))
    (hpack : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ᶠ t in atTop, ∀ s : Finset M,
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ d t x y) → s.card ≤ N)
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x,
      |F t x - d t (p x).1 (p x).2| < ε)
    (hb : 0 < b) (hθ : ∀ᶠ t in atTop, ∀ x, θ t x ∈ Set.Icc 0 π)
    (hcmp : ∀ a : ℝ, 0 < a → a < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x,
      2 * sin (θ (b ^ 2 * t) x / 2) - 2 * a - ε ≤ F t x ∧
      F t x ≤ 2 * sin (θ (a ^ 2 * t) x / 2) + 2 * a + ε) :
    TendstoUniformly θ (fun x =>
      2 * arcsin ((⨆ t, d t (p x).1 (p x).2 - e t) / 2)) atTop := by
  have hd := DistanceLimit.monotone_uniform hrefl hsym htri he hm hbdd hpack
  exact (angular_limit hb hθ (transfer hd herr) hcmp).2
-- END READER angle_of_packing

-- BEGIN READER two_radii
/-- After the angles converge, the same comparisons determine distances at arbitrary radii. -/
theorem two_radii {r s A δ D : ℝ} {θ F : ℝ → ℝ} (hA : 0 < A) (hb : 0 < b)
    (hθ : Tendsto θ atTop (𝓝 δ)) (hF : Tendsto F atTop (𝓝 D))
    (hcmp : ∀ a : ℝ, 0 < a → a < A → ∀ e : ℝ, 0 < e → ∀ᶠ t in atTop,
      √(r ^ 2 + s ^ 2 - 2 * r * s * cos (θ (b ^ 2 * t))) - 2 * a - e ≤ F t ∧
      F t ≤ √(r ^ 2 + s ^ 2 - 2 * r * s * cos (θ (a ^ 2 * t))) + 2 * a + e) :
    D = √(r ^ 2 + s ^ 2 - 2 * r * s * cos δ) := by
  let C := fun u => √(r ^ 2 + s ^ 2 - 2 * r * s * cos u)
  have hc (k : ℝ) (hk : 0 < k) :
      Tendsto (fun t => C (θ (k ^ 2 * t))) atTop (𝓝 (C δ)) := by
    have ht : Tendsto (fun t : ℝ => k ^ 2 * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have hcont : Continuous C := by unfold C; fun_prop
    exact (hcont.tendsto δ).comp (hθ.comp ht)
  change D = C δ
  by_contra h
  let a := min (A / 2) (|D - C δ| / 4)
  have hd := abs_pos.mpr (sub_ne_zero.mpr h)
  have ha : 0 < a := lt_min (half_pos hA) (by positivity)
  have hs : a ≤ |D - C δ| / 4 := min_le_right _ _
  have hcmp' := hcmp a ha ((min_le_left _ _).trans_lt (half_lt_self hA)) a ha
  have hlo := le_of_tendsto_of_tendsto (((hc b hb).sub_const (2 * a)).sub_const a) hF
    (hcmp'.mono fun _ h' => h'.1)
  have hhi := le_of_tendsto_of_tendsto hF (((hc a ha).add_const (2 * a)).add_const a)
    (hcmp'.mono fun _ h' => h'.2)
  have hle : |D - C δ| ≤ 3 * a := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith
-- END READER two_radii

end RicciFlow.ConeAngle
