/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact

/-! # Why projection leaves no holes: the elementary steps

DG Stacks, Geometric Measure Theory, Chapter 12 §17, `no-holes.html` ("Why projection leaves no
holes", the theorem "A graph over a full disk"). On a small compact piece `K` of the support
`S`, orthogonal projection `P` onto the base plane `L` is one-to-one, and its image contains the
disk `D_ρ(L)`; the inverse `F` is `2`-Lipschitz. This file proves the elementary steps of that
argument. It does not prove the theorem itself: the chord and angle estimates, the existence of
secants `x_i = x + t_i v + e_i ∈ S`, and the conclusion `D_ρ(L) ⊂ P(K)` are not proved here.

Throughout, `E` is a real normed space, `P : E →L[ℝ] E` is a continuous linear map (on the page,
orthogonal projection onto `L`), and `Q = I - P`, so `Q c = c - P c`. The chord hypothesis with
constant `ε` (on the page `ε = C D`) says `‖Q (z - x)‖ ≤ ε ‖z - x‖` for all `x, z ∈ K`.

* `#one`. If `ε ≤ 1/2` and `‖c - P c‖ ≤ ε ‖c‖` then `‖c‖ ≤ 2 ‖P c‖`, because
  `‖c‖ ≤ ‖P c‖ + ‖c - P c‖ ≤ ‖P c‖ + ‖c‖ / 2` (`norm_le_two_mul_norm_map`). Applied to chords:
  `‖z - x‖ ≤ 2 ‖P z - P x‖` on `K` and `P` is injective on `K`
  (`norm_sub_le_two_mul_norm_map_sub`, `injOn_of_chord_bound`).
* `#theorem` and `#one` (inverse) and `#graph` (graph function). If `F` maps a set `D` into `K`
  with `P (F w) = w`, then `F` is `2`-Lipschitz on `D` (`inverse_lipschitz`), and
  `u w = Q (F w)` satisfies `‖u w' - u w‖ ≤ ε ‖F w' - F w‖ ≤ 2 ε ‖w' - w‖` when `0 ≤ ε ≤ 1/2`
  (`graph_lipschitz`).
* `#nearest`. A compact nonempty set `A` not containing `y` has a nearest point `w` to `y`, at
  positive distance (`exists_nearest_point`). If `0 ∈ A` then `‖w - y‖ ≤ ‖y‖` and
  `‖w‖ ≤ 2 ‖y‖` (`nearest_margin`). With `A = P(K)`, `w = P x`, `0 ∈ K` and the chord bound:
  `‖P x‖ ≤ 2 ‖y‖` and `‖x‖ ≤ 4 ‖y‖` (`nearest_lift_margin`).
* `#enter`. Put `d = ‖w - y‖`. If `t ≤ 1` and `‖e‖ ≤ t d / 2` then
  `‖w + t (y - w) + e - y‖ ≤ (1 - t) d + t d / 2` (`norm_secant_sub_le`); if moreover `d > 0`
  and `t > 0` this is `< d` (`norm_secant_sub_lt`). For the secant point itself: if `P v = y - P x`,
  `d = ‖P x - y‖ > 0`, `0 < t ≤ 1` and `‖P e‖ ≤ t d / 2`, then `‖P (x + t v + e) - y‖ < d`
  (`norm_map_secant_sub_lt`). The hypothesis is on the projected error `P e`; the page gets it
  from `‖P e‖ ≤ ‖e‖`, which holds for an orthogonal projection (not proved here).
* `#picture`. In the picture `w = (0, 0)`, `y = (1, 0)`, `q_t = (t, t^{3/2})`, the squared
  distance `(1 - t)² + t³` satisfies `(1 - t)² + t³ - 1 = -t (1 - t) (2 + t)`
  (`empty_disk_identity`), so it is `< 1` for `0 < t < 1` (`empty_disk_lt_one`). The tangential
  choice `q_t = (0, t)` has squared distance `(0 - 1)² + t² > 1` for `t ≠ 0`
  (`tangential_gt_one`). At `t = 1/4` the distance shown by the widget in the figure
  `#empty-disk` is `√((3/4)² + (1/4)³) = √(37/64)`, which lies strictly between `0.7603` and
  `0.7604` (`widget_distance`). Only these scalar identities are proved; the plane geometry is not.
* `#graph`, the rim example. For `ρ > 0`, `ρ < √(ρ² + ρ⁴)` (`rim_lt_sqrt`), and some `w` with
  `|w| < ρ` has `ρ < √(w² + w⁴)` (`exists_rim_point`): the graph point `(w, w²)` over the open
  disk of radius `ρ` lies outside the ambient ball of radius `ρ`, as `√(w² + w⁴) = |(w, w²)|`
  (that identification of the Euclidean norm is not proved here).
-/

namespace RicciFlow.MeasureTheory.NoHolesProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Inverse bound for one vector.** Let `P` be a linear map and `Q c = c - P c`. If the
`Q`-part of `c` is small, `‖c - P c‖ ≤ ε ‖c‖` with `ε ≤ 1/2`, then `‖c‖ ≤ 2 ‖P c‖`.
Proof: `‖c‖ ≤ ‖P c‖ + ‖c - P c‖ ≤ ‖P c‖ + ε ‖c‖ ≤ ‖P c‖ + ‖c‖ / 2`; the hypothesis `ε ≤ 1/2`
bounds the last term. No sign condition on `ε` is needed. -/
theorem norm_le_two_mul_norm_map (P : E →L[ℝ] E) (ε : ℝ) (c : E) (hε : ε ≤ 1 / 2)
    (hc : ‖c - P c‖ ≤ ε * ‖c‖) : ‖c‖ ≤ 2 * ‖P c‖ := by
  have h1 : ‖c‖ ≤ ‖P c‖ + ‖c - P c‖ := by
    calc ‖c‖ = ‖P c + (c - P c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P c‖ + ‖c - P c‖ := norm_add_le _ _
  have h2 : ε * ‖c‖ ≤ 1 / 2 * ‖c‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg c)
  linarith

/-- **Chords are at most twice their projections.** If every chord `z - x` of `K` has
`‖Q (z - x)‖ ≤ ε ‖z - x‖`, where `Q c = c - P c` and `ε ≤ 1/2`, then
`‖z - x‖ ≤ 2 ‖P z - P x‖` for `x, z ∈ K` (`norm_le_two_mul_norm_map` applied to `c = z - x`,
and `P (z - x) = P z - P x` by linearity). -/
theorem norm_sub_le_two_mul_norm_map_sub (P : E →L[ℝ] E) (ε : ℝ) (K : Set E) (hε : ε ≤ 1 / 2)
    (hK : ∀ x ∈ K, ∀ z ∈ K, ‖(z - x) - P (z - x)‖ ≤ ε * ‖z - x‖) :
    ∀ x ∈ K, ∀ z ∈ K, ‖z - x‖ ≤ 2 * ‖P z - P x‖ := by
  intro x hx z hz
  rw [← map_sub]
  exact norm_le_two_mul_norm_map P ε (z - x) hε (hK x hx z hz)

/-- **Projection is one-to-one on `K`.** Under the chord bound `‖Q (z - x)‖ ≤ ε ‖z - x‖` on `K`
with `ε ≤ 1/2` (`Q c = c - P c`), `P x = P z` forces `‖z - x‖ ≤ 2 ‖P z - P x‖ = 0`. -/
theorem injOn_of_chord_bound (P : E →L[ℝ] E) (ε : ℝ) (K : Set E) (hε : ε ≤ 1 / 2)
    (hK : ∀ x ∈ K, ∀ z ∈ K, ‖(z - x) - P (z - x)‖ ≤ ε * ‖z - x‖) : Set.InjOn P K := by
  intro x hx z hz hxz
  have h := norm_sub_le_two_mul_norm_map_sub P ε K hε hK x hx z hz
  rw [hxz, sub_self, norm_zero, mul_zero] at h
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm

/-- **The inverse is `2`-Lipschitz.** Suppose the chord bound `‖Q (z - x)‖ ≤ ε ‖z - x‖` on `K`
with `ε ≤ 1/2`, and that `F` maps `D` into `K` with `P (F w) = w` (on the page, `F (w)` is the
point of `K` above `w ∈ D_ρ(L)`). Then `‖F w' - F w‖ ≤ 2 ‖w' - w‖` on `D`: apply the chord
inverse bound to `F w, F w' ∈ K` and use `P (F w') - P (F w) = w' - w`. -/
theorem inverse_lipschitz (P : E →L[ℝ] E) (ε : ℝ) (K D : Set E) (F : E → E) (hε : ε ≤ 1 / 2)
    (hK : ∀ x ∈ K, ∀ z ∈ K, ‖(z - x) - P (z - x)‖ ≤ ε * ‖z - x‖)
    (hFK : ∀ w ∈ D, F w ∈ K) (hPF : ∀ w ∈ D, P (F w) = w) :
    ∀ w ∈ D, ∀ w' ∈ D, ‖F w' - F w‖ ≤ 2 * ‖w' - w‖ := by
  intro w hw w' hw'
  have h := norm_sub_le_two_mul_norm_map_sub P ε K hε hK (F w) (hFK w hw) (F w') (hFK w' hw')
  rwa [hPF w hw, hPF w' hw'] at h

/-- **The graph function is `2 ε`-Lipschitz.** With the hypotheses of `inverse_lipschitz` and
`0 ≤ ε`, the vertical part `u w = Q (F w) = F w - P (F w)` satisfies
`‖u w' - u w‖ ≤ ε ‖F w' - F w‖` (the chord bound at `F w, F w' ∈ K`, since
`u w' - u w = Q (F w' - F w)`) and `ε ‖F w' - F w‖ ≤ 2 ε ‖w' - w‖` (the inverse bound, using
`0 ≤ ε`). On the page `ε = C D`. -/
theorem graph_lipschitz (P : E →L[ℝ] E) (ε : ℝ) (K D : Set E) (F : E → E) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (hK : ∀ x ∈ K, ∀ z ∈ K, ‖(z - x) - P (z - x)‖ ≤ ε * ‖z - x‖)
    (hFK : ∀ w ∈ D, F w ∈ K) (hPF : ∀ w ∈ D, P (F w) = w) :
    ∀ w ∈ D, ∀ w' ∈ D,
      ‖(F w' - P (F w')) - (F w - P (F w))‖ ≤ ε * ‖F w' - F w‖ ∧
        ε * ‖F w' - F w‖ ≤ 2 * ε * ‖w' - w‖ := by
  intro w hw w' hw'
  refine ⟨?_, ?_⟩
  · have h := hK (F w) (hFK w hw) (F w') (hFK w' hw')
    rw [map_sub] at h
    calc ‖(F w' - P (F w')) - (F w - P (F w))‖
        = ‖(F w' - F w) - (P (F w') - P (F w))‖ := by congr 1; abel
      _ ≤ ε * ‖F w' - F w‖ := h
  · have h := inverse_lipschitz P ε K D F hε hK hFK hPF w hw w' hw'
    calc ε * ‖F w' - F w‖ ≤ ε * (2 * ‖w' - w‖) := mul_le_mul_of_nonneg_left h hε0
      _ = 2 * ε * ‖w' - w‖ := by ring

/-- **A nearest point of a compact set.** If `A` is compact and nonempty and `y ∉ A`, some
`w ∈ A` minimizes the distance `‖a - y‖` over `a ∈ A`, and that minimum is positive because
`w ≠ y`. Compactness gives the minimum (`IsCompact.exists_isMinOn` for the continuous function
`a ↦ ‖a - y‖`); `y ∉ A` gives positivity. -/
theorem exists_nearest_point {E : Type*} [NormedAddCommGroup E] (A : Set E) (y : E)
    (hA : IsCompact A) (hne : A.Nonempty) (hy : y ∉ A) :
    ∃ w ∈ A, (∀ a ∈ A, ‖w - y‖ ≤ ‖a - y‖) ∧ 0 < ‖w - y‖ := by
  obtain ⟨w, hw, hmin⟩ :=
    hA.exists_isMinOn hne (continuous_id.sub continuous_const).norm.continuousOn
  refine ⟨w, hw, fun a ha => isMinOn_iff.mp hmin a ha, norm_pos_iff.mpr ?_⟩
  intro h
  exact hy (sub_eq_zero.mp h ▸ hw)

/-- **The margin of a nearest point.** If `w` is at least as close to `y` as every point of `A`
and `0 ∈ A`, then `d = ‖w - y‖ ≤ ‖0 - y‖ = ‖y‖`, hence `‖w‖ ≤ d + ‖y‖ ≤ 2 ‖y‖`. Membership
`w ∈ A` is not needed. -/
theorem nearest_margin {E : Type*} [NormedAddCommGroup E] (A : Set E) (w y : E)
    (h0 : (0 : E) ∈ A) (hmin : ∀ a ∈ A, ‖w - y‖ ≤ ‖a - y‖) :
    ‖w - y‖ ≤ ‖y‖ ∧ ‖w‖ ≤ 2 * ‖y‖ := by
  have hd : ‖w - y‖ ≤ ‖y‖ := by simpa using hmin 0 h0
  refine ⟨hd, ?_⟩
  have h : ‖w‖ ≤ ‖w - y‖ + ‖y‖ := by
    calc ‖w‖ = ‖(w - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
  linarith

/-- **The margin above the base.** Suppose the chord bound on `K` with `ε ≤ 1/2`, `0 ∈ K`,
`x ∈ K`, and `P x` is a nearest point of `P(K)` to `y`. Then `‖P x‖ ≤ 2 ‖y‖`
(`nearest_margin`, since `0 = P 0 ∈ P(K)`) and `‖x‖ ≤ 2 ‖P x‖ ≤ 4 ‖y‖` (the chord inverse bound
with `z = 0`). On the page `‖y‖ < ρ`, so `‖x‖ < 4 ρ`. -/
theorem nearest_lift_margin (P : E →L[ℝ] E) (ε : ℝ) (K : Set E) (x y : E) (hε : ε ≤ 1 / 2)
    (hK : ∀ x ∈ K, ∀ z ∈ K, ‖(z - x) - P (z - x)‖ ≤ ε * ‖z - x‖)
    (h0 : (0 : E) ∈ K) (hx : x ∈ K) (hmin : ∀ z ∈ K, ‖P x - y‖ ≤ ‖P z - y‖) :
    ‖P x‖ ≤ 2 * ‖y‖ ∧ ‖x‖ ≤ 4 * ‖y‖ := by
  have hA : ∀ a ∈ P '' K, ‖P x - y‖ ≤ ‖a - y‖ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmin z hz
  have h0A : (0 : E) ∈ P '' K := ⟨0, h0, map_zero P⟩
  have hw := (nearest_margin (P '' K) (P x) y h0A hA).2
  have hx2 := norm_sub_le_two_mul_norm_map_sub P ε K hε hK 0 h0 x hx
  rw [sub_zero, map_zero, sub_zero] at hx2
  exact ⟨hw, by linarith⟩

/-- **The secant step, as an estimate.** Put `d = ‖w - y‖`. The point `w + t (y - w) + e` minus
`y` equals `(1 - t) (w - y) + e`. If `t ≤ 1` (so `|1 - t| = 1 - t`) and the error satisfies
`‖e‖ ≤ t d / 2`, its norm is at most `(1 - t) d + t d / 2`. -/
theorem norm_secant_sub_le (w y e : E) (t : ℝ) (ht1 : t ≤ 1) (he : ‖e‖ ≤ t * ‖w - y‖ / 2) :
    ‖(w + t • (y - w) + e) - y‖ ≤ (1 - t) * ‖w - y‖ + t * ‖w - y‖ / 2 := by
  have hid : (w + t • (y - w) + e) - y = (1 - t) • (w - y) + e := by
    rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
  rw [hid]
  calc ‖(1 - t) • (w - y) + e‖ ≤ ‖(1 - t) • (w - y)‖ + ‖e‖ := norm_add_le _ _
    _ = (1 - t) * ‖w - y‖ + ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    _ ≤ (1 - t) * ‖w - y‖ + t * ‖w - y‖ / 2 := by linarith

/-- **The secant step enters the empty ball.** If `d = ‖w - y‖ > 0`, `0 < t ≤ 1` and
`‖e‖ ≤ t d / 2`, then `‖w + t (y - w) + e - y‖ ≤ (1 - t) d + t d / 2 = d - t d / 2 < d`; the
strict inequality uses `t d > 0`. -/
theorem norm_secant_sub_lt (w y e : E) (t : ℝ) (hd : 0 < ‖w - y‖) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (he : ‖e‖ ≤ t * ‖w - y‖ / 2) : ‖(w + t • (y - w) + e) - y‖ < ‖w - y‖ := by
  have h := norm_secant_sub_le w y e t ht1 he
  have htd : 0 < t * ‖w - y‖ := mul_pos ht0 hd
  linarith

/-- **A projected secant point is closer to `y`.** Let `v` lift the direction `y - P x`, i.e.
`P v = y - P x`, let `d = ‖P x - y‖ > 0`, `0 < t ≤ 1`, and suppose the projected error
satisfies `‖P e‖ ≤ t d / 2`. Then `P (x + t v + e) = P x + t (y - P x) + P e` by linearity, and
`norm_secant_sub_lt` gives `‖P (x + t v + e) - y‖ < d`. -/
theorem norm_map_secant_sub_lt (P : E →L[ℝ] E) (x v e y : E) (t : ℝ) (hv : P v = y - P x)
    (hd : 0 < ‖P x - y‖) (ht0 : 0 < t) (ht1 : t ≤ 1) (he : ‖P e‖ ≤ t * ‖P x - y‖ / 2) :
    ‖P (x + t • v + e) - y‖ < ‖P x - y‖ := by
  rw [map_add, map_add, map_smul, hv]
  exact norm_secant_sub_lt (P x) y (P e) t hd ht0 ht1 he

/-- **The empty-disk model, factored.** For the trial point `q_t = (t, t^{3/2})` and `y = (1, 0)`
the squared distance is `(1 - t)² + t³`, and `(1 - t)² + t³ - 1 = -t (1 - t) (2 + t)`. -/
theorem empty_disk_identity (t : ℝ) : (1 - t) ^ 2 + t ^ 3 - 1 = -(t * (1 - t) * (2 + t)) := by
  ring

/-- **The model step enters the disk.** For `0 < t < 1` the product `t (1 - t) (2 + t)` is
positive, so `(1 - t)² + t³ < 1` by `empty_disk_identity`. -/
theorem empty_disk_lt_one (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : (1 - t) ^ 2 + t ^ 3 < 1 := by
  have hpos : 0 < t * (1 - t) * (2 + t) :=
    mul_pos (mul_pos ht0 (by linarith)) (by linarith)
  linarith [empty_disk_identity t]

/-- **The tangential direction does not enter.** For `q_t = (0, t)` and `y = (1, 0)` the squared
distance `(0 - 1)² + t² = 1 + t²` exceeds `1` whenever `t ≠ 0`. -/
theorem tangential_gt_one (t : ℝ) (ht : t ≠ 0) : 1 < (0 - 1 : ℝ) ^ 2 + t ^ 2 := by
  have h : 0 < t ^ 2 := by positivity
  nlinarith

/-- **The widget's displayed distance.** At step `t = 1/4` the distance from `q_t` to `y` is
`√((1 - 1/4)² + (1/4)³) = √(37/64)`, and `0.7603 < √(37/64) < 0.7604`, matching the displayed
value `0.7603`. -/
theorem widget_distance :
    Real.sqrt ((1 - 1 / 4 : ℝ) ^ 2 + (1 / 4) ^ 3) = Real.sqrt (37 / 64) ∧
      (0.7603 : ℝ) < Real.sqrt (37 / 64) ∧ Real.sqrt (37 / 64) < 0.7604 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The rim value.** For `ρ > 0`, `ρ < √(ρ² + ρ⁴)`, because `ρ² < ρ² + ρ⁴`. -/
theorem rim_lt_sqrt (ρ : ℝ) (hρ : 0 < ρ) : ρ < Real.sqrt (ρ ^ 2 + ρ ^ 4) := by
  rw [Real.lt_sqrt hρ.le]
  have : 0 < ρ ^ 4 := by positivity
  linarith

/-- **Points of the graph over the disk can leave the ball.** For `ρ > 0` there is `w` with
`|w| < ρ` and `ρ < √(w² + w⁴)`. Proof: `w ↦ w² + w⁴` is continuous and exceeds `ρ²` at `ρ`
(`rim_lt_sqrt`), so it exceeds `ρ²` for `w` near `ρ`; choose such `w` with `0 < w < ρ`. -/
theorem exists_rim_point (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ w : ℝ, |w| < ρ ∧ ρ < Real.sqrt (w ^ 2 + w ^ 4) := by
  have hcont : ContinuousAt (fun w : ℝ => w ^ 2 + w ^ 4) ρ := by fun_prop
  have hlt : (fun _ : ℝ => ρ ^ 2) ρ < (fun w : ℝ => w ^ 2 + w ^ 4) ρ := by
    have : 0 < ρ ^ 4 := by positivity
    simp only
    linarith
  have h1 : ∀ᶠ w in nhds ρ, ρ ^ 2 < w ^ 2 + w ^ 4 :=
    continuousAt_const.eventually_lt hcont hlt
  have h2 : ∀ᶠ w in nhds ρ, 0 < w := eventually_gt_nhds hρ
  have h3 : ∀ᶠ w in nhdsWithin ρ (Set.Iio ρ), w < ρ := self_mem_nhdsWithin
  have h12 : ∀ᶠ w in nhdsWithin ρ (Set.Iio ρ), ρ ^ 2 < w ^ 2 + w ^ 4 ∧ 0 < w :=
    nhdsWithin_le_nhds (h1.and h2)
  obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := (h12.and h3).exists
  refine ⟨w, by rwa [abs_of_pos hw2], ?_⟩
  rw [Real.lt_sqrt hρ.le]
  exact hw1

end RicciFlow.MeasureTheory.NoHolesProjection
