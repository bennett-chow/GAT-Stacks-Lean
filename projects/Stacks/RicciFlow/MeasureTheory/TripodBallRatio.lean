/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Density ratios of the balanced tripod about a point on one arm

Source: Differential Geometry Stacks Project, geometric measure theory,
`threetheorems/geometric-measure-theory/cone-equality.html` (the example read at a centre one
unit from the vertex, and the counted lengths).

**The network.** In the plane `ℝ²` take the balanced tripod: three closed half-lines from the
origin in the unit directions `u₀ = (1, 0)`, `u₁ = (-1/2, √3/2)`, `u₂ = (-1/2, -√3/2)`, which meet
at angles of `120°` and satisfy `u₀ + u₁ + u₂ = 0`. Put the centre at `p = u₀`, on the first arm
at distance one from the vertex. Parametrize each arm by arclength `t ≥ 0`, `t ↦ t uₖ`.

**Distances.** By the cosine rule with `cos 120° = -1/2`,
`|t u₀ - p|² = (t - 1)²` and `|t u₁ - p|² = |t u₂ - p|² = t² + t + 1` (`geometry`).

**Lengths in the ball `B(p, r)`.** The first arm meets the closed ball in the parameter interval
`[max 0 (1 - r), 1 + r]`, of length `2r` for `r ≤ 1` and `1 + r` for `r ≥ 1`
(`armLength_near`). A far arm meets it only when `r ≥ 1` (since `t² + t + 1 ≥ 1` for `t ≥ 0`),
in `[0, τ(r)]` with `τ(r) = (√(4r² - 3) - 1)/2` the nonnegative root
of `t² + t + 1 = r²`, zero at `r = 1` (`armLength_far`). Hence the length in the ball is
`L(r) = 2r` for `r ≤ 1` and `L(r) = r + √(4r² - 3)` for `r ≥ 1` (`ballLength_eq`).

**Ratio.** With `θ(r) = L(r)/(2r)` (a line through the centre has `θ = 1`):
`θ = 1` on `(0, 1]` and `θ(r) = (1 + √(4 - 3/r²))/2` for `r ≥ 1` (`ratio_eq`); `θ` is monotone on
`(0, ∞)`, strictly increasing on `[1, ∞)`, and tends to `3/2` (`ratio_monotone`). About the
vertex every arm contributes `r`, so the ratio there is constantly `3/2` (`ratio_vertex`). Thus
the tripod is a cone about the vertex and its ratio is constant there, but about `p` the ratio
is not constant, as the equality case of the monotonicity formula predicts for a centre about
which the network is not a cone.

**Monotonicity identity.** The tilt `|(x - p)^⊥|²` (the squared component of `x - p` normal to
the arm) is `0` on the first arm and `3/4` on each far arm, the squared distance from `p` to
their lines (`tilt_sq`). For the one-dimensional stationary network the monotonicity identity
reads `A(b) - A(s) = ∫_{B_b \ B_s} |(x - p)^⊥|² / |x - p|³` for `0 < s ≤ b`, with
`A(r) = L(r)/r`; here it is `A(b) - A(s) = 2 ∫_{τ(s)}^{τ(b)} (3/4) (t² + t + 1)^{-3/2} dt` for
`1 ≤ s, b`, and with lower limit `0` when `0 < s ≤ 1 ≤ b` (`monotonicity_identity`). The Lean
identity for `1 ≤ s, b` uses the oriented interval integral and holds in either order; it
represents the annulus integral only for `s ≤ b`. For `s = 2, b = 1` the oriented integral is
strictly negative while `B_1 \ B_2` is empty. The proof uses the antiderivative
`G(t) = (2t + 1)/√(t² + t + 1)`, whose derivative is `(3/2)(t² + t + 1)^{-3/2}`, and
`G(τ(r)) = √(4 - 3/r²)` because `2τ + 1 = √(4r² - 3)` and `τ² + τ + 1 = r²`.

Not proved here: that `armLength` agrees with one-dimensional Hausdorff measure of the arm in the
ball, the general monotonicity formula, and the stationarity of the tripod; the identity is
checked as a statement about these explicit functions.

-/

open MeasureTheory Set Filter Topology

namespace RicciFlow.MeasureTheory.TripodBallRatio

/-- The direction `u₀ = (1, 0)` of the first arm. The centre of the balls is `p = u₀`, the
point of the first arm at distance one from the vertex. -/
noncomputable def u₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- The direction `u₁ = (-1/2, √3/2)` of the second arm, at angle `120°` from `u₀`. -/
noncomputable def u₁ : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, √3 / 2]

/-- The direction `u₂ = (-1/2, -√3/2)` of the third arm, at angle `240°` from `u₀`. -/
noncomputable def u₂ : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, -(√3 / 2)]

/-- The length of the part of the ray `{t • u : t ≥ 0}` that lies in the closed ball of
radius `r` about `c`, measured in the arclength parameter `t`: the Lebesgue measure of
`{t ≥ 0 : ‖t • u - c‖ ≤ r}`. For a unit vector `u` the map `t ↦ t • u` is an isometry onto the
ray, so this is the length of the arm inside the ball (that identification with
one-dimensional Hausdorff measure is not proved here). -/
noncomputable def armLength (c u : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  (volume {t : ℝ | 0 ≤ t ∧ ‖t • u - c‖ ≤ r}).toReal

/-- The length of the tripod `ℝ≥0 u₀ ∪ ℝ≥0 u₁ ∪ ℝ≥0 u₂` inside the closed ball of radius `r`
about `c`: the sum of the three arm lengths. -/
noncomputable def ballLength (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  armLength c u₀ r + armLength c u₁ r + armLength c u₂ r

/-- The density ratio `θ(c, r) = L(c, r) / (2 r)`: the length in the ball divided by `2 r`, the
length of a diameter (the measure `ω₁ r` of a one-dimensional ball, `ω₁ = 2`). A line through
`c` has ratio `1`. -/
noncomputable def ratio (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  ballLength c r / (2 * r)

/-- The squared Euclidean norm in coordinates: `‖x‖² = x₀² + x₁²`. -/
lemma normSq_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The Euclidean inner product in coordinates: `⟪x, y⟫ = x₀ y₀ + x₁ y₁`. -/
lemma inner_two (x y : EuclideanSpace ℝ (Fin 2)) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- `(√3)² = 3`, used for the second coordinates of `u₁` and `u₂`. -/
lemma sqrt_three_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- **Geometry of the tripod about `p = u₀`.** The three directions are unit vectors with
`u₀ + u₁ + u₂ = 0` (the arms meet at `120°`, the balancing condition at the vertex). The squared
distance from `p` to the point `t uₖ` is `(t - 1)²` on the first arm and `t² + t + 1` on the
two far arms (cosine rule with `cos 120° = -1/2`). -/
theorem geometry :
    ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ u₀ + u₁ + u₂ = 0 ∧
      ∀ t : ℝ, ‖t • u₀ - u₀‖ ^ 2 = (t - 1) ^ 2 ∧ ‖t • u₁ - u₀‖ ^ 2 = t ^ 2 + t + 1 ∧
        ‖t • u₂ - u₀‖ ^ 2 = t ^ 2 + t + 1 := by
  have h3 := sqrt_three_sq
  have hn : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = 1 → ‖x‖ = 1 := fun x hx => by
    have := norm_nonneg x
    nlinarith
  refine ⟨hn _ ?_, hn _ ?_, hn _ ?_, ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · simp [normSq_two, u₀]
  · simp [normSq_two, u₁]; nlinarith
  · simp [normSq_two, u₂]; nlinarith
  · ext i; fin_cases i <;> simp [u₀, u₁, u₂]; norm_num
  · simp [normSq_two, u₀]
  · simp [normSq_two, u₀, u₁]; nlinarith
  · simp [normSq_two, u₀, u₂]; nlinarith

/-- **Tilt.** For `x = t uₖ` on an arm with unit direction `uₖ`, the squared normal component of
`x - p` is `‖x - p‖² - ⟪x - p, uₖ⟫²`. It vanishes on the first arm (`x - p` is tangent there)
and equals `3/4` on each far arm: the squared distance from `p` to the line of that arm. -/
theorem tilt_sq : ∀ t : ℝ, ‖t • u₀ - u₀‖ ^ 2 - inner ℝ (t • u₀ - u₀) u₀ ^ 2 = 0 ∧
    ‖t • u₁ - u₀‖ ^ 2 - inner ℝ (t • u₁ - u₀) u₁ ^ 2 = 3 / 4 ∧
      ‖t • u₂ - u₀‖ ^ 2 - inner ℝ (t • u₂ - u₀) u₂ ^ 2 = 3 / 4 := by
  intro t
  have h3 := sqrt_three_sq
  refine ⟨?_, ?_, ?_⟩
  · simp [normSq_two, inner_two, u₀]
  · simp [normSq_two, inner_two, u₀, u₁]; nlinarith
  · simp [normSq_two, inner_two, u₀, u₂]; nlinarith

/-- `‖x‖ ≤ r` iff `0 ≤ r` and `‖x‖² ≤ r²`; this also covers negative radii. -/
lemma norm_le_iff_sq {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    ‖x‖ ≤ r ↔ 0 ≤ r ∧ ‖x‖ ^ 2 ≤ r ^ 2 := by
  rw [← Real.sqrt_le_iff, Real.sqrt_sq (norm_nonneg x)]

/-- The length of a nonempty closed interval `[a, b]` is `b - a`. -/
lemma toReal_volume_Icc {a b : ℝ} (h : a ≤ b) : (volume (Icc a b)).toReal = b - a := by
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

/-- **The first arm.** For `r ≥ 0` the first arm meets the closed ball `B(p, r)` in the parameter
interval `[max 0 (1 - r), 1 + r]`, of length `r + min r 1`: `2r` for `r ≤ 1`, `1 + r` for
`r ≥ 1`. The hypothesis `0 ≤ r` is needed: for `r < 0` the set is empty but `r + min r 1 < 0`. -/
theorem armLength_near : ∀ (r : ℝ), 0 ≤ r → armLength u₀ u₀ r = r + min r 1 := by
  intro r hr
  have hset : {t : ℝ | 0 ≤ t ∧ ‖t • u₀ - u₀‖ ≤ r} = Icc (max 0 (1 - r)) (1 + r) := by
    ext t
    simp only [mem_ofPred_eq, mem_Icc, max_le_iff, norm_le_iff_sq, (geometry.2.2.2.2 t).1]
    constructor
    · rintro ⟨ht, -, h⟩
      refine ⟨⟨ht, ?_⟩, ?_⟩ <;> nlinarith
    · rintro ⟨⟨ht, h1⟩, h2⟩
      exact ⟨ht, hr, by nlinarith⟩
  rw [armLength, hset, toReal_volume_Icc (by rw [max_le_iff]; constructor <;> linarith)]
  rcases le_total r 1 with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

/-- A far arm, i.e. any ray whose squared distance to `p` is `t² + t + 1`, meets `B(p, r)` in
`[0, τ(r)]`, `τ(r) = (√(4r² - 3) - 1)/2`, when `r ≥ 1`, and not at all when `r < 1` (because
`t² + t + 1 ≥ 1` for `t ≥ 0`). The key step is `t ≤ τ(r) ↔ (2t + 1)² ≤ 4r² - 3` for `t ≥ 0`. -/
lemma armLength_far_of {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ t : ℝ, ‖t • u - u₀‖ ^ 2 = t ^ 2 + t + 1) (r : ℝ) :
    armLength u₀ u r = if r < 1 then 0 else (√(4 * r ^ 2 - 3) - 1) / 2 := by
  split_ifs with h
  · have hset : {t : ℝ | 0 ≤ t ∧ ‖t • u - u₀‖ ≤ r} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, norm_le_iff_sq, hu, mem_empty_iff_false, iff_false]
      rintro ⟨ht, hr, h2⟩
      nlinarith
    rw [armLength, hset, measure_empty, ENNReal.toReal_zero]
  · replace h : 1 ≤ r := not_lt.1 h
    have h43 : 0 ≤ 4 * r ^ 2 - 3 := by nlinarith
    have hw : 1 ≤ √(4 * r ^ 2 - 3) := by
      rw [Real.le_sqrt (by norm_num) h43]; nlinarith
    have hset : {t : ℝ | 0 ≤ t ∧ ‖t • u - u₀‖ ≤ r} = Icc 0 ((√(4 * r ^ 2 - 3) - 1) / 2) := by
      ext t
      simp only [mem_ofPred_eq, norm_le_iff_sq, hu, mem_Icc]
      constructor
      · rintro ⟨ht, -, h2⟩
        refine ⟨ht, ?_⟩
        have : 2 * t + 1 ≤ √(4 * r ^ 2 - 3) := by
          rw [Real.le_sqrt (by linarith) h43]; nlinarith
        linarith
      · rintro ⟨ht, h2⟩
        refine ⟨ht, by linarith, ?_⟩
        have : 2 * t + 1 ≤ √(4 * r ^ 2 - 3) := by linarith
        rw [Real.le_sqrt (by linarith) h43] at this
        nlinarith
    rw [armLength, hset, toReal_volume_Icc (by linarith), sub_zero]

/-- **The far arms.** Each far arm has length `0` in `B(p, r)` for `r < 1` and
`τ(r) = (√(4r² - 3) - 1)/2` for `r ≥ 1`; at `r = 1` both give `0`, so there is no jump. -/
theorem armLength_far :
    ∀ (r : ℝ), armLength u₀ u₁ r = (if r < 1 then 0 else (√(4 * r ^ 2 - 3) - 1) / 2) ∧
      armLength u₀ u₂ r = (if r < 1 then 0 else (√(4 * r ^ 2 - 3) - 1) / 2) := fun r =>
  ⟨armLength_far_of (fun t => (geometry.2.2.2.2 t).2.1) r,
    armLength_far_of (fun t => (geometry.2.2.2.2 t).2.2) r⟩

/-- **Length in the ball.** For `r ≥ 0`, `L(r) = 2r` if `r ≤ 1` and `L(r) = r + √(4r² - 3)` if
`r > 1` (the two formulas agree at `r = 1`). -/
theorem ballLength_eq :
    ∀ (r : ℝ), 0 ≤ r → ballLength u₀ r = if r ≤ 1 then 2 * r else r + √(4 * r ^ 2 - 3) := by
  intro r hr
  rw [ballLength, armLength_near r hr, (armLength_far r).1, (armLength_far r).2]
  rcases lt_trichotomy r 1 with h | rfl | h
  · rw [ite_eq_left h, ite_eq_left h.le, min_eq_left h.le]; ring
  · norm_num
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), min_eq_right h.le]; ring

/-- `√(4 r² - 3) = r √(4 - 3 / r²)` for `r > 0`. -/
lemma sqrt_scale {r : ℝ} (hr : 0 < r) : √(4 * r ^ 2 - 3) = r * √(4 - 3 / r ^ 2) := by
  have : 4 * r ^ 2 - 3 = r ^ 2 * (4 - 3 / r ^ 2) := by field_simp
  rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- **The ratio about `p`.** `θ(r) = 1` for `0 < r ≤ 1` (the ball sees a diameter of the first
arm) and `θ(r) = (1 + √(4 - 3/r²))/2` for `r ≥ 1`. -/
theorem ratio_eq : (∀ r ∈ Set.Ioc (0 : ℝ) 1, ratio u₀ r = 1) ∧
    ∀ (r : ℝ), 1 ≤ r → ratio u₀ r = (1 + √(4 - 3 / r ^ 2)) / 2 := by
  refine ⟨fun r ⟨h0, h1⟩ => ?_, fun r hr => ?_⟩
  · rw [ratio, ballLength_eq r h0.le, ite_eq_left h1]; field_simp
  · have h0 : 0 < r := by linarith
    rw [ratio, ballLength_eq r h0.le]
    rcases hr.eq_or_lt with rfl | h
    · norm_num
    · rw [ite_eq_right (by linarith), sqrt_scale h0]; field_simp

/-- For `r ≥ 1`, `4 - 3/r² ≥ 1`, so `√(4 - 3/r²) ≥ 1`. -/
lemma one_le_sqrt {r : ℝ} (hr : 1 ≤ r) : 1 ≤ √(4 - 3 / r ^ 2) := by
  rw [Real.le_sqrt (by norm_num) (by
    have : 3 / r ^ 2 ≤ 3 := div_le_self (by norm_num) (by nlinarith)
    linarith)]
  have : 3 / r ^ 2 ≤ 3 := div_le_self (by norm_num) (by nlinarith)
  linarith

/-- **Monotonicity of the ratio about `p`.** `θ` is nondecreasing on `(0, ∞)`, strictly
increasing on `[1, ∞)` (because `3/r²` strictly decreases), and tends to `3/2`, the constant
ratio about the vertex (`ratio_vertex`). -/
theorem ratio_monotone :
    MonotoneOn (ratio u₀) (Set.Ioi 0) ∧ StrictMonoOn (ratio u₀) (Set.Ici 1) ∧
      Filter.Tendsto (ratio u₀) Filter.atTop (nhds (3 / 2)) := by
  have hs : StrictMonoOn (ratio u₀) (Set.Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    rw [ratio_eq.2 a ha, ratio_eq.2 b hb]
    have ha0 : 0 < a := by linarith
    have hlt : 3 / b ^ 2 < 3 / a ^ 2 := by gcongr
    have : √(4 - 3 / a ^ 2) < √(4 - 3 / b ^ 2) :=
      Real.sqrt_lt_sqrt (by
        have : 3 / a ^ 2 ≤ 3 := div_le_self (by norm_num) (by nlinarith)
        linarith) (by linarith)
    linarith
  refine ⟨?_, hs, ?_⟩
  · intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    rcases le_total b 1 with hb1 | hb1
    · rw [ratio_eq.1 a ⟨ha, hab.trans hb1⟩, ratio_eq.1 b ⟨hb, hb1⟩]
    rcases le_total a 1 with ha1 | ha1
    · rw [ratio_eq.1 a ⟨ha, ha1⟩, ratio_eq.2 b hb1]
      linarith [one_le_sqrt hb1]
    · exact hs.monotoneOn ha1 hb1 hab
  · have hlim : Tendsto (fun r : ℝ => (1 + √(4 - 3 / r ^ 2)) / 2) atTop (𝓝 (3 / 2)) := by
      have h1 : Tendsto (fun r : ℝ => 3 / r ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      have h2 : Tendsto (fun r : ℝ => √(4 - 3 / r ^ 2)) atTop (𝓝 √(4 - 0)) :=
        (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub h1)
      have h4 : √(4 - 0 : ℝ) = 2 := by
        rw [sub_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4] at h2
      have := (tendsto_const_nhds (x := (1 : ℝ))).add h2 |>.div_const 2
      norm_num at this ⊢
      exact this
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact (ratio_eq.2 r hr).symm

/-- The ray in a unit direction `u` meets the closed ball of radius `r ≥ 0` about the vertex in
the parameter interval `[0, r]`, of length `r`. -/
lemma armLength_vertex {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    armLength 0 u r = r := by
  have hset : {t : ℝ | 0 ≤ t ∧ ‖t • u - 0‖ ≤ r} = Icc 0 r := by
    ext t
    simp only [mem_ofPred_eq, sub_zero, norm_smul, hu, mul_one, Real.norm_eq_abs, mem_Icc]
    constructor
    · rintro ⟨ht, h⟩; exact ⟨ht, by rwa [abs_of_nonneg ht] at h⟩
    · rintro ⟨ht, h⟩; exact ⟨ht, by rwa [abs_of_nonneg ht]⟩
  rw [armLength, hset, toReal_volume_Icc hr, sub_zero]

/-- **The ratio about the vertex** is `3r/(2r) = 3/2` for every `r > 0`: the tripod is a cone
about its vertex. -/
theorem ratio_vertex : ∀ (r : ℝ), 0 < r → ratio 0 r = 3 / 2 := by
  intro r hr
  obtain ⟨h0, h1, h2, -⟩ := geometry
  rw [ratio, ballLength, armLength_vertex h0 hr.le, armLength_vertex h1 hr.le,
    armLength_vertex h2 hr.le]
  field_simp
  ring

/-- `t² + t + 1 = (t + 1/2)² + 3/4 > 0`. -/
lemma q_pos (t : ℝ) : 0 < t ^ 2 + t + 1 := by nlinarith [sq_nonneg (t + 1 / 2)]

/-- `q^{3/2} = q √q` for `q > 0`. -/
lemma rpow_three_halves {q : ℝ} (hq : 0 < q) : q ^ (3 / 2 : ℝ) = q * √q := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- The antiderivative `G(t) = (2t + 1)/√(t² + t + 1)` has derivative
`2 q^{-1/2} - (2t + 1)² q^{-3/2}/2 = (3/2) q^{-3/2}`, `q = t² + t + 1`, since
`4q - (2t + 1)² = 3`. -/
lemma hasDerivAt_G (t : ℝ) :
    HasDerivAt (fun t : ℝ => (2 * t + 1) / √(t ^ 2 + t + 1))
      (3 / 2 / (t ^ 2 + t + 1) ^ (3 / 2 : ℝ)) t := by
  have hq := q_pos t
  have hs : 0 < √(t ^ 2 + t + 1) := Real.sqrt_pos.2 hq
  have hss : √(t ^ 2 + t + 1) ^ 2 = t ^ 2 + t + 1 := Real.sq_sqrt hq.le
  have h1 : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + t + 1) (2 * t + 1) t := by
    simpa [mul_comm] using (((hasDerivAt_pow 2 t).add (hasDerivAt_id t)).add_const 1)
  have h3 := h2.sqrt hq.ne'
  convert h1.div h3 hs.ne' using 1
  rw [rpow_three_halves hq]
  set s := √(t ^ 2 + t + 1)
  have key : (2 * t + 1) * ((2 * t + 1) / (2 * s)) = (4 * s ^ 2 - 3) / (2 * s) := by
    rw [hss]; ring
  rw [key, ← hss]
  field_simp
  ring

/-- Twice the tilt integral over the parameter interval `[a, b]` of a far arm is
`G(b) - G(a)`, by the fundamental theorem of calculus (the integrand is continuous on `ℝ`). -/
lemma integral_tilt (a b : ℝ) :
    2 * ∫ t in a..b, 3 / 4 / (t ^ 2 + t + 1) ^ (3 / 2 : ℝ) =
      (2 * b + 1) / √(b ^ 2 + b + 1) - (2 * a + 1) / √(a ^ 2 + a + 1) := by
  have hc : Continuous fun t : ℝ => 3 / 2 / (t ^ 2 + t + 1) ^ (3 / 2 : ℝ) :=
    continuous_const.div ((by fun_prop : Continuous fun t : ℝ => t ^ 2 + t + 1).rpow_const
      fun _ => Or.inr (by norm_num)) fun t => (Real.rpow_pos_of_pos (q_pos t) _).ne'
  have hfun : (fun t : ℝ => 3 / 4 / (t ^ 2 + t + 1) ^ (3 / 2 : ℝ)) =
      fun t => (1 / 2 : ℝ) * (3 / 2 / (t ^ 2 + t + 1) ^ (3 / 2 : ℝ)) := by
    funext t; ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_G x)
      (hc.intervalIntegrable a b)]
  ring

/-- At `τ(r) = (√(4r² - 3) - 1)/2`, `2τ + 1 = √(4r² - 3)` and `τ² + τ + 1 = r²`, so
`G(τ(r)) = √(4r² - 3)/r = √(4 - 3/r²)` for `r ≥ 1`. -/
lemma G_tau {r : ℝ} (hr : 1 ≤ r) :
    (2 * ((√(4 * r ^ 2 - 3) - 1) / 2) + 1) /
        √(((√(4 * r ^ 2 - 3) - 1) / 2) ^ 2 + (√(4 * r ^ 2 - 3) - 1) / 2 + 1) =
      √(4 - 3 / r ^ 2) := by
  have h0 : 0 < r := by linarith
  have hw : √(4 * r ^ 2 - 3) ^ 2 = 4 * r ^ 2 - 3 := Real.sq_sqrt (by nlinarith)
  have hq : ((√(4 * r ^ 2 - 3) - 1) / 2) ^ 2 + (√(4 * r ^ 2 - 3) - 1) / 2 + 1 = r ^ 2 := by
    nlinarith [hw]
  rw [hq, Real.sqrt_sq h0.le, sqrt_scale h0]
  field_simp
  ring

/-- The unnormalized ratio `A(r) = L(r)/r` equals `1 + √(4 - 3/r²)` for `r ≥ 1`. -/
lemma A_eq {r : ℝ} (hr : 1 ≤ r) : ballLength u₀ r / r = 1 + √(4 - 3 / r ^ 2) := by
  have h0 : 0 < r := by linarith
  have := ratio_eq.2 r hr
  rw [ratio] at this
  field_simp at this ⊢
  linarith

/-- **The monotonicity identity on the tripod.** With `A(r) = L(r)/r` and
`τ(r) = (√(4r² - 3) - 1)/2`, for radii `s, b ≥ 1`,
`A(b) - A(s) = 2 ∫_{τ(s)}^{τ(b)} (3/4)/(t² + t + 1)^{3/2} dt`: the factor `2` counts the two far
arms, `3/4` is their tilt and `(t² + t + 1)^{3/2} = |x - p|³`; the first arm has no tilt. For
`0 < s ≤ 1 ≤ b` the same holds with lower limit `0`, since `A = 2` on `(0, 1]` and `τ(1) = 0`.
That this is an instance of the general stationary monotonicity formula is not proved here. -/
theorem monotonicity_identity :
    (∀ (s b : ℝ), 1 ≤ s → 1 ≤ b →
        ballLength u₀ b / b - ballLength u₀ s / s =
          2 * ∫ t in (√(4 * s ^ 2 - 3) - 1) / 2..(√(4 * b ^ 2 - 3) - 1) / 2,
            3 / 4 / (t ^ 2 + t + 1) ^ (3 / 2 : ℝ)) ∧
      ∀ (s b : ℝ), 0 < s → s ≤ 1 → 1 ≤ b →
        ballLength u₀ b / b - ballLength u₀ s / s =
          2 * ∫ t in (0 : ℝ)..(√(4 * b ^ 2 - 3) - 1) / 2,
            3 / 4 / (t ^ 2 + t + 1) ^ (3 / 2 : ℝ) := by
  refine ⟨fun s b hs hb => ?_, fun s b hs0 hs1 hb => ?_⟩
  · rw [integral_tilt, G_tau hs, G_tau hb, A_eq hs, A_eq hb]; ring
  · have hA : ballLength u₀ s / s = 2 := by
      have := ratio_eq.1 s ⟨hs0, hs1⟩
      rw [ratio] at this
      field_simp at this ⊢
      linarith
    rw [integral_tilt, G_tau hb, A_eq hb, hA]
    norm_num
    ring

end RicciFlow.MeasureTheory.TripodBallRatio
