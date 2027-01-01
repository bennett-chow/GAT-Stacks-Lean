/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Logarithmic comparison for the least tangential curvature

Sectional curvature units are used. The real numbers x, y, z have sum 1/2.
The geometric error from the normal direction is treated separately.
-/

namespace RicciFlow.Geometry.ShrinkerLogPinching

/-- Reaction of the normalized least entry, before estimating its sign. -/
theorem reaction_identity {x y z : ℝ} (hs : x + y + z = 1 / 2) :
    x ^ 2 + y * z - x * (1 / 4 + x ^ 2 + y ^ 2 + z ^ 2) =
      2 * ((y - x) * z ^ 2 + y ^ 2 * (z - x)) := by
  rw [show z = 1 / 2 - x - y by linarith only [hs]]
  ring

/-- The three entries are bounded below by -a. The sum of squares is largest
when two entries equal -a, including when a = 0. -/
theorem ricci_norm_bound {x y z a : ℝ} (hs : x + y + z = 1 / 2)
    (hx : -a ≤ x) (hy : -a ≤ y) (hz : -a ≤ z) :
    1 / 4 + x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 / 2 + 2 * a + 6 * a ^ 2 := by
  have px : 0 ≤ x + a := by linarith only [hx]
  have py : 0 ≤ y + a := by linarith only [hy]
  have pz : 0 ≤ z + a := by linarith only [hz]
  have he : x + a + (y + a) + (z + a) = 1 / 2 + 3 * a := by linarith only [hs]
  have hq := congrArg (fun r : ℝ ↦ r ^ 2) he
  linarith only [hq, mul_nonneg px py, mul_nonneg px pz, mul_nonneg py pz,
    congrArg (fun r : ℝ ↦ a * r) hs]

/-- A uniform sign without assuming the least entry is already small. -/
theorem reaction_bound {x y z : ℝ} (hx : x ≤ 0) (hy : x ≤ y)
    (hz : 1 / 5 - x / 2 ≤ z) :
    x ^ 2 / 20 ≤ (y - x) * z ^ 2 + y ^ 2 * (z - x) := by
  have hp : 1 / 5 ≤ z := by linarith only [hx, hz]
  have hz' : 0 ≤ z := by linarith only [hp]
  have h1 := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg z)
  have h2 := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr (hx.trans hz'))
  have h3 := mul_le_mul_of_nonneg_left hp (sq_nonneg x)
  rcases le_total (x / 2) y with h | h
  · have h4 := mul_le_mul_of_nonneg_right h (sq_nonneg z)
    have h5 := mul_le_mul_of_nonneg_right hz (mul_nonneg (neg_nonneg.mpr hx) hz')
    linarith only [h2, h3, h4, h5, mul_nonneg (neg_nonneg.mpr hx) hz']
  · have h4 : 0 ≤ -y - x / 2 := by linarith only [hx, h]
    have h5 := mul_nonneg (sub_nonneg.mpr h) h4
    have h6 := mul_le_mul_of_nonneg_right h5 hz'
    linarith only [h1, h3, h6, mul_nonneg (sq_nonneg y) (neg_nonneg.mpr hx)]

private theorem residual_nonneg {a b z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 32)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hz : 1 / 5 ≤ z) :
    0 ≤ z ^ 2 + (b - 2 * a) * (z + a) + (6 * a - 2 * b) * a ^ 2 := by
  have h : 4 * a ≤ z := by linarith only [ha', hz]
  have hz' : 0 ≤ z := by linarith only [hz]
  have h1 := mul_le_mul_of_nonneg_right h hz'
  have h2 := mul_le_mul_of_nonneg_right h ha
  linarith only [h1, h2, sq_nonneg a, mul_nonneg hb (add_nonneg hz' ha),
    mul_le_mul_of_nonneg_right hb' (sq_nonneg a), mul_nonneg ha (sq_nonneg a)]

/-- The extra factor in the reaction permits a second logarithm in the barrier. -/
theorem refined_reaction {x y z : ℝ} (hs : x + y + z = 1 / 2)
    (hx : -(1 / 32) ≤ x) (hx' : x ≤ 0) (hy : x ≤ y) (hz : 1 / 5 ≤ z) :
    x ^ 2 * (1 / 4 + x ^ 2 + y ^ 2 + z ^ 2) * (1 + 2 * (-x) / (1 + 16 * (-x))) ≤
      (y - x) * z ^ 2 + y ^ 2 * (z - x) := by
  let a := -x
  let b := y - x
  let Q := 1 / 4 + x ^ 2 + y ^ 2 + z ^ 2
  have ha : 0 ≤ a := neg_nonneg.mpr hx'
  have hu : a ≤ 1 / 32 := by dsimp [a]; linarith only [hx]
  have hb : 0 ≤ b := sub_nonneg.mpr hy
  have hb' : b ≤ 1 := by dsimp [b]; linarith only [hs, hz, hx]
  have hq : Q ≤ 1 / 2 + 2 * a + 6 * a ^ 2 :=
    ricci_norm_bound hs (by simp [a]) (by simpa [a] using hy)
      (by dsimp [a]; linarith only [hx', hz])
  have hd : 0 < 1 + 16 * a := by positivity
  have hq' : 2 * Q / (1 + 16 * a) ≤ 1 - 6 * a := by
    rw [div_le_iff₀ hd]
    linarith only [hq, mul_nonneg ha (show 0 ≤ 1 - 18 * a by linarith only [hu])]
  have hr := mul_nonneg hb (residual_nonneg ha hu hb hb' hz)
  have hi : (y - x) * z ^ 2 + y ^ 2 * (z - x) =
      x ^ 2 * Q + a ^ 3 * (1 - 6 * a) +
        b * (z ^ 2 + (b - 2 * a) * (z + a) + (6 * a - 2 * b) * a ^ 2) := by
    dsimp [a, b, Q]
    rw [show z = 1 / 2 - x - y by linarith only [hs]]
    ring
  calc
    _ = x ^ 2 * Q + a ^ 3 * (2 * Q / (1 + 16 * a)) := by
      change x ^ 2 * Q * (1 + 2 * a / (1 + 16 * a)) = _
      have hax : x ^ 2 = a ^ 2 := by simp [a]
      rw [hax]
      ring
    _ ≤ x ^ 2 * Q + a ^ 3 * (1 - 6 * a) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hq' (pow_nonneg ha 3)) _
    _ ≤ _ := by rw [hi]; exact le_add_of_nonneg_right hr

/-- Cancellation in the drift of log (f R). B is the squared norm of the
gradient of log R, C its inner product with the gradient of log f. -/
theorem log_product_drift {f R Q B C : ℝ} (hf : 0 < f) :
    2 / f - 1 - (f - R) / f ^ 2 + 2 * C + (1 - 2 * R * Q + B) =
      ((f - R) / f ^ 2 + 2 * C + B) - 2 * R * Q + 2 * R / f ^ 2 := by
  field_simp
  ring

/-- Chain rule estimate for the first denominator. G is the squared
gradient of s, l its drift and Y = R Q. -/
theorem reciprocal_drift {t G l Y : ℝ} (ht : 2 ≤ t) (hg : 0 ≤ G)
    (hl : G - 2 * Y ≤ l) :
    -l / t ^ 2 + 2 * G / t ^ 3 ≤ 2 * Y / t ^ 2 := by
  have hp : 0 < t := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl hp.le, mul_le_mul_of_nonneg_right ht hg]

/-- Chain rule for the second denominator, with p = dt/ds and q = d²t/ds².
The same estimate holds for any slope and concavity meeting these bounds. -/
theorem shifted_drift {t G l Y p q : ℝ} (ht : 4 ≤ t) (hg : 0 ≤ G)
    (hl : G - 2 * Y ≤ l) (hp : 0 ≤ p) (hu : p ≤ 5 / 4) (hq : -p / 4 ≤ q) :
    -(p / (2 * t ^ 2)) * l + (p ^ 2 / t ^ 3 - q / (2 * t ^ 2)) * G ≤ p * Y / t ^ 2 := by
  have ht' : 0 < t := by linarith
  have h : 2 * p ^ 2 ≤ t * (p + q) := by
    have hpq : 0 ≤ p + q := by linarith only [hp, hq]
    linarith only [hp, hq, mul_le_mul_of_nonneg_left hu hp, mul_le_mul_of_nonneg_right ht hpq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hg,
    mul_le_mul_of_nonneg_right hl (mul_nonneg hp ht'.le)]

/-- The slope prescribed by s = t - log (t + 10) + H fits the gain in
the reaction even after the allowance of one extra unit in t. -/
theorem reaction_slope {t a : ℝ} (ht : 4 ≤ t) (ha : 1 / (2 * (t + 1)) ≤ a) :
    1 + 1 / (t + 9) ≤ 1 + 2 * a / (1 + 16 * a) := by
  have ht' : 0 < t := by linarith
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h := (div_le_iff₀ (by positivity : 0 < 2 * (t + 1))).mp ha
  field_simp
  linarith only [h]

/-- Negative minima on possibly nonsmooth exterior sets. The penalty g
need only have compact sublevels relative to the exterior. In the application
g = log f, and U is cut out by the starting values of f and log (f R). -/
theorem exterior_minimum {X : Type*} [TopologicalSpace X] {U : Set X}
    {g u : X → ℝ} {K : ℝ}
    (cg : ContinuousOn g U) (cu : ContinuousOn u U)
    (proper : ∀ b : ℝ, IsCompact (U ∩ {p | g p ≤ b}))
    (lower : ∀ p ∈ U, -K ≤ u p) (pos : ∀ p ∈ U, 0 < g p)
    (boundary : ∀ p ∈ U, u p < 0 → p ∈ interior U)
    {p : X} (hp : p ∈ U) (hu : u p < 0) :
    ∃ (ε : ℝ) (q : X), 0 < ε ∧ q ∈ interior U ∧ u q + ε * g q < 0 ∧
      IsLocalMin (fun r => u r + ε * g r) q := by
  have gp := pos p hp
  let ε := -u p / (2 * g p)
  have he : 0 < ε := div_pos (neg_pos.mpr hu) (by positivity)
  let v := fun r => u r + ε * g r
  have vp : v p < 0 := by
    dsimp [v, ε]
    field_simp
    linarith
  have inside (r : X) (hr : r ∈ U) (hv : v r < 0) : g r < K / ε := by
    rw [lt_div_iff₀ he]
    dsimp [v] at hv
    linarith only [hv, lower r hr]
  let S := U ∩ {r | g r ≤ K / ε}
  have mem : p ∈ S := ⟨hp, (inside p hp vp).le⟩
  have cv : ContinuousOn v S :=
    (cu.add (continuousOn_const.mul cg)).mono Set.inter_subset_left
  obtain ⟨q, hq, bottom⟩ := (proper (K / ε)).exists_isMinOn ⟨p, mem⟩ cv
  have vq : v q < 0 := (bottom mem).trans_lt vp
  have uq : u q < 0 := by
    dsimp [v] at vq
    linarith only [vq, mul_pos he (pos q hq.1)]
  have hint := boundary q hq.1 uq
  have nbh := mem_interior_iff_mem_nhds.mp hint
  have cont := (cg q hq.1).continuousAt nbh
  refine ⟨ε, q, he, hint, vq, bottom.isLocalMin ?_⟩
  exact Filter.inter_mem nbh (cont.eventually (ge_mem_nhds (inside q hq.1 vq)))

/-- At a violation of the first bound, the reaction plus the drift of
the comparison term is strictly below the available drift d/4. -/
theorem first_contact {A R Q x s d G l : ℝ} (hA : 1 ≤ A) (hq : 40 * Q ≤ A)
    (hr : 0 ≤ R) (hs : 2 ≤ s) (hd : 0 < d) (hu : d ≤ 1 / (2 * s))
    (hg : 0 ≤ G) (hl : G - 2 * (R * Q) ≤ l) (hx : x + A / s - d < 0) :
    -(R * x ^ 2) / 5 + d / 8 + A * (-l / s ^ 2 + 2 * G / s ^ 3) < d / 4 := by
  have sp : 0 < s := by linarith only [hs]
  have ap : 0 ≤ A := by linarith only [hA]
  have hx' : x * s < -(A / 2) := by
    have h := mul_lt_mul_of_pos_right hx sp
    rw [sub_mul, add_mul, div_mul_cancel₀ _ sp.ne'] at h
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * s)).mp hu
    linarith only [h, h', hA]
  have sq : A ^ 2 ≤ 4 * x ^ 2 * s ^ 2 := by
    have h := mul_nonneg (show 0 ≤ -(x * s) - A / 2 by linarith only [hx'])
      (show 0 ≤ -(x * s) + A / 2 by linarith only [hx', ap])
    linarith only [h]
  have c : A * (2 * (R * Q) / s ^ 2) ≤ R * x ^ 2 / 5 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg hr ap),
      mul_le_mul_of_nonneg_left sq hr]
  linarith only [hd, c, mul_le_mul_of_nonneg_left (reciprocal_drift hs hg hl) ap]

/-- The second contact inequality. The drift term is written out using
the first and second derivatives of t as a function of s. Here Y = R Q. -/
theorem second_contact {Y x t d G l p q : ℝ}
    (ht : 4 ≤ t) (hy : 0 ≤ Y) (hc : 60 * Y ≤ t)
    (hd : 0 < d) (hu : d ≤ 1 / (2 * t * (t + 1)))
    (hg : 0 ≤ G) (hl : G - 2 * Y ≤ l)
    (hp : p = 1 + 1 / (t + 9)) (hq : q = -p / (t + 9) ^ 2)
    (hx : x + 1 / (2 * t) - d < 0) :
    -4 * Y * x ^ 2 * (1 + 2 * (-x) / (1 + 16 * (-x))) + d / 12 +
      (-(p / (2 * t ^ 2)) * l + (p ^ 2 / t ^ 3 - q / (2 * t ^ 2)) * G) < d / 4 := by
  have tp : 0 < t := by linarith only [ht]
  have pp : 0 < p := by rw [hp]; positivity
  have pu : p ≤ 5 / 4 := by
    rw [hp]
    field_simp
    linarith only [ht]
  have qu : -p / 4 ≤ q := by
    rw [hq]
    field_simp
    linarith only [ht, sq_nonneg t]
  have near : 1 / (2 * (t + 1)) ≤ -x := by
    have h : 1 / (2 * t) - 1 / (2 * t * (t + 1)) = 1 / (2 * (t + 1)) := by
      field_simp
      ring
    linarith only [h, hu, hx]
  have slope := reaction_slope ht near
  rw [← hp] at slope
  have sq : 1 / (4 * t ^ 2) - d / t ≤ x ^ 2 := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * t)).mp
      (show 1 / (2 * t) < d - x by linarith only [hx])
    field_simp
    linarith only [h, sq_nonneg (2 * t * x + 1)]
  have cmp : -4 * Y * x ^ 2 * p + p * Y / t ^ 2 ≤ 4 * p * Y * d / t := by
    have h := mul_le_mul_of_nonneg_left sq (mul_nonneg pp.le hy)
    field_simp at h ⊢
    linarith only [h]
  have cost : 4 * p * Y * d / t ≤ d / 12 := by
    field_simp
    linarith only [hc, mul_le_mul_of_nonneg_right pu hy]
  linarith only [hd, cmp, cost, shifted_drift ht hg hl pp.le pu qu,
    mul_le_mul_of_nonneg_left slope (mul_nonneg hy (sq_nonneg x))]

/-- Local drift data for test functions. The relation is allowed to hold
only for functions smooth near the test point. No derivative of a nonsmooth
least eigenvalue is required. -/
structure DriftTest (X : Type*) [TopologicalSpace X] where
  has : X → (X → ℝ) → ℝ → Prop
  add {r : X} {v w : X → ℝ} {a b : ℝ} :
    has r v a → has r w b → has r (fun y => v y + w y) (a + b)
  scale {r : X} {v : X → ℝ} {a : ℝ} (c : ℝ) :
    has r v a → has r (fun y => c * v y) (c * a)
  minimum {r : X} {v : X → ℝ} {a : ℝ} :
    has r v a → IsLocalMin v r → 0 ≤ a

/-- Common exterior hypotheses. The target is x + b - d ≥ 0.
In the application g = log f and d = f^(-1/3). -/
structure Exterior {X : Type*} [TopologicalSpace X] (L : DriftTest X)
    (U : Set X) (g x b d : X → ℝ) : Prop where
  continuous : ContinuousOn (fun r => x r + b r - d r) U
  penalty : ContinuousOn g U
  proper : ∀ c : ℝ, IsCompact (U ∩ {r | g r ≤ c})
  lower : ∃ K : ℝ, ∀ r ∈ U, -K ≤ x r + b r - d r
  pos : ∀ r ∈ U, 0 < g r
  boundary : ∀ r ∈ U, x r + b r - d r < 0 → r ∈ interior U
  drift : ∀ r ∈ interior U, ∃ j k : ℝ,
    L.has r g j ∧ L.has r d k ∧ j ≤ 0 ∧ d r / 4 ≤ k

/-- At every failure, a smooth upper test for x has a reaction which,
combined with the drift of b, costs less than d/4. This suffices globally. -/
theorem exterior_comparison {X : Type*} [TopologicalSpace X] {L : DriftTest X}
    {U : Set X} {g x b d : X → ℝ} (ext : Exterior L U g x b d)
    (tests : ∀ r ∈ interior U, x r + b r - d r < 0 →
      ∃ (v : X → ℝ) (a c : ℝ), v r = x r ∧ (∀ᶠ y in nhds r, x y ≤ v y) ∧
        L.has r v a ∧ L.has r b c ∧ a + c < d r / 4) :
    ∀ r ∈ U, -b r + d r ≤ x r := by
  intro p hp
  by_contra! bad
  obtain ⟨_, bound⟩ := ext.lower
  obtain ⟨ε, r, he, hr, hv, hmin⟩ := exterior_minimum ext.penalty ext.continuous
    ext.proper bound ext.pos ext.boundary hp (by linarith only [bad])
  have neg : x r + b r - d r < 0 := by
    linarith only [hv, mul_pos he (ext.pos r (interior_subset hr))]
  obtain ⟨v, a, c, eq, up, va, bc, cost⟩ := tests r hr neg
  obtain ⟨j, k, gj, dk, hj, hk⟩ := ext.drift r hr
  have support : IsLocalMin (fun y => v y + b y - d y + ε * g y) r := by
    exact Filter.Eventually.mono (Filter.Eventually.and hmin up) fun y h => by
      dsimp at h ⊢
      linarith only [h.1, h.2, eq]
  have calcTest := L.add (L.add (L.add va bc) (L.scale (-1) dk)) (L.scale ε gj)
  have valid := L.minimum calcTest (by simpa only [neg_one_mul, ← sub_eq_add_neg] using support)
  linarith only [valid, cost, hk, mul_nonpos_of_nonneg_of_nonpos he.le hj]

/-- First logarithmic comparison from the local reaction and chain rule.
The shift and asymptotics of the exterior are not required in this step. -/
theorem logarithmic_comparison {X : Type*} [TopologicalSpace X] {L : DriftTest X}
    {U : Set X} {g x s d : X → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (ext : Exterior L U g x (fun r => A / s r) d)
    (size : ∀ r ∈ interior U, 2 ≤ s r ∧ 0 < d r ∧ d r ≤ 1 / (2 * s r))
    (tests : ∀ r ∈ interior U, x r < 0 →
      ∃ (v : X → ℝ) (a R Q G l : ℝ),
        v r = x r ∧ (∀ᶠ y in nhds r, x y ≤ v y) ∧ L.has r v a ∧
        0 ≤ R ∧ 40 * Q ≤ A ∧ 0 ≤ G ∧ G - 2 * (R * Q) ≤ l ∧
        a ≤ -(R * x r ^ 2) / 5 + d r / 8 ∧
        L.has r (fun y => A / s y) (A * (-l / s r ^ 2 + 2 * G / s r ^ 3))) :
    ∀ r ∈ U, -(A / s r) + d r ≤ x r := by
  apply exterior_comparison ext
  intro r hr hv
  obtain ⟨hs, hd, hu⟩ := size r hr
  have sp : 0 < s r := by linarith only [hs]
  have hx : x r < 0 := by
    have h : 1 / (2 * s r) ≤ A / s r := by field_simp; linarith only [hA]
    linarith only [hv, hu, h]
  obtain ⟨v, a, R, Q, G, l, he, up, ha, hp, hq, hg, hl, bound, hb⟩ := tests r hr hx
  exact ⟨v, a, _, he, up, ha, hb,
    lt_of_le_of_lt (add_le_add_left bound _) (first_contact hA hq hp hs hd hu hg hl hv)⟩

/-- Second comparison with the exact coefficient 1/2. The chain rule
input uses the derivatives of the implicit denominator. The geometric
support inequality includes the error allowance d/12. -/
theorem refined_comparison {X : Type*} [TopologicalSpace X] {L : DriftTest X}
    {U : Set X} {g x t d : X → ℝ}
    (ext : Exterior L U g x (fun r => 1 / (2 * t r)) d)
    (size : ∀ r ∈ interior U, 4 ≤ t r ∧ 0 < d r ∧ d r ≤ 1 / (2 * t r * (t r + 1)))
    (tests : ∀ r ∈ interior U, x r < 0 →
      ∃ (v : X → ℝ) (a Y G l p q : ℝ),
        v r = x r ∧ (∀ᶠ y in nhds r, x y ≤ v y) ∧ L.has r v a ∧
        0 ≤ Y ∧ 60 * Y ≤ t r ∧ 0 ≤ G ∧ G - 2 * Y ≤ l ∧
        p = 1 + 1 / (t r + 9) ∧ q = -p / (t r + 9) ^ 2 ∧
        a ≤ -4 * Y * x r ^ 2 * (1 + 2 * (-x r) / (1 + 16 * (-x r))) + d r / 12 ∧
        L.has r (fun y => 1 / (2 * t y))
          (-(p / (2 * t r ^ 2)) * l + (p ^ 2 / t r ^ 3 - q / (2 * t r ^ 2)) * G)) :
    ∀ r ∈ U, -(1 / (2 * t r)) + d r ≤ x r := by
  apply exterior_comparison ext
  intro r hr hv
  obtain ⟨ht, hd, hu⟩ := size r hr
  have tp : 0 < t r := by linarith only [ht]
  have hx : x r < 0 := by
    have h : 1 / (2 * t r * (t r + 1)) ≤ 1 / (2 * t r) := by
      field_simp
      linarith only [ht]
    linarith only [hv, hu, h]
  obtain ⟨v, a, Y, G, l, p, q, he, up, ha, hy, hc, hg, hl, hp, hq, bound, hb⟩ :=
    tests r hr hx
  exact ⟨v, a, _, he, up, ha, hb, lt_of_le_of_lt (add_le_add_left bound _)
    (second_contact ht hy hc hd hu hg hl hp hq hv)⟩

/-- Size control from the implicit change of variable. In particular the
correction required in the second comparison is at least 1/(20 s²). -/
theorem parameter_control {s t s₀ t₀ H : ℝ} (ht : 4 ≤ t₀) (hbase : t₀ ≤ s₀)
    (h : t₀ ≤ t) (he : s = t - Real.log (t + 10) + H)
    (he₀ : s₀ = t₀ - Real.log (t₀ + 10) + H) :
    t ≤ 2 * s ∧ 1 / (20 * s ^ 2) ≤ 1 / (2 * t * (t + 1)) := by
  have tp : 0 < t := by linarith only [ht, h]
  have bp : 0 < t₀ := by linarith only [ht]
  have tr := Real.log_le_sub_one_of_pos
    (show 0 < (t + 10) / (t₀ + 10) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at tr
  have linear : (t + 10) / (t₀ + 10) - 1 ≤ (t - t₀) / 2 := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t₀ + 8 by positivity)]
  have up : t ≤ 2 * s := by linarith only [he, he₀, hbase, tr, linear, bp]
  have sp : 0 < s := by linarith only [up, tp]
  refine ⟨up, ?_⟩
  field_simp
  linarith only [mul_le_mul_of_nonneg_right up tp.le, mul_le_mul_of_nonneg_right up sp.le,
    mul_nonneg tp.le (show 0 ≤ t - 1 by linarith only [h, ht]), sq_nonneg s]

/-- Recover the explicit second logarithm from the implicit comparison. -/
theorem explicit_second_log {s t H x : ℝ} (sp : 0 < s) (hs : 2 * H ≤ s)
    (ht : 4 ≤ t)
    (he : s = t - Real.log (t + 10) + H)
    (hp : 0 < s + Real.log s - (H + Real.log 2)) (hx : -(1 / (2 * t)) ≤ x) :
    -(1 / (2 * (s + Real.log s - (H + Real.log 2)))) ≤ x := by
  have ts : s / 2 ≤ t + 10 := by
    linarith only [he, hs, Real.log_nonneg (show 1 ≤ t + 10 by linarith only [ht])]
  have h := Real.log_le_log (half_pos sp) ts
  rw [Real.log_div sp.ne' (by norm_num)] at h
  have hu : s + Real.log s - (H + Real.log 2) ≤ t := by linarith only [he, h]
  refine le_trans (neg_le_neg ?_) hx
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [hu])

end RicciFlow.Geometry.ShrinkerLogPinching
