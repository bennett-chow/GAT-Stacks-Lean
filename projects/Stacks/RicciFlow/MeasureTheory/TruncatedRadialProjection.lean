/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Truncated radial projection in a cube

Source: Geometric Measure Theory, Chapter 7, §20, "Radial projection in a cube"
(`geometric-measure-theory/radial-grid.html`, anchors `#map`, `#projection`, `#expansion`,
`#estimate`, `#global`, `#length`, `#transition`).

Let `Q = [0,h]^d ⊂ ℝ^d` with `h > 0`, and fix a center `a` with `h/4 ≤ aᵢ ≤ 3h/4` for every `i`.
The **gauge** of `Q` about `a` is
`p_a(x) = maxᵢ max {(xᵢ - aᵢ)/(h - aᵢ), (aᵢ - xᵢ)/aᵢ}`;
it is the least `s` with `-s aᵢ ≤ xᵢ - aᵢ ≤ s (h - aᵢ)` for all `i` (these inequalities force
`s ≥ 0`), that is, the least **nonnegative** `s` with `x ∈ a + s (Q - a)` (`gauge_le_iff`).
The word "nonnegative" matters for the set description: since `a ∈ Q`, the point `a` lies in
`a + s (Q - a)` for every real `s`, so without it there is no least `s` at `x = a`. The gauge
vanishes at `a`, is nonnegative, scales linearly along rays from `a`
(`gauge_center_add_smul`), and `Q = {p_a ≤ 1}` (`mem_cube_iff_gauge_le_one`).

For a truncation scale `0 < ρ` put `q(x) = max {ρ, p_a(x)}` and
`F(x) = a + (x - a)/q(x)`. Then `p_a(F x) = p_a(x)/q(x)`, so `F` maps all of `ℝ^d` into `Q`;
it fixes the boundary `{p_a = 1}` when `ρ ≤ 1`, and it is dilation by `1/ρ` about `a` on the
core `{p_a < ρ}`. Every denominator in `p_a` is at least `h/4`, so `q` is `4/h`-Lipschitz, and
each coordinate satisfies `|xᵢ - aᵢ| ≤ h q(x)`, whence `‖x - a‖ ≤ √d h q(x)` and
`‖F x - a‖ ≤ √d h`. Adding and subtracting `(y - a)/q(x)` gives the identity
`F y - F x = (y - x)/q(x) + ((q x - q y)/q x) (y - a)/q(y)` and the estimate
`‖F y - F x‖ ≤ (1 + 4√d)/q(x) ‖y - x‖ ≤ (1 + 4√d)/ρ ‖y - x‖`, with
`(1 + 4√d)/q(x) ≤ (1 + 4√d) √d h / ‖x - a‖` for `x ≠ a`.
These bounds hold for all `x, y ∈ ℝ^d`, not only in `Q`.

For the gluing step across faces (`#global`): if `zᵢ` lies between `xᵢ` and `yᵢ` in each
coordinate, then `‖x - z‖² + ‖z - y‖² ≤ ‖x - y‖²` and `‖x - z‖ + ‖z - y‖ ≤ √2 ‖x - y‖`.
For points at distance at least `h`, any map moving both points by at most `√d h` satisfies
`‖F x - F y‖ ≤ (1 + 2√d) ‖x - y‖`. For the straight homotopy
`H(s, x) = (1 - s) x + s F(x)` with `0 ≤ s ≤ 1`, the bound
`‖H(s,x) - H(t,y)‖ ≤ L ‖x - y‖ + √d h |s - t|` holds whenever `L ≥ 1`,
`‖F x - F y‖ ≤ L ‖x - y‖` and `‖F y - y‖ ≤ √d h`.
The assembly of a single Lipschitz map on the whole skeleton, the extension off the skeleton
and the support tracking (`#track`) are not proved here.

Planar example (`#length`, `#transition`): in `[-1,1]²` with center `(0,b)`, the core's top
reaches the segment at height `2/5` at the scale `ρ* = (2/5 - b)/(1 - b)`, which equals
`2/5, 1/5, 13/25` for `b = 0, 1/4, -1/4`; the image height `v = b + (2/5 - b)/ρ` is at most one
exactly when `ρ* ≤ ρ`; and the length formula `2 + 2(v - 2/5)` gives `158/65` for `b = 0`,
`ρ = 13/20` and `16/5` for `v = 1`. Here these are identities for the real numbers named; the
geometric description of the image of the segment is not proved here.
-/

namespace RicciFlow.MeasureTheory.TruncatedRadialProjection

/-! ### The gauge of a cube about an interior point -/

/-- The gauge `p_a(x) = maxᵢ max {(xᵢ - aᵢ)/(h - aᵢ), (aᵢ - xᵢ)/aᵢ}` of the cube `[0,h]^d`
about the center `a`. When `0 < aᵢ < h` for all `i` it is the least nonnegative `s` with
`x ∈ a + s ([0,h]^d - a)` (`gauge_le_iff`); without the sign condition every real `s` works
at `x = a`. The formula is used only for centers with
`h/4 ≤ aᵢ ≤ 3h/4`; for other centers the divisions may take Lean's junk value `r / 0 = 0`.
We require `d ≠ 0` so that the maximum is over a nonempty index set. -/
noncomputable def gauge {d : ℕ} [NeZero d] (h : ℝ) (a x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => max ((x i - a i) / (h - a i)) ((a i - x i) / a i))

/-- The closed cube `Q = [0,h]^d`, the coordinate model of a closed `d`-face of a grid of
side `h`. -/
def cube (d : ℕ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ h}

/-- The truncated gauge `q(x) = max {ρ, p_a(x)}` at truncation scale `ρ`. For `0 < ρ` it is
positive, so the truncated projection below involves no division by zero. -/
noncomputable def truncGauge {d : ℕ} [NeZero d] (ρ h : ℝ) (a x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max ρ (gauge h a x)

/-- The truncated radial projection `F(x) = a + (x - a)/max {ρ, p_a(x)}`. Outside the core
`{p_a < ρ}` it slides `x` along the ray from `a` to the boundary of the cube; on the core it is
dilation by `1/ρ` about `a`. -/
noncomputable def truncProj {d : ℕ} [NeZero d] (ρ h : ℝ) (a x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  a + (truncGauge ρ h a x)⁻¹ • (x - a)

variable {d : ℕ}

private lemma term_le_gauge [NeZero d] (h : ℝ) (a x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    max ((x i - a i) / (h - a i)) ((a i - x i) / a i) ≤ gauge h a x :=
  Finset.le_sup' (fun i => max ((x i - a i) / (h - a i)) ((a i - x i) / a i))
    (Finset.mem_univ i)

private lemma gauge_le_of [NeZero d] {h s : ℝ} {a x : EuclideanSpace ℝ (Fin d)}
    (H : ∀ i, max ((x i - a i) / (h - a i)) ((a i - x i) / a i) ≤ s) : gauge h a x ≤ s :=
  Finset.sup'_le _ _ fun i _ => H i

private def fin_index [NeZero d] : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩

/-- The gauge is nonnegative: in each coordinate one of `(xᵢ - aᵢ)/(h - aᵢ)` and
`(aᵢ - xᵢ)/aᵢ` is nonnegative, because both denominators are positive (`h/4 ≤ aᵢ ≤ 3h/4`). -/
theorem gauge_nonneg [NeZero d] {h : ℝ} {a : EuclideanSpace ℝ (Fin d)} (hh : 0 < h)
    (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gauge h a x := by
  refine le_trans ?_ (term_le_gauge h a x fin_index)
  have h1 : 0 < h - a fin_index := by linarith [(ha fin_index).2]
  have h2 : 0 < a fin_index := by linarith [(ha fin_index).1]
  rcases le_total (a fin_index) (x fin_index) with hx | hx
  · exact le_max_of_le_left (div_nonneg (by linarith) h1.le)
  · exact le_max_of_le_right (div_nonneg (by linarith) h2.le)

/-- The gauge vanishes at the center: `p_a(a) = 0`. No hypothesis on `a` or `h` is needed. -/
theorem gauge_self [NeZero d] (h : ℝ) (a : EuclideanSpace ℝ (Fin d)) : gauge h a a = 0 :=
  le_antisymm (gauge_le_of fun i => by simp only [sub_self, zero_div, max_self, le_refl])
    (le_trans (by simp only [sub_self, zero_div, max_self, le_refl])
      (term_le_gauge h a a fin_index))

/-- Characterization of the gauge (`#map`): for a center with `h/4 ≤ aᵢ ≤ 3h/4` and any real
`s`, `p_a(x) ≤ s` exactly when `-s aᵢ ≤ xᵢ - aᵢ ≤ s (h - aᵢ)` for every `i`, that is, when
`x ∈ a + s (Q - a)` for `s ≥ 0`. Only the positivity of `aᵢ` and of `h - aᵢ` is used. -/
theorem gauge_le_iff [NeZero d] {h : ℝ} {a : EuclideanSpace ℝ (Fin d)} (hh : 0 < h)
    (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    gauge h a x ≤ s ↔ ∀ i, -s * a i ≤ x i - a i ∧ x i - a i ≤ s * (h - a i) := by
  constructor
  · intro hs i
    have h1 : 0 < h - a i := by linarith [(ha i).2]
    have h2 : 0 < a i := by linarith [(ha i).1]
    have t := (term_le_gauge h a x i).trans hs
    have t1 := (le_max_left _ _).trans t
    have t2 := (le_max_right _ _).trans t
    rw [div_le_iff₀ h1] at t1
    rw [div_le_iff₀ h2] at t2
    exact ⟨by linarith [neg_mul s (a i)], t1⟩
  · intro H
    refine gauge_le_of fun i => ?_
    have h1 : 0 < h - a i := by linarith [(ha i).2]
    have h2 : 0 < a i := by linarith [(ha i).1]
    obtain ⟨H1, H2⟩ := H i
    refine max_le ?_ ?_
    · rw [div_le_iff₀ h1]
      exact H2
    · rw [div_le_iff₀ h2]
      linarith [neg_mul s (a i)]

/-- Homogeneity along rays (`#map`): `p_a(a + t (x - a)) = t p_a(x)` for `t ≥ 0`. Each entry
of the maximum is linear in `x - a`, and a nonnegative factor passes through a maximum. No
hypothesis on `a` or `h` is needed. -/
theorem gauge_center_add_smul [NeZero d] (h : ℝ) (a x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : 0 ≤ t) : gauge h a (a + t • (x - a)) = t * gauge h a x := by
  have key : ∀ i, max (((a + t • (x - a)) i - a i) / (h - a i))
      ((a i - (a + t • (x - a)) i) / a i)
      = t * max ((x i - a i) / (h - a i)) ((a i - x i) / a i) := by
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [mul_max_of_nonneg _ _ ht]
    congr 1 <;> ring
  apply le_antisymm
  · refine gauge_le_of fun i => ?_
    rw [key i]
    exact mul_le_mul_of_nonneg_left (term_le_gauge h a x i) ht
  · rcases ht.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_smul, add_zero, gauge_self]
    · rw [← le_div_iff₀' hpos]
      refine gauge_le_of fun i => ?_
      rw [le_div_iff₀' hpos, ← key i]
      exact term_le_gauge h a _ i

/-- The cube is the unit sublevel set of the gauge (`#map`): `x ∈ [0,h]^d ↔ p_a(x) ≤ 1`.
This is `gauge_le_iff` with `s = 1`. -/
theorem mem_cube_iff_gauge_le_one [NeZero d] {h : ℝ} {a : EuclideanSpace ℝ (Fin d)}
    (hh : 0 < h) (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ cube d h ↔ gauge h a x ≤ 1 := by
  rw [gauge_le_iff hh ha x 1]
  change (∀ i, 0 ≤ x i ∧ x i ≤ h) ↔ _
  constructor
  · intro H i
    obtain ⟨H1, H2⟩ := H i
    constructor <;> linarith
  · intro H i
    obtain ⟨H1, H2⟩ := H i
    constructor <;> linarith

/-! ### The truncated projection -/

private lemma truncGauge_pos [NeZero d] {ρ h : ℝ} {a : EuclideanSpace ℝ (Fin d)}
    (x : EuclideanSpace ℝ (Fin d)) (hρ : 0 < ρ) : 0 < truncGauge ρ h a x :=
  lt_max_of_lt_left hρ

private lemma truncProj_sub_center [NeZero d] (ρ h : ℝ) (a x : EuclideanSpace ℝ (Fin d)) :
    truncProj ρ h a x - a = (truncGauge ρ h a x)⁻¹ • (x - a) :=
  add_sub_cancel_left _ _

/-- The gauge of the image (`#projection`): `p_a(F x) = p_a(x)/q(x)` for `0 < ρ`, by
homogeneity along the ray from `a` through `x` with factor `1/q(x) > 0`. -/
theorem gauge_truncProj [NeZero d] {ρ : ℝ} (h : ℝ) (a x : EuclideanSpace ℝ (Fin d))
    (hρ : 0 < ρ) : gauge h a (truncProj ρ h a x) = gauge h a x / truncGauge ρ h a x := by
  rw [truncProj, gauge_center_add_smul h a x (inv_pos.2 (truncGauge_pos x hρ)).le,
    inv_mul_eq_div]

/-- Outside the core the image lies on the boundary (`#projection`): if `0 < ρ ≤ p_a(x)` then
`q(x) = p_a(x)` and `p_a(F x) = 1`. -/
theorem gauge_truncProj_eq_one [NeZero d] {ρ h : ℝ} {a x : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hle : ρ ≤ gauge h a x) : gauge h a (truncProj ρ h a x) = 1 := by
  rw [gauge_truncProj h a x hρ, truncGauge, max_eq_right hle]
  exact div_self (lt_of_lt_of_le hρ hle).ne'

/-- On the core `{p_a < ρ}` the map is dilation by `1/ρ` about `a` (`#projection`). -/
theorem truncProj_of_gauge_lt [NeZero d] {ρ h : ℝ} {a x : EuclideanSpace ℝ (Fin d)}
    (hlt : gauge h a x < ρ) : truncProj ρ h a x = a + ρ⁻¹ • (x - a) := by
  rw [truncProj, truncGauge, max_eq_left hlt.le]

/-- The truncated projection maps every point of `ℝ^d` (not only of `Q`) into the cube
(`#projection`): `p_a(F x) = p_a(x)/q(x) ≤ 1` because `p_a ≤ q` and `q ≥ ρ > 0`. -/
theorem truncProj_mem_cube [NeZero d] {ρ h : ℝ} {a : EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ)
    (hh : 0 < h) (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4) (x : EuclideanSpace ℝ (Fin d)) :
    truncProj ρ h a x ∈ cube d h := by
  rw [mem_cube_iff_gauge_le_one hh ha, gauge_truncProj h a x hρ]
  exact (div_le_one (truncGauge_pos x hρ)).2 (le_max_right _ _)

/-- The boundary is fixed (`#projection`): if `ρ ≤ 1` and `p_a(x) = 1` then `q(x) = 1` and
`F x = x`. -/
theorem truncProj_eq_self [NeZero d] {ρ h : ℝ} {a x : EuclideanSpace ℝ (Fin d)} (hρ : ρ ≤ 1)
    (hx : gauge h a x = 1) : truncProj ρ h a x = x := by
  rw [truncProj, truncGauge, hx, max_eq_right hρ, inv_one, one_smul, add_sub_cancel]

/-! ### Lipschitz bounds -/

private lemma div_le_of_abs_le {h α u N : ℝ} (hh : 0 < h) (hα : h / 4 ≤ α) (hu : |u| ≤ N) :
    u / α ≤ 4 / h * N := by
  have hα0 : 0 < α := by linarith
  rw [div_le_iff₀ hα0]
  have hN : 0 ≤ N := (abs_nonneg u).trans hu
  have k : 1 ≤ 4 / h * α := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hh]
    linarith
  calc u ≤ N := (le_abs_self u).trans hu
    _ = N * 1 := (mul_one N).symm
    _ ≤ N * (4 / h * α) := mul_le_mul_of_nonneg_left k hN
    _ = 4 / h * N * α := by ring

private lemma abs_apply_sub_le (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - y i| ≤ ‖x - y‖ := by
  have := PiLp.norm_apply_le (x - y) i
  rwa [PiLp.sub_apply, Real.norm_eq_abs] at this

private lemma gauge_le_add [NeZero d] {h : ℝ} {a : EuclideanSpace ℝ (Fin d)} (hh : 0 < h)
    (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4) (x y : EuclideanSpace ℝ (Fin d)) :
    gauge h a x ≤ gauge h a y + 4 / h * ‖x - y‖ := by
  refine gauge_le_of fun i => ?_
  have h1 : h / 4 ≤ h - a i := by linarith [(ha i).2]
  have hi := abs_apply_sub_le x y i
  have hq := term_le_gauge h a y i
  refine max_le ?_ ?_
  · have e : (x i - a i) / (h - a i) = (y i - a i) / (h - a i) + (x i - y i) / (h - a i) := by
      ring
    rw [e]
    exact add_le_add ((le_max_left _ _).trans hq) (div_le_of_abs_le hh h1 hi)
  · have e : (a i - x i) / a i = (a i - y i) / a i + (y i - x i) / a i := by ring
    rw [e]
    exact add_le_add ((le_max_right _ _).trans hq)
      (div_le_of_abs_le hh (ha i).1 (by rwa [abs_sub_comm]))

/-- The truncated gauge is `4/h`-Lipschitz (`#expansion`): `|q(x) - q(y)| ≤ (4/h) ‖x - y‖` for
all `x, y`. Each entry of the maximum defining `p_a` has denominator at least `h/4` (this is
where `h/4 ≤ aᵢ ≤ 3h/4` is used) and `|xᵢ - yᵢ| ≤ ‖x - y‖`; a maximum of such functions, and
its maximum with the constant `ρ`, keep the bound. -/
theorem abs_truncGauge_sub_le [NeZero d] {h : ℝ} {a : EuclideanSpace ℝ (Fin d)} (hh : 0 < h)
    (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    |truncGauge ρ h a x - truncGauge ρ h a y| ≤ 4 / h * ‖x - y‖ := by
  have key : ∀ x y : EuclideanSpace ℝ (Fin d),
      truncGauge ρ h a x ≤ truncGauge ρ h a y + 4 / h * ‖x - y‖ := by
    intro x y
    have hc : 0 ≤ 4 / h * ‖x - y‖ := mul_nonneg (div_nonneg (by norm_num) hh.le) (norm_nonneg _)
    have m1 := le_max_left ρ (gauge h a y)
    have m2 := le_max_right ρ (gauge h a y)
    have g := gauge_le_add hh ha x y
    exact max_le (by rw [truncGauge]; linarith) (by rw [truncGauge]; linarith)
  rw [abs_sub_le_iff]
  have k2 := key y x
  rw [norm_sub_rev] at k2
  constructor <;> linarith [key x y]

private lemma norm_le_sqrt_mul {v : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i, |v i| ≤ c) : ‖v‖ ≤ Real.sqrt d * c := by
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, c ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  calc Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ Real.sqrt (d * c ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt d * c := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hc]

/-- Distance to the center (`#expansion`): `‖x - a‖ ≤ √d h q(x)` for every `x`. In each
coordinate, `xᵢ - aᵢ ≤ p_a(x) (h - aᵢ) ≤ q(x) h` and `aᵢ - xᵢ ≤ p_a(x) aᵢ ≤ q(x) h`, using
`0 ≤ p_a ≤ q` and `0 < aᵢ < h`; then sum the squares of `d` coordinates. -/
theorem norm_sub_center_le [NeZero d] {h : ℝ} {a : EuclideanSpace ℝ (Fin d)} (hh : 0 < h)
    (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - a‖ ≤ Real.sqrt d * h * truncGauge ρ h a x := by
  have hq : gauge h a x ≤ truncGauge ρ h a x := le_max_right _ _
  have hq0 : 0 ≤ truncGauge ρ h a x := (gauge_nonneg hh ha x).trans hq
  rw [mul_assoc]
  refine norm_le_sqrt_mul (mul_nonneg hh.le hq0) fun i => ?_
  have h1 : 0 < h - a i := by linarith [(ha i).2]
  have h2 : 0 < a i := by linarith [(ha i).1]
  have t := (term_le_gauge h a x i).trans hq
  have t1 := (le_max_left _ _).trans t
  have t2 := (le_max_right _ _).trans t
  rw [div_le_iff₀ h1] at t1
  rw [div_le_iff₀ h2] at t2
  rw [PiLp.sub_apply, abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg hq0 h2.le, mul_nonneg hq0 h1.le]

/-- Every image lies within `√d h` of the center (`#estimate`): `‖F x - a‖ = ‖x - a‖/q(x)`
and `‖x - a‖ ≤ √d h q(x)` (`norm_sub_center_le`). -/
theorem norm_truncProj_sub_center_le [NeZero d] {ρ h : ℝ} {a : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hh : 0 < h) (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4)
    (x : EuclideanSpace ℝ (Fin d)) : ‖truncProj ρ h a x - a‖ ≤ Real.sqrt d * h := by
  have hq := truncGauge_pos (h := h) (a := a) x hρ
  have hq' := hq.ne'
  rw [truncProj_sub_center, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hq)]
  calc (truncGauge ρ h a x)⁻¹ * ‖x - a‖
      ≤ (truncGauge ρ h a x)⁻¹ * (Real.sqrt d * h * truncGauge ρ h a x) :=
        mul_le_mul_of_nonneg_left (norm_sub_center_le hh ha ρ x) (inv_pos.2 hq).le
    _ = Real.sqrt d * h := by field_simp

/-- Each point of the cube moves by at most `√d h` (`#projection`): both `x` and `F x` lie in
`[0,h]^d`, so each coordinate of `F x - x` has absolute value at most `h`. -/
theorem norm_truncProj_sub_self_le [NeZero d] {ρ h : ℝ} {a x : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hh : 0 < h) (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4) (hx : x ∈ cube d h) :
    ‖truncProj ρ h a x - x‖ ≤ Real.sqrt d * h := by
  have hF : ∀ i, 0 ≤ truncProj ρ h a x i ∧ truncProj ρ h a x i ≤ h :=
    truncProj_mem_cube hρ hh ha x
  have hx' : ∀ i, 0 ≤ x i ∧ x i ≤ h := hx
  refine norm_le_sqrt_mul hh.le fun i => ?_
  rw [PiLp.sub_apply, abs_sub_le_iff]
  obtain ⟨a1, a2⟩ := hF i
  obtain ⟨b1, b2⟩ := hx' i
  constructor <;> linarith

/-- The add-and-subtract identity (`#estimate`):
`F y - F x = (y - x)/q(x) + ((q(x) - q(y))/q(x)) · (y - a)/q(y)` for `0 < ρ`. -/
theorem truncProj_sub_truncProj [NeZero d] {ρ : ℝ} (h : ℝ) (a x y : EuclideanSpace ℝ (Fin d))
    (hρ : 0 < ρ) :
    truncProj ρ h a y - truncProj ρ h a x =
      (truncGauge ρ h a x)⁻¹ • (y - x) +
        ((truncGauge ρ h a x - truncGauge ρ h a y) / truncGauge ρ h a x) •
          ((truncGauge ρ h a y)⁻¹ • (y - a)) := by
  have hx := (truncGauge_pos (h := h) (a := a) x hρ).ne'
  have hy := (truncGauge_pos (h := h) (a := a) y hρ).ne'
  have e : (truncGauge ρ h a x - truncGauge ρ h a y) / truncGauge ρ h a x *
      (truncGauge ρ h a y)⁻¹ = (truncGauge ρ h a y)⁻¹ - (truncGauge ρ h a x)⁻¹ := by
    rw [inv_sub_inv hy hx, ← div_eq_mul_inv, div_div, mul_comm (truncGauge ρ h a y)]
  rw [smul_smul, e, truncProj, truncProj]
  simp only [smul_sub, sub_smul]
  abel

/-- The pointwise Lipschitz estimate (`#estimate`): for `0 < ρ` and all `x, y`,
`‖F y - F x‖ ≤ L_a(x) ‖y - x‖` with `L_a(x) = (1 + 4√d)/q(x)`. In the identity
`truncProj_sub_truncProj`, the first term has norm `‖y - x‖/q(x)`; in the second,
`|q(x) - q(y)| ≤ (4/h)‖x - y‖` (`abs_truncGauge_sub_le`) and `‖(y - a)/q(y)‖ = ‖F y - a‖ ≤ √d h`
(`norm_truncProj_sub_center_le`), so it is at most `4√d ‖y - x‖/q(x)`. -/
theorem norm_truncProj_sub_le [NeZero d] {ρ h : ℝ} {a : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hh : 0 < h) (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖truncProj ρ h a y - truncProj ρ h a x‖ ≤
      (1 + 4 * Real.sqrt d) / truncGauge ρ h a x * ‖y - x‖ := by
  have hqx := truncGauge_pos (h := h) (a := a) x hρ
  have hqx' := hqx.ne'
  have hh' := hh.ne'
  have e1 : ‖(truncGauge ρ h a x)⁻¹ • (y - x)‖ = (truncGauge ρ h a x)⁻¹ * ‖y - x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hqx)]
  have e2 : ‖((truncGauge ρ h a x - truncGauge ρ h a y) / truncGauge ρ h a x) •
      ((truncGauge ρ h a y)⁻¹ • (y - a))‖ =
      |truncGauge ρ h a x - truncGauge ρ h a y| / truncGauge ρ h a x *
        ‖truncProj ρ h a y - a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hqx, truncProj_sub_center]
  have b1 : |truncGauge ρ h a x - truncGauge ρ h a y| ≤ 4 / h * ‖y - x‖ := by
    rw [norm_sub_rev]
    exact abs_truncGauge_sub_le hh ha ρ x y
  have b2 := norm_truncProj_sub_center_le hρ hh ha y
  have k : |truncGauge ρ h a x - truncGauge ρ h a y| / truncGauge ρ h a x *
      ‖truncProj ρ h a y - a‖ ≤ 4 / h * ‖y - x‖ / truncGauge ρ h a x * (Real.sqrt d * h) :=
    mul_le_mul (div_le_div_of_nonneg_right b1 hqx.le) b2 (norm_nonneg _)
      (div_nonneg (mul_nonneg (div_nonneg (by norm_num) hh.le) (norm_nonneg _)) hqx.le)
  rw [truncProj_sub_truncProj h a x y hρ]
  calc _ ≤ _ := norm_add_le _ _
    _ = (truncGauge ρ h a x)⁻¹ * ‖y - x‖ +
        |truncGauge ρ h a x - truncGauge ρ h a y| / truncGauge ρ h a x *
          ‖truncProj ρ h a y - a‖ := by rw [e1, e2]
    _ ≤ (truncGauge ρ h a x)⁻¹ * ‖y - x‖ +
        4 / h * ‖y - x‖ / truncGauge ρ h a x * (Real.sqrt d * h) := add_le_add_right k _
    _ = (1 + 4 * Real.sqrt d) / truncGauge ρ h a x * ‖y - x‖ := by
        field_simp

/-- The global Lipschitz bound (`#estimate`): `F` is `(1 + 4√d)/ρ`-Lipschitz on all of `ℝ^d`,
because `q ≥ ρ`. The constant grows as the core shrinks. -/
theorem norm_truncProj_sub_le_of_scale [NeZero d] {ρ h : ℝ} {a : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hh : 0 < h) (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖truncProj ρ h a y - truncProj ρ h a x‖ ≤ (1 + 4 * Real.sqrt d) / ρ * ‖y - x‖ := by
  refine (norm_truncProj_sub_le hρ hh ha x y).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact div_le_div_of_nonneg_left (by positivity) hρ (le_max_left _ _)

/-- The local factor in terms of the distance to the center (`#estimate`): for `x ≠ a`,
`L_a(x) = (1 + 4√d)/q(x) ≤ C_d h/‖x - a‖` with `C_d = (1 + 4√d)√d`, from
`‖x - a‖ ≤ √d h q(x)` (`norm_sub_center_le`). The averaging over centers that uses this bound
is not proved here. -/
theorem lipFactor_le [NeZero d] {ρ h : ℝ} {a x : EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ)
    (hh : 0 < h) (ha : ∀ i, h / 4 ≤ a i ∧ a i ≤ 3 * h / 4) (hxa : x ≠ a) :
    (1 + 4 * Real.sqrt d) / truncGauge ρ h a x ≤
      (1 + 4 * Real.sqrt d) * Real.sqrt d * h / ‖x - a‖ := by
  have hqx := truncGauge_pos (h := h) (a := a) x hρ
  have hr : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
  have hA : 0 ≤ 1 + 4 * Real.sqrt d := by positivity
  rw [div_le_div_iff₀ hqx hr]
  calc (1 + 4 * Real.sqrt d) * ‖x - a‖
      ≤ (1 + 4 * Real.sqrt d) * (Real.sqrt d * h * truncGauge ρ h a x) :=
        mul_le_mul_of_nonneg_left (norm_sub_center_le hh ha ρ x) hA
    _ = (1 + 4 * Real.sqrt d) * Real.sqrt d * h * truncGauge ρ h a x := by ring

/-! ### Joining faces and the straight homotopy -/

/-- The cross-face step (`#global`), squared form: if `zᵢ` lies between `xᵢ` and `yᵢ` in every
coordinate, i.e. `(xᵢ - zᵢ)(zᵢ - yᵢ) ≥ 0`, then `‖x - z‖² + ‖z - y‖² ≤ ‖x - y‖²`; coordinatewise
`(xᵢ - yᵢ)² = (xᵢ - zᵢ)² + (zᵢ - yᵢ)² + 2 (xᵢ - zᵢ)(zᵢ - yᵢ)`. -/
theorem crossFace_sq {x y z : EuclideanSpace ℝ (Fin d)}
    (H : ∀ i, 0 ≤ (x i - z i) * (z i - y i)) : ‖x - z‖ ^ 2 + ‖z - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [PiLp.sub_apply]
  nlinarith [H i]

/-- The cross-face step (`#global`): under the same betweenness hypothesis,
`‖x - z‖ + ‖z - y‖ ≤ √2 ‖x - y‖`, from `crossFace_sq` and `(A + B)² ≤ 2 (A² + B²)`. -/
theorem crossFace_add {x y z : EuclideanSpace ℝ (Fin d)}
    (H : ∀ i, 0 ≤ (x i - z i) * (z i - y i)) : ‖x - z‖ + ‖z - y‖ ≤ Real.sqrt 2 * ‖x - y‖ := by
  have hsq := crossFace_sq H
  have h2 : (‖x - z‖ + ‖z - y‖) ^ 2 ≤ (Real.sqrt 2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (‖x - z‖ - ‖z - y‖)]
  have := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this

/-- Points on disjoint faces (`#global`): if a map `F` moves `x` and `y` by at most `√d h` and
`h ≤ ‖x - y‖`, then `‖F x - F y‖ ≤ ‖x - y‖ + 2√d h ≤ (1 + 2√d) ‖x - y‖`. -/
theorem norm_sub_le_of_far {h : ℝ} {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖F x - x‖ ≤ Real.sqrt d * h)
    (hy : ‖F y - y‖ ≤ Real.sqrt d * h) (hfar : h ≤ ‖x - y‖) :
    ‖F x - F y‖ ≤ (1 + 2 * Real.sqrt d) * ‖x - y‖ := by
  have h3 : ‖F x - F y‖ ≤ ‖F x - x‖ + ‖x - y‖ + ‖F y - y‖ := by
    calc ‖F x - F y‖ = ‖(F x - x) + (x - y) - (F y - y)‖ := by congr 1; abel
      _ ≤ ‖(F x - x) + (x - y)‖ + ‖F y - y‖ := norm_sub_le _ _
      _ ≤ ‖F x - x‖ + ‖x - y‖ + ‖F y - y‖ := add_le_add (norm_add_le _ _) le_rfl
  have h4 := mul_le_mul_of_nonneg_left hfar (Real.sqrt_nonneg (d : ℝ))
  linarith

/-- The straight homotopy `H(s, x) = (1 - s) x + s F(x)` (`#global`): if `0 ≤ s ≤ 1`, `L ≥ 1`,
`‖F x - F y‖ ≤ L ‖x - y‖` and `‖F y - y‖ ≤ √d h`, then for every real `t`,
`‖H(s,x) - H(t,y)‖ ≤ L ‖x - y‖ + √d h |s - t|`. Compare `H(s,x)` with `H(s,y)`, then `H(s,y)`
with `H(t,y)`, whose difference is `(s - t)(F y - y)`. -/
theorem norm_homotopy_sub_le {h L s t : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x y : EuclideanSpace ℝ (Fin d)}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hL : 1 ≤ L) (hlip : ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hy : ‖F y - y‖ ≤ Real.sqrt d * h) :
    ‖((1 - s) • x + s • F x) - ((1 - t) • y + t • F y)‖ ≤
      L * ‖x - y‖ + Real.sqrt d * h * |s - t| := by
  have e : ((1 - s) • x + s • F x) - ((1 - t) • y + t • F y)
      = ((1 - s) • (x - y) + s • (F x - F y)) + (s - t) • (F y - y) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hs1' : 0 ≤ 1 - s := by linarith
  have p1 := mul_le_mul_of_nonneg_left hlip hs0
  have p2 := mul_nonneg (mul_nonneg hs1' (sub_nonneg.2 hL)) (norm_nonneg (x - y))
  have p3 := mul_le_mul_of_nonneg_left hy (abs_nonneg (s - t))
  rw [e]
  calc _ ≤ ‖(1 - s) • (x - y) + s • (F x - F y)‖ + ‖(s - t) • (F y - y)‖ := norm_add_le _ _
    _ ≤ (‖(1 - s) • (x - y)‖ + ‖s • (F x - F y)‖) + ‖(s - t) • (F y - y)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = (1 - s) * ‖x - y‖ + s * ‖F x - F y‖ + |s - t| * ‖F y - y‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hs1', abs_of_nonneg hs0]
    _ ≤ L * ‖x - y‖ + Real.sqrt d * h * |s - t| := by linarith

/-! ### The planar example -/

/-- The transition scale `ρ* = (2/5 - b)/(1 - b)` (`#transition`): in `[-1,1]²` with center
`(0,b)`, the top `b + ρ(1 - b)` of the scaled square reaches the segment at height `2/5`
exactly at `ρ = ρ*`. -/
noncomputable def transitionScale (b : ℝ) : ℝ := (2 / 5 - b) / (1 - b)

/-- The height `v = b + (2/5 - b)/ρ` of the horizontal line onto which the core part of the
segment at height `2/5` is expanded, for center `(0,b)` and scale `ρ` (`#length`). -/
noncomputable def imageHeight (b ρ : ℝ) : ℝ := b + (2 / 5 - b) / ρ

/-- The length `2 + 2(v - 2/5)` of the image of the segment (`#length`): a horizontal piece of
length `2` at height `v` and two vertical pieces from `2/5` up to `v`. The page's derivation of
this formula from the projection is not proved here. -/
noncomputable def imageLength (v : ℝ) : ℝ := 2 + 2 * (v - 2 / 5)

/-- The transition scale solves `b + ρ*(1 - b) = 2/5` for `b < 1` (`#transition`). -/
theorem transitionScale_spec {b : ℝ} (hb : b < 1) : b + transitionScale b * (1 - b) = 2 / 5 := by
  rw [transitionScale, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - b ≠ 0)]
  ring

/-- For a center below the segment, `b < 2/5`, the transition scale lies in `(0,1)`. -/
theorem transitionScale_mem {b : ℝ} (hb : b < 2 / 5) :
    0 < transitionScale b ∧ transitionScale b < 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- The three transition scales of the page (`#transition`): `ρ* = 2/5, 1/5, 13/25` for the
middle, higher and lower centers `b = 0, 1/4, -1/4`. -/
theorem transitionScale_values :
    transitionScale 0 = 2 / 5 ∧ transitionScale (1 / 4) = 1 / 5 ∧
      transitionScale (-1 / 4) = 13 / 25 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [transitionScale]

/-- The image height reaches the top side exactly at the transition (`#length`): for `b < 1`
and `0 < ρ`, `v = b + (2/5 - b)/ρ ≤ 1` if and only if `ρ* ≤ ρ`. -/
theorem imageHeight_le_one_iff {b ρ : ℝ} (hb : b < 1) (hρ : 0 < ρ) :
    imageHeight b ρ ≤ 1 ↔ transitionScale b ≤ ρ := by
  have key : b + (2 / 5 - b) / ρ ≤ 1 ↔ (2 / 5 - b) / ρ ≤ 1 - b := by
    constructor <;> intro H <;> linarith
  rw [imageHeight, transitionScale, key, div_le_iff₀ hρ, div_le_iff₀ (by linarith)]
  constructor <;> intro H <;> linarith

/-- The widget values (`#length`, `#transition`): for `b = 0` and core scale `ρ = 13/20`,
`v = 8/13` and the length is `2 + 2(8/13 - 2/5) = 158/65 ≈ 2.431`; after the transition
(`v = 1`) the length is `16/5 = 3.2`. -/
theorem imageLength_values :
    imageHeight 0 (13 / 20) = 8 / 13 ∧ imageLength (8 / 13) = 158 / 65 ∧
      imageLength 1 = 16 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [imageHeight, imageLength]

end RicciFlow.MeasureTheory.TruncatedRadialProjection
