/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The vector algebra that recovers the round sphere at Willmore equality

Source: Geometric Measure Theory, Chapter 10, §12, "Recovering the round sphere"
(`geometric-measure-theory/round-equality.html`, anchors `#chord`, `#switch`, `#fix`,
`#constant`, `#theorem`), following Lamm and Schätzle, Proposition 2.1.

Throughout, `E` is a real inner product space, `x` is a fixed point of the surface,
`H` is the mean curvature vector at `x` (trace convention: the sum of the principal
curvatures, so a round sphere of radius `R` has `|H| = 2 / R`, pointing to the center),
and `p` is a second point. The *chord equation* at `x` is
`(p - x) · H = |p - x|² |H|² / 4`.

What is proved here.
* `chord_unit_sphere` (`#chord`): for unit vectors `x`, `p`,
  `(p - x) · (-x) = 1 - p · x = |p - x|² / 2`.
* `inner_chord_of_starProjection` and `inner_chord_of_normal_part` (`#fix`): if the normal
  part of the chord is `|p - x|² H / 4` and `H` is normal, then the chord equation holds.
  The normal space `S(x)^⊥` is any subspace `K` with an orthogonal projection.
* `complete_square`, `norm_center_offset`, `chord_set_eq_sphere` (`#fix`): with
  `w = 2 H / |H|²` and `H ≠ 0`, the chord equation gives `2 (p - x) · w = |p - x|²` and
  `|p - (x + w)|² = |w|²`; `|w| = 2 / |H|`; and the set of all `p` that satisfy the chord
  equation is exactly the ambient metric sphere of `E` with center `x + w` and radius
  `2 / |H|`.
* `model_sphere`: for the metric sphere `|y - c| = R` of `E` through `x` and the prescribed
  vector `H = 2 (c - x) / R²`, we get `|H| = 2 / R`, the center `x + w = c`, and the chord
  equation at every point `p` of that sphere. These vector identities hold in every `E`.
* `round_energy`: `(1/4) (2/R)² (4 π R²) = 4 π` for `R > 0`.
* `li_yau_equality`, `multiplicity_eq_one` (`#switch`, `#constant`): from
  `1 ≤ θ` and `4 π θ ≤ W` follows `4 π ≤ W`, and `W = 4 π` forces `θ = 1`; likewise a
  positive integer multiplicity `k` with `4 π k ≤ W = 4 π` equals one.

The scalar chord equation carries less information than the full projection equation of
`#fix`. The full equation says that the normal part of `p - x` is `|p - x|² H / 4`; so it puts
`p - x` in the tangent plane `T_x` plus the line spanned by `H`, a three-dimensional space
when `H ≠ 0`. Only after this restriction does the scalar equation give the round two-sphere: the
intersection of the metric sphere above with the affine three-space `x + (T_x + ℝ H)`. In
general `E` the scalar equation alone does not recover the projection equation. Example:
take orthogonal unit normals `u`, `v`, `H = 2 u` and chord `d = u + v`. Then
`d · H = 2 = |d|² |H|² / 4`, but the normal part of `d` is `u + v`, while the projection
equation requires `|d|² H / 4 = u`.

The prescribed vector. In the trace convention a round `k`-sphere of radius `R` and center
`c` has mean curvature vector `k (c - x) / R²` at `x`. So `2 (c - x) / R²` is the model for a
two-sphere of radius `R > 0` in an affine three-space. When `E` is three-dimensional this is
the whole metric sphere `|y - c| = R`. In higher dimension the whole metric sphere has a
different coefficient (for the three-sphere in `ℝ⁴` it is `3`), and the model is the
two-sphere cut out by an affine three-space through `c`.

Not proved here: that `H` *is* the mean curvature vector of a round two-sphere (we prescribe
the vector `2 (c - x) / R²` as the model value), that the sphere of radius `R` has area
`4 π R²` (an input to `round_energy`), the Li–Yau inequality `4 π Θ ≤ W`, the lower
density bound `Θ ≥ 1`, the vanishing of the Li–Yau remainder, the choice of a good point
`x` (`#common`), and the constancy theorem (`#all`, `#constant`).
-/

namespace RicciFlow.MeasureTheory.RoundEqualitySphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Chord identity on the unit sphere** (`#chord`). For unit vectors `x` and `p`, the
inward unit normal at `x` is `-x`, and the normal component of the chord `p - x` is half
its squared length: `(p - x) · (-x) = 1 - p · x = |p - x|² / 2`. Both `‖x‖ = 1` and
`‖p‖ = 1` are used in the second equality; only `‖x‖ = 1` in the first. -/
theorem chord_unit_sphere {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) :
    inner ℝ (p - x) (-x) = 1 - inner ℝ p x ∧ 1 - inner ℝ p x = ‖p - x‖ ^ 2 / 2 := by
  have hxx : inner ℝ x x = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hx]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [inner_neg_right, inner_sub_left, hxx]
    ring
  · rw [norm_sub_sq_real p x, hx, hp]
    ring

/-- **Inner product of the cleared chord equation with `H`** (`#fix`), vector form.
Split the chord `p - x` as a part orthogonal to `H` plus a normal part `n`. If the normal
part is `n = (|p - x|² / 4) H`, then `(p - x) · H = |p - x|² |H|² / 4`. The first
hypothesis says the remainder `p - x - n` is orthogonal to `H`. -/
theorem inner_chord_of_normal_part {x p n H : E} (h_perp : inner ℝ (p - x - n) H = 0)
    (h_normal : n = (‖p - x‖ ^ 2 / 4) • H) :
    inner ℝ (p - x) H = ‖p - x‖ ^ 2 * ‖H‖ ^ 2 / 4 := by
  have h1 : inner ℝ (p - x) H = inner ℝ n H := by
    rw [inner_sub_left] at h_perp
    linarith
  rw [h1, h_normal, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- **Inner product of the cleared chord equation with `H`** (`#fix`), projection form.
Let `K` be the normal space `S(x)^⊥` (any subspace with an orthogonal projection) and let
`H ∈ K`. If the orthogonal projection of the chord onto `K` is `(|p - x|² / 4) H`, then
`(p - x) · H = |p - x|² |H|² / 4`: since the projection is self-adjoint and fixes `H`,
projecting the chord does not change its inner product with `H`. -/
theorem inner_chord_of_starProjection (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {x p H : E} (hH : H ∈ K) (h_proj : K.starProjection (p - x) = (‖p - x‖ ^ 2 / 4) • H) :
    inner ℝ (p - x) H = ‖p - x‖ ^ 2 * ‖H‖ ^ 2 / 4 := by
  have h1 : inner ℝ (p - x) H = inner ℝ (K.starProjection (p - x)) H := by
    rw [K.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hH]
  rw [h1, h_proj, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- Expansion of the squared distance to the candidate center `x + w`:
`|p - (x + w)|² = |p - x|² - 2 (p - x) · w + |w|²`. No hypothesis is needed. -/
theorem norm_sub_center_sq (x p w : E) :
    ‖p - (x + w)‖ ^ 2 = ‖p - x‖ ^ 2 - 2 * inner ℝ (p - x) w + ‖w‖ ^ 2 := by
  rw [← norm_sub_sq_real, sub_sub]

/-- For `H ≠ 0` and `w = 2 H / |H|²`, the chord equation `(p - x) · H = |p - x|² |H|² / 4`
is equivalent to `2 (p - x) · w = |p - x|²`: multiply by the nonzero factor `4 / |H|²`. -/
theorem two_inner_center_iff {x p H : E} (hH : H ≠ 0) :
    2 * inner ℝ (p - x) ((2 / ‖H‖ ^ 2) • H) = ‖p - x‖ ^ 2 ↔
      inner ℝ (p - x) H = ‖p - x‖ ^ 2 * ‖H‖ ^ 2 / 4 := by
  have hn : ‖H‖ ≠ 0 := norm_ne_zero_iff.mpr hH
  rw [real_inner_smul_right]
  constructor
  · intro h
    field_simp at h
    linear_combination h / 4
  · intro h
    rw [h]
    field_simp
    ring

/-- **Completing the square** (`#fix`). Let `H ≠ 0` and `w = 2 H / |H|²`. If the chord
equation `(p - x) · H = |p - x|² |H|² / 4` holds, then `2 (p - x) · w = |p - x|²`, and the
first two terms of `|p - (x + w)|² = |p - x|² - 2 (p - x) · w + |w|²` cancel, so
`|p - (x + w)|² = |w|²`. The hypothesis `H ≠ 0` makes `w` well defined. -/
theorem complete_square {x p H : E} (hH : H ≠ 0)
    (h_chord : inner ℝ (p - x) H = ‖p - x‖ ^ 2 * ‖H‖ ^ 2 / 4) :
    2 * inner ℝ (p - x) ((2 / ‖H‖ ^ 2) • H) = ‖p - x‖ ^ 2 ∧
      ‖p - (x + (2 / ‖H‖ ^ 2) • H)‖ ^ 2 = ‖(2 / ‖H‖ ^ 2) • H‖ ^ 2 := by
  have h2 := (two_inner_center_iff hH).mpr h_chord
  refine ⟨h2, ?_⟩
  rw [norm_sub_center_sq]
  linarith

/-- **The radius** (`#fix`). The offset `w = 2 H / |H|²` has length `|w| = 2 / |H|`. For
`H = 0` both sides are `0` under Lean's convention `2 / 0 = 0`, so no hypothesis is
needed. -/
theorem norm_center_offset (H : E) : ‖(2 / ‖H‖ ^ 2) • H‖ = 2 / ‖H‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_ne ‖H‖ 0 with h | h
  · simp [h]
  · field_simp

/-- **The chord equation cuts out a round sphere** (`#fix`). Let `H ≠ 0` and
`w = 2 H / |H|²`. A point `p` satisfies the chord equation
`(p - x) · H = |p - x|² |H|² / 4` if and only if it lies on the sphere of center `x + w`
and radius `2 / |H|`. The forward direction is `complete_square` and `norm_center_offset`;
the converse reads the expansion of `|p - (x + w)|²` backwards. If `H = 0` the left side
is all of `E` and the right side is `{x}`, so `H ≠ 0` cannot be dropped. -/
theorem chord_set_eq_sphere {x H : E} (hH : H ≠ 0) :
    {p : E | inner ℝ (p - x) H = ‖p - x‖ ^ 2 * ‖H‖ ^ 2 / 4} =
      Metric.sphere (x + (2 / ‖H‖ ^ 2) • H) (2 / ‖H‖) := by
  ext p
  simp only [Set.mem_ofPred_eq, Metric.mem_sphere, dist_eq_norm]
  rw [← norm_center_offset H]
  constructor
  · intro h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (complete_square hH h).2
  · intro h
    apply (two_inner_center_iff hH).mp
    have h2 := congrArg (· ^ 2) h
    rw [norm_sub_center_sq] at h2
    linarith

/-- **The model sphere** (`#fix`, sufficiency). Let `x` lie on the metric sphere
`|y - c| = R` of `E` and prescribe `H = 2 (c - x) / R²`. For a round two-sphere of radius
`R > 0` and center `c` in an affine three-space, this is the trace-convention mean curvature
vector at `x` (that identification is not proved here). It is the mean curvature vector of
the whole metric sphere only when `E` is three-dimensional. In every `E`,
`|H| = 2 / R`, the candidate center `x + 2 H / |H|²` is `c`, and every point `p` of the
metric sphere satisfies the chord equation `(p - x) · H = |p - x|² |H|² / 4`. The key step is
`2 (p - x) · (c - x) = |p - x|²`, from expanding `|p - c|² = R² = |x - c|²`. For `R = 0`
everything degenerates to `p = x = c`, `H = 0`, and the statement still holds. -/
theorem model_sphere {c x H : E} {R : ℝ} (hR : ‖x - c‖ = R) (hH : H = (2 / R ^ 2) • (c - x)) :
    ‖H‖ = 2 / R ∧ x + (2 / ‖H‖ ^ 2) • H = c ∧
      ∀ p : E, ‖p - c‖ = R → inner ℝ (p - x) H = ‖p - x‖ ^ 2 * ‖H‖ ^ 2 / 4 := by
  have hcx : ‖c - x‖ = R := by rw [norm_sub_rev, hR]
  have hn : ‖H‖ = 2 / R := by
    rw [hH, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hcx]
    rcases eq_or_ne R 0 with h | h
    · simp [h]
    · field_simp
  refine ⟨hn, ?_, ?_⟩
  · rcases eq_or_ne R 0 with h | h
    · have hxc : x = c := by
        rw [h] at hR
        exact sub_eq_zero.mp (norm_eq_zero.mp hR)
      rw [hH, h, hxc]
      simp
    · have hcoef : 2 / (2 / R) ^ 2 * (2 / R ^ 2) = 1 := by
        field_simp
      rw [hn, hH, smul_smul, hcoef, one_smul]
      abel
  · intro p hp
    have hexp := norm_sub_sq_real (p - x) (c - x)
    have hpc : p - x - (c - x) = p - c := by abel
    rw [hpc, hp, hcx] at hexp
    rw [hn, hH, real_inner_smul_right]
    rcases eq_or_ne R 0 with h | h
    · simp [h]
    · field_simp
      linarith

/-- **Energy of a round sphere.** With `|H| = 2 / R` and area `4 π R²` (the area formula is
an input, not proved here), the Willmore energy `W = (1/4) ∫ |H|²` is
`(1/4) (2/R)² (4 π R²) = 4 π`, independent of the radius `R > 0`. The hypothesis `R > 0`
is used to cancel `R²`. -/
theorem round_energy (R : ℝ) (hR : 0 < R) :
    1 / 4 * (2 / R) ^ 2 * (4 * Real.pi * R ^ 2) = 4 * Real.pi := by
  have : R ≠ 0 := hR.ne'
  field_simp
  ring

/-- **The Li–Yau chain at equality** (`#switch`). If the density satisfies `θ ≥ 1` (lower
density bound) and `4 π θ ≤ W` (Li–Yau), then `4 π ≤ W`; and if moreover `W = 4 π` then
`θ = 1`. Both inequalities are hypotheses here, not proved. -/
theorem li_yau_equality (θ W : ℝ) (hθ : 1 ≤ θ) (hW : 4 * Real.pi * θ ≤ W) :
    4 * Real.pi ≤ W ∧ (W = 4 * Real.pi → θ = 1) := by
  have hpi := Real.pi_pos
  refine ⟨by nlinarith, fun h => ?_⟩
  subst h
  have : θ ≤ 1 := by nlinarith
  linarith

/-- **Multiplicity one** (`#constant`). A positive integer multiplicity `k` whose density
obeys the Li–Yau bound `4 π k ≤ W` with `W = 4 π` equals one. The hypothesis `0 < k`
(from `V ≠ 0`) rules out `k = 0`, which satisfies the inequality too. -/
theorem multiplicity_eq_one (k : ℕ) (W : ℝ) (hk : 0 < k) (hW : 4 * Real.pi * (k : ℝ) ≤ W)
    (h_eq : W = 4 * Real.pi) : k = 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact_mod_cast (li_yau_equality (k : ℝ) W hk1 hW).2 h_eq

end RicciFlow.MeasureTheory.RoundEqualitySphere
