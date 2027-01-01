/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffProof
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-! # The smoothing step of Lemma 15.27(b) (`Thm1560CutoffSmoothingStatement`), over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Lemma 15.27(b)
(`Lem_eta_r_on_RR`, l.4952; the smoothing step, l.4980). This file proves
`Thm1560CutoffSmoothingStatement` (`Thm1560LimitCutoffProof.lean`) over two generic children
about Ricci flow spacetimes.

## The argument

Fix `r > 0`. Instead of the printed profile `η̄` we use the Lipschitz profile
`h(a) = max (min(a, 2r)/r - 1) 0` (`cutProfile`), which vanishes for `a ≤ r` and is `1` for
`a ≥ 2r`, and set `u = h(Rad)` on the regular part `ℛ`.

* `|u(x) - u(y)| ≤ d_t(x, y) / r` on slices, so in every regular chart, where the slice map is a
  local isometry (`RegularChart.localIsometry`), `u` is locally `1/r`-Lipschitz for `d_{g'_t}`.
* `|u(γ s) - u(γ t)| ≤ Cn |s - t| / (2 r²)` along worldlines (`h` is `1/(2r²)`-Lipschitz as a
  function of `a²`), in particular along every chart line `s ↦ φ(y, s)`.
* The smoothing child gives a smooth `v` with `|v - u| ≤ δ`, `|∇v| ≤ 1/r + δ`,
  `|∂_𝔱 v| ≤ Cn/(2r²) + δ`; we take `δ = min (1/8) (min (1/r) (1/r²))`.
* `η = ψ ∘ v` for a fixed smooth `ψ : ℝ → [0, 1]`, `ψ = 0` on `(-∞, 1/4]`, `ψ = 1` on
  `[3/4, ∞)`, `|ψ'| ≤ K` (`exists_cutoff_profile`). Then `η > 0 ⇒ u > 0 ⇒ Rad > r`,
  `Rad ≥ 2r ⇒ u = 1 ⇒ η = 1`, and the composition child gives the bounds with
  `C₀ = K (2 + Cn)`.

The regular part is second countable (`secondCountableTopology_regularPart_of_ordConnected`).

## The children

* `SpacetimeLipschitzSmoothingStatement` — on a second countable Ricci flow spacetime, a
  continuous function that is locally `Lx`-Lipschitz on chart slices and `Lt`-Lipschitz along
  chart lines has, for every `δ > 0`, a smooth `δ`-approximation with
  `|∇v| ≤ Lx + δ`, `|∂_𝔱 v| ≤ Lt + δ`.
* `SmoothGradientTimeBoundsCompStatement` — composing with a smooth `ψ` with `|ψ'| ≤ K`
  multiplies both bounds by `K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Geometry
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child (smoothing): Lipschitz functions on a Ricci flow spacetime have smooth
approximations with almost the same Lipschitz bounds.** Let `𝓢` be a second countable Ricci
flow spacetime and `u : 𝓜 → ℝ` continuous, locally `Lx`-Lipschitz for `d_{g'_t}` on the slices
of every atlas chart, and `Lt`-Lipschitz along every chart line `s ↦ φ(y, s)`. For `δ > 0` there
is a smooth `v` with `|v - u| ≤ δ`, `|∇v| ≤ Lx + δ` and `|∂_𝔱 v| ≤ Lt + δ`.

*Why true.* Mollify `u` in coordinate patches `B × J` of the charts (extending `u` constantly in
time past a closed end of `J`), at a scale so small that `g'_s(y)` varies by a factor `1 + δ'`
over the patch (`IsRicciFlowOn.locallySmooth`) and the mollification is `δ'`-close to `u`.
Difference quotients of the mollification are averages of those of `u`, so the spatial gradient
is at most `Lx (1 + δ')` and the time derivative at most `Lt`. Glue with a smooth partition of
unity `(χ_i)` subordinate to the patches (`𝓜` is second countable and chart transitions are
time-independent isometries, `SpacetimeChart.Compatible`): `∇(Σ χ_i v_i) = Σ χ_i ∇v_i +
Σ ∇χ_i (v_i - u)`, and the second sum is small once `|v_i - u|` is small compared with the
locally finite sums `Σ |∇χ_i|`, `Σ |∂_𝔱 χ_i|`. -/
def SpacetimeLipschitzSmoothingStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] [SecondCountableTopology 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (u : 𝓜 → ℝ) (Lx Lt : ℝ), 0 ≤ Lx → 0 ≤ Lt → Continuous u →
    (∀ φ ∈ 𝓢.atlas, ∀ (t : φ.times) (y : φ.Carrier), ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U,
      ENNReal.ofReal |u (φ (a, t)) - u (φ (b, t))| ≤
        ENNReal.ofReal Lx * riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b) →
    (∀ φ ∈ 𝓢.atlas, ∀ (y : φ.Carrier) (s t : φ.times),
      |u (φ (y, s)) - u (φ (y, t))| ≤ Lt * |(s : ℝ) - t|) →
    ∀ δ : ℝ, 0 < δ → ∃ v : 𝓜 → ℝ, (∀ z, |v z - u z| ≤ δ) ∧
      IsSmoothWithGradientTimeBounds 𝓢 v (Lx + δ) (Lt + δ)

/-- **Child (composition): post-composition with a smooth `ψ`, `|ψ'| ≤ K`, multiplies the
gradient and time-derivative bounds by `K`.**

*Why true.* Smoothness: `ψ ∘ w` is a local smooth extension of `ψ ∘ v`. Gradient: a global
smooth `g` agreeing with `ψ ∘ v` near `p.1` agrees near `p.1` with `ψ ∘ g'`, where `g'` is a bump
function times the slice of a local smooth extension of `v`; `|∇g| = |ψ'(g')| |∇g'| ≤ K Cx`
since `|∇·|` at a point depends only on the germ. Time: two local smooth extensions of `ψ ∘ v`
agree on chart points near `p`, whose times fill a one-sided neighbourhood of `p.2` (`I` is a
non-degenerate interval and `I'` is open in `I`), so their `s`-derivatives at `p` agree, and
`∂_s (ψ ∘ w) = ψ'(w) ∂_s w`. -/
def SmoothGradientTimeBoundsCompStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)
    (v : 𝓜 → ℝ) (Cx Ct : ℝ) (ψ : ℝ → ℝ) (K : ℝ), 0 ≤ K → ContDiff ℝ ∞ ψ →
    (∀ x, |deriv ψ x| ≤ K) → IsSmoothWithGradientTimeBounds 𝓢 v Cx Ct →
    IsSmoothWithGradientTimeBounds 𝓢 (ψ ∘ v) (K * Cx) (K * Ct)

/-! ## The profiles -/

/-- A smooth step `ψ : ℝ → [0, 1]`, `ψ = 0` on `(-∞, 1/4]`, `ψ = 1` on `[3/4, ∞)`, with a
bound `K ≥ 1` on `|ψ'|`. -/
theorem exists_cutoff_profile : ∃ ψ : ℝ → ℝ, ∃ K : ℝ, 1 ≤ K ∧ ContDiff ℝ ∞ ψ ∧
    (∀ x, |deriv ψ x| ≤ K) ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, x ≤ 1 / 4 → ψ x = 0) ∧
    ∀ x, 3 / 4 ≤ x → ψ x = 1 := by
  set ψ : ℝ → ℝ := fun x => Real.smoothTransition (2 * x - 1 / 2) with hψdef
  have hψ : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h0 : ∀ x, x ≤ 1 / 4 → ψ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ x, 3 / 4 ≤ x → ψ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hcd : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).exists_bound_of_continuousOn
    hcd.continuousOn
  refine ⟨ψ, max 1 C, le_max_left _ _, hψ, fun x => ?_, fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, h0, h1⟩
  rcases lt_or_ge x (1 / 4) with hx | hx
  · have : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using h0 y (le_of_lt hy)
    rw [this.deriv_eq, deriv_const, abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  rcases le_or_gt x (3 / 4) with hx' | hx'
  · exact (by simpa [Real.norm_eq_abs] using hC x ⟨hx, hx'⟩ : |deriv ψ x| ≤ C).trans
      (le_max_right _ _)
  · have : ψ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx'] with y hy using h1 y (le_of_lt hy)
    rw [this.deriv_eq, deriv_const, abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- The Lipschitz profile `h(a) = max (min(a, 2r)/r - 1) 0` of the cutoff. -/
def cutProfile (r : ℝ) (a : ℝ≥0∞) : ℝ :=
  max ((min a (ENNReal.ofReal (2 * r))).toReal / r - 1) 0

/-- One-sided form of the time estimate for `max (A/r - 1) 0`. -/
theorem max_div_sub_one_sub_le {r A B e : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hAB : A ≤ B)
    (he : B ^ 2 ≤ A ^ 2 + e) : max (B / r - 1) 0 - max (A / r - 1) 0 ≤ e / (2 * r ^ 2) := by
  have he0 : 0 ≤ e := by nlinarith
  rcases le_total B r with hBr | hBr
  · have h1 : max (B / r - 1) 0 = 0 :=
      max_eq_right (by rw [sub_nonpos, div_le_one hr]; exact hBr)
    have h2 : max (A / r - 1) 0 = 0 :=
      max_eq_right (by rw [sub_nonpos, div_le_one hr]; linarith)
    rw [h1, h2, sub_zero]
    positivity
  · have h1 : max (B / r - 1) 0 = B / r - 1 :=
      max_eq_left (by rw [sub_nonneg, one_le_div hr]; exact hBr)
    rw [h1]
    rcases le_total A r with hAr | hAr
    · have h2 : max (A / r - 1) 0 = 0 :=
        max_eq_right (by rw [sub_nonpos, div_le_one hr]; exact hAr)
      have k : (B - r) * (2 * r) ≤ e := by
        nlinarith [sq_nonneg (B - r), mul_nonneg (sub_nonneg.2 hAr) (add_nonneg hr.le hA)]
      rw [h2, sub_zero, show B / r - 1 = (B - r) / r by field_simp,
        div_le_div_iff₀ hr (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right k hr.le]
    · have h2 : max (A / r - 1) 0 = A / r - 1 :=
        max_eq_left (by rw [sub_nonneg, one_le_div hr]; exact hAr)
      have k : (B - A) * (2 * r) ≤ e := by
        nlinarith [mul_nonneg (sub_nonneg.2 hAB) (by linarith : (0 : ℝ) ≤ B + A - 2 * r)]
      rw [h2, show B / r - 1 - (A / r - 1) = (B - A) / r by field_simp; ring,
        div_le_div_iff₀ hr (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right k hr.le]

/-- The time estimate for `max (A/r - 1) 0`: if `|A² - B²| ≤ e`, the values differ by at most
`e / (2 r²)`. -/
theorem abs_max_div_sub_one_sub_le {r A B e : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : A ^ 2 ≤ B ^ 2 + e) (h₂ : B ^ 2 ≤ A ^ 2 + e) :
    |max (A / r - 1) 0 - max (B / r - 1) 0| ≤ e / (2 * r ^ 2) := by
  rcases le_total A B with hAB | hAB
  · have hmono : max (A / r - 1) 0 ≤ max (B / r - 1) 0 :=
      max_le_max (by gcongr) le_rfl
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmono)]
    exact max_div_sub_one_sub_le hr hA hAB h₂
  · have hmono : max (B / r - 1) 0 ≤ max (A / r - 1) 0 :=
      max_le_max (by gcongr) le_rfl
    rw [abs_of_nonneg (sub_nonneg.2 hmono)]
    exact max_div_sub_one_sub_le hr hB hAB h₁

theorem cutProfile_mem_Icc {r : ℝ} (hr : 0 < r) (a : ℝ≥0∞) : cutProfile r a ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  have h : (min a (ENNReal.ofReal (2 * r))).toReal ≤ 2 * r := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right a (ENNReal.ofReal (2 * r)))
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  rw [sub_le_iff_le_add, div_le_iff₀ hr]
  linarith

theorem cutProfile_eq_zero {r : ℝ} (hr : 0 < r) {a : ℝ≥0∞} (ha : a < ENNReal.ofReal r) :
    cutProfile r a = 0 := by
  refine max_eq_right ?_
  rw [sub_nonpos, div_le_one hr]
  have h1 : min a (ENNReal.ofReal (2 * r)) ≤ ENNReal.ofReal r := (min_le_left _ _).trans ha.le
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal hr.le] at this

theorem cutProfile_eq_one {r : ℝ} (hr : 0 < r) {a : ℝ≥0∞} (ha : ENNReal.ofReal (2 * r) ≤ a) :
    cutProfile r a = 1 := by
  unfold cutProfile
  rw [min_eq_right ha, ENNReal.toReal_ofReal (by positivity),
    show 2 * r / r - 1 = 1 by field_simp; ring]
  exact max_eq_left zero_le_one

theorem continuous_cutProfile {r : ℝ} : Continuous (cutProfile r) := by
  unfold cutProfile
  have hmin : Continuous fun a : ℝ≥0∞ => min a (ENNReal.ofReal (2 * r)) :=
    continuous_id.min continuous_const
  have htr : Continuous fun a : ℝ≥0∞ => (min a (ENNReal.ofReal (2 * r))).toReal := by
    refine ENNReal.continuousOn_toReal.comp_continuous hmin fun a => ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  exact ((htr.div_const r).sub continuous_const).max continuous_const

/-- `min · c` is `1`-Lipschitz on `ℝ≥0∞`. -/
theorem min_le_min_add {a b c d : ℝ≥0∞} (h : a ≤ b + d) : min a c ≤ min b c + d := by
  rcases le_total b c with hbc | hbc
  · rw [min_eq_left hbc]
    exact (min_le_left _ _).trans h
  · rw [min_eq_right hbc]
    exact (min_le_right _ _).trans le_self_add

/-- The slice estimate for `cutProfile`: it is `1/r`-Lipschitz. -/
theorem cutProfile_lipschitz {r : ℝ} (hr : 0 < r) {a b d : ℝ≥0∞} (h₁ : a ≤ b + d)
    (h₂ : b ≤ a + d) :
    ENNReal.ofReal |cutProfile r a - cutProfile r b| ≤ ENNReal.ofReal (1 / r) * d := by
  rcases eq_or_ne d ⊤ with hd | hd
  · rw [hd, ENNReal.mul_top (by simp [hr])]
    exact le_top
  set c := ENNReal.ofReal (2 * r)
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hma : min a c ≠ ⊤ := ne_top_of_le_ne_top hc (min_le_right _ _)
  have hmb : min b c ≠ ⊤ := ne_top_of_le_ne_top hc (min_le_right _ _)
  have k₁ : (min a c).toReal ≤ (min b c).toReal + d.toReal := by
    rw [← ENNReal.toReal_add hmb hd]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hmb, hd⟩) (min_le_min_add h₁)
  have k₂ : (min b c).toReal ≤ (min a c).toReal + d.toReal := by
    rw [← ENNReal.toReal_add hma hd]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hma, hd⟩) (min_le_min_add h₂)
  have key : |cutProfile r a - cutProfile r b| ≤ 1 / r * d.toReal := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show (min a c).toReal / r - 1 - ((min b c).toReal / r - 1) =
      ((min a c).toReal - (min b c).toReal) / r by ring, abs_div, abs_of_pos hr,
      div_le_iff₀ hr, show 1 / r * d.toReal * r = d.toReal by field_simp]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc ENNReal.ofReal |cutProfile r a - cutProfile r b|
      ≤ ENNReal.ofReal (1 / r * d.toReal) := ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal (1 / r) * d := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hd]

/-- `(min · c)²` inherits a bound `a² ≤ b² + e`. -/
theorem min_sq_le_min_sq_add {a b c e : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2 + e) :
    min a c ^ 2 ≤ min b c ^ 2 + e := by
  rcases le_total b c with hbc | hbc
  · rw [min_eq_left hbc]
    exact (pow_le_pow_left₀ zero_le (min_le_left _ _) 2).trans h
  · rw [min_eq_right hbc]
    exact (pow_le_pow_left₀ zero_le (min_le_right _ _) 2).trans le_self_add

/-- The time estimate for `cutProfile`: it is `1/(2r²)`-Lipschitz as a function of `a²`. -/
theorem cutProfile_time {r e : ℝ} (hr : 0 < r) (he : 0 ≤ e) {a b : ℝ≥0∞}
    (h₁ : a ^ 2 ≤ b ^ 2 + ENNReal.ofReal e) (h₂ : b ^ 2 ≤ a ^ 2 + ENNReal.ofReal e) :
    |cutProfile r a - cutProfile r b| ≤ e / (2 * r ^ 2) := by
  set c := ENNReal.ofReal (2 * r)
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hma : min a c ≠ ⊤ := ne_top_of_le_ne_top hc (min_le_right _ _)
  have hmb : min b c ≠ ⊤ := ne_top_of_le_ne_top hc (min_le_right _ _)
  have conv : ∀ {x y : ℝ≥0∞}, x ≠ ⊤ → y ≠ ⊤ → x ^ 2 ≤ y ^ 2 + ENNReal.ofReal e →
      x.toReal ^ 2 ≤ y.toReal ^ 2 + e := by
    intro x y hx hy hxy
    have hy2 : y ^ 2 + ENNReal.ofReal e ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top hy, ENNReal.ofReal_ne_top⟩
    have := ENNReal.toReal_mono hy2 hxy
    rwa [ENNReal.toReal_add (ENNReal.pow_ne_top hy) ENNReal.ofReal_ne_top,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal he] at this
  exact abs_max_div_sub_one_sub_le hr ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (conv hma hmb (min_sq_le_min_sq_add h₁)) (conv hmb hma (min_sq_le_min_sq_add h₂))

/-- Monotonicity of `IsSmoothWithGradientTimeBounds` in the bounds. -/
theorem IsSmoothWithGradientTimeBounds.mono {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlowSpacetime I 𝓜} {f : 𝓜 → ℝ} {Cx Ct Cx' Ct' : ℝ}
    (h : IsSmoothWithGradientTimeBounds 𝓢 f Cx Ct) (hx : Cx ≤ Cx') (ht : Ct ≤ Ct') :
    IsSmoothWithGradientTimeBounds 𝓢 f Cx' Ct' := by
  intro φ hφ p
  obtain ⟨h1, h2, h3⟩ := h φ hφ p
  exact ⟨h1, fun g hg hgf => (h2 g hg hgf).trans hx,
    fun w W hW hw hwf => (h3 w W hW hw hwf).trans ht⟩

/-! ## The cutoff `h(Rad)` on the regular part -/

section Assembly

variable {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)

/-- **`h(Rad)` is locally `1/r`-Lipschitz on chart slices**: the slice map of a regular chart is
a local isometry and `Rad` is `1`-Lipschitz on slices. -/
theorem cutProfile_chart_slice_lipschitz {T : ℝ}
    (hbefore : ∀ x : F.regularPart, ((x : F.SpaceTime).time : ℝ) < T)
    {Rad : F.SpaceTime → ℝ≥0∞}
    (hlip : ∀ t : I, (t : ℝ) < T → ∀ x y : F.Slice t,
      Rad (⟨t, x⟩ : F.SpaceTime) ≤ Rad (⟨t, y⟩ : F.SpaceTime) + edist x y)
    {r : ℝ} (hr : 0 < r) :
    ∀ φ ∈ (F.regularPartSpacetime hI hIn hcompat).atlas, ∀ (t : φ.times) (y : φ.Carrier),
      ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U,
        ENNReal.ofReal |cutProfile r (Rad (φ (a, t)).val) - cutProfile r (Rad (φ (b, t)).val)| ≤
          ENNReal.ofReal (1 / r) * riemannianEDistOf (I := 𝓡 φ.dim) (φ.metric t) a b := by
  rintro _ ⟨ψ, rfl⟩ t y
  let tt : ψ.times := ⟨t, ψ.openTimes_subset t.2⟩
  obtain ⟨U, hU, hiso⟩ := ψ.localIsometry tt y
  refine ⟨U, hU, fun a ha b hb => ?_⟩
  have ht : (t : ℝ) < T := hbefore (ψ.toRegularPartChart (a, t))
  have hd := hiso a ha b hb
  have hab := hiso b hb a ha
  let t' : I := ⟨t, ψ.times_subset (ψ.openTimes_subset t.2)⟩
  have l1 := hlip t' ht (ψ.slice tt a) (ψ.slice tt b)
  have l2 := hlip t' ht (ψ.slice tt b) (ψ.slice tt a)
  rw [hd] at l1
  rw [hab, riemannianEDistOf_comm (ψ.metric tt) b a] at l2
  exact cutProfile_lipschitz hr l1 l2

/-- **`h(Rad)` is `Cn/(2r²)`-Lipschitz along chart lines**: a chart line is a worldline over the
chart interval, which lies before `T`. -/
theorem cutProfile_chart_time_lipschitz {T : ℝ}
    (hbefore : ∀ x : F.regularPart, ((x : F.SpaceTime).time : ℝ) < T)
    {Rad : F.SpaceTime → ℝ≥0∞} {Cn : ℝ≥0}
    (hwl : ∀ {W : Set ℝ}, W.OrdConnected → W ⊆ Iio T →
      ∀ γ : ℝ → F.regularPart, (F.regularPartSpacetime hI hIn hcompat).IsWorldlineOn γ W →
        ∀ s t : W, Rad (γ s).val ^ (2 : ℕ) ≤ Rad (γ t).val ^ (2 : ℕ) + (Cn : ℝ≥0∞) * edist s t)
    {r : ℝ} (hr : 0 < r) :
    ∀ φ ∈ (F.regularPartSpacetime hI hIn hcompat).atlas, ∀ (y : φ.Carrier) (s t : φ.times),
      |cutProfile r (Rad (φ (y, s)).val) - cutProfile r (Rad (φ (y, t)).val)| ≤
        Cn / (2 * r ^ 2) * |(s : ℝ) - t| := by
  intro φ hφ y s t
  classical
  let γ : ℝ → F.regularPart := fun x => if hx : x ∈ φ.times then φ (y, ⟨x, hx⟩) else φ (y, s)
  have hγ : ∀ x : φ.times, γ x = φ (y, x) := fun x => by simp [γ, x.2]
  have hW : φ.times ⊆ Iio T := fun x hx => by
    have h := hbefore (φ (y, ⟨x, hx⟩))
    rwa [show ((φ (y, ⟨x, hx⟩) : F.SpaceTime).time : ℝ) = x from φ.time_toFun _] at h
  have hwline : (F.regularPartSpacetime hI hIn hcompat).IsWorldlineOn γ φ.times := fun x _ =>
    ⟨φ, hφ, y, Filter.eventually_of_mem self_mem_nhdsWithin fun z hz =>
      ⟨hz, by simp [γ, hz]⟩⟩
  have h1 := hwl φ.ordConnected_times hW γ hwline s t
  have h2 := hwl φ.ordConnected_times hW γ hwline t s
  rw [hγ, hγ] at h1 h2
  have hst : (Cn : ℝ≥0∞) * edist s t = ENNReal.ofReal ((Cn : ℝ) * |(s : ℝ) - t|) := by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, ENNReal.ofReal_mul Cn.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  have hts : (Cn : ℝ≥0∞) * edist t s = ENNReal.ofReal ((Cn : ℝ) * |(s : ℝ) - t|) := by
    rw [edist_comm, hst]
  rw [hst] at h1
  rw [hts] at h2
  calc |cutProfile r (Rad (φ (y, s)).val) - cutProfile r (Rad (φ (y, t)).val)|
      ≤ (Cn : ℝ) * |(s : ℝ) - t| / (2 * r ^ 2) := cutProfile_time hr (by positivity) h1 h2
    _ = Cn / (2 * r ^ 2) * |(s : ℝ) - t| := by ring

end Assembly

/-- **The smoothing step of Lemma 15.27(b) on a metric flow whose regular points lie before
`T`** (Bamler III, l.4980), over the smoothing and composition children. -/
theorem thm1560CutoffSmoothing_of_children
    (hsmooth : SpacetimeLipschitzSmoothingStatement.{u})
    (hcomp : SmoothGradientTimeBoundsCompStatement.{u}) :
    Thm1560CutoffSmoothingStatement.{u} := by
  intro Cn
  obtain ⟨ψ, K, hK, hψ, hψ', hψ01, hψ0, hψ1⟩ := exists_cutoff_profile
  refine ⟨K * (2 + Cn), by positivity, ?_⟩
  intro I F hI hIn hcompat T hbefore Rad hcont hlip hwl r hr
  have : SecondCountableTopology F.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected hI hIn
  let u : F.regularPart → ℝ := fun z => cutProfile r (Rad z.val)
  have hucont : Continuous u := continuous_cutProfile.comp
    (hcont.comp_continuous continuous_subtype_val fun z => hbefore z)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (1 / 8) (min (1 / r) (1 / r ^ 2)) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ8 : δ ≤ 1 / 8 := hδdef ▸ min_le_left _ _
  have hδr : δ ≤ 1 / r := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδr2 : δ ≤ 1 / r ^ 2 := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨v, hvu, hv⟩ := hsmooth (F.regularPartSpacetime hI hIn hcompat) u (1 / r)
    (Cn / (2 * r ^ 2)) (by positivity) (by positivity) hucont
    (cutProfile_chart_slice_lipschitz F hI hIn hcompat hbefore hlip hr)
    (cutProfile_chart_time_lipschitz F hI hIn hcompat hbefore hwl hr) δ hδ
  have hCn : (0 : ℝ) ≤ Cn := Cn.coe_nonneg
  refine ⟨ψ ∘ v, fun z => hψ01 _, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨hbefore z, ?_⟩
    by_contra hlt
    have hu0 : u z = 0 := cutProfile_eq_zero hr (not_le.1 hlt)
    have hvz : v z ≤ 1 / 4 := by
      have h := (abs_le.1 (hvu z)).2
      rw [hu0, sub_zero] at h
      linarith
    have : (ψ ∘ v) z = 0 := hψ0 _ hvz
    linarith
  · intro z _ h2
    have hu1 : u z = 1 := cutProfile_eq_one hr h2
    have hvz : 3 / 4 ≤ v z := by
      have h := (abs_le.1 (hvu z)).1
      rw [hu1] at h
      linarith
    exact hψ1 _ hvz
  · refine (hcomp (F.regularPartSpacetime hI hIn hcompat) v _ _ ψ K (by linarith) hψ hψ'
      hv).mono ?_ ?_
    · calc K * (1 / r + δ) ≤ K * ((2 + Cn) / r) := by
            gcongr
            rw [show (2 + (Cn : ℝ)) / r = 1 / r + 1 / r + Cn / r by ring]
            have : 0 ≤ (Cn : ℝ) / r := by positivity
            linarith
        _ = K * (2 + Cn) / r := by ring
    · calc K * (Cn / (2 * r ^ 2) + δ) ≤ K * ((2 + Cn) / r ^ 2) := by
            gcongr
            rw [show (2 + (Cn : ℝ)) / r ^ 2 = 1 / r ^ 2 + 1 / r ^ 2 + Cn / r ^ 2 / 2 +
              Cn / r ^ 2 / 2 by ring, show (Cn : ℝ) / (2 * r ^ 2) = Cn / r ^ 2 / 2 by ring]
            have : 0 ≤ (Cn : ℝ) / r ^ 2 := by positivity
            linarith
        _ = K * (2 + Cn) / r ^ 2 := by ring

end RicciFlow.Bamler.Structure
