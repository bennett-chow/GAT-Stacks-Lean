/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.TangentialDivergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # First variation of straight weighted networks at a junction

Source: Differential Geometry Stacks Project, Geometric Measure Theory, `junctions.html`
(`#balance`, `#rays`, `#junction-law`, `#angle-derivation`, `#weighted-balance`, `#three`).

Let `E` be a real inner product space. A straight segment from `p` to `q` has unit direction
`u = (q - p)/|q - p|` and tangent line `L = ℝ u`. For a `C¹` field `X`, the tangential
divergence of `X` along `L` (`plane-jacobian#theorem`) is `div_L DX = ⟨DX u, u⟩`.

* **Segment** (`#balance`). Along `t ↦ p + t u` the integrand is the `t`-derivative of
  `⟨X(p + t u), u⟩`, so `∫₀^{|q-p|} ⟨DX(p + t u) u, u⟩ dt = ⟨X q, u⟩ - ⟨X p, u⟩`. The endpoint
  coefficients are the outward conormals: `u` at `q` and `-u` at `p`.
* **Junction law** (`#junction-law`). For rays `t ↦ t uᵢ`, `t > 0`, with unit directions `uᵢ`
  and real weights `aᵢ` (a varifold when all `aᵢ ≥ 0`; for signed weights, a linear
  combination of first variations), the first variation
  `δV(X) = ∑ᵢ aᵢ ∫₀^∞ div_{ℝuᵢ} DX(t uᵢ) dt` of a compactly supported `C¹` field is
  `δV(X) = -⟨X(0), ∑ᵢ aᵢ uᵢ⟩`: far endpoints leave the support of `X`. The junction is
  stationary (`δV(X) = 0` for all such `X`) exactly when `∑ᵢ aᵢ uᵢ = 0`.
* **Weighted angles** (`#weighted-balance`). The ray `(-1, 0)` of weight `w` and the rays
  `(cos α, ± sin α)` of weight one have weighted sum `(2 cos α - w, 0)`; they balance exactly
  when `2 cos α = w`. For `α ∈ [0, π]`: `w = 1` gives `α = π/3` (`120°` between the unit rays),
  `w = √2` gives `α = π/4` (a right angle), `w = 2` gives `α = 0`, and no `α` balances `w > 2`.
* **Three directions** (`#three`). If `a, b > 0`, `u, v, w` are unit vectors and
  `a u + b v + c w = 0`, then `⟨u, v⟩ = (c² - a² - b²)/(2ab)`; for `c > 0` this forces
  `|a - b| ≤ c ≤ a + b`; equal weights give `⟨u, v⟩ = -1/2`. In the plane the triangle
  inequalities are also sufficient.
-/

namespace RicciFlow.MeasureTheory.WeightedJunction

open scoped RealInnerProductSpace
open RicciFlow.MeasureTheory.TangentialDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Along the line `s ↦ p + s u`, the function `s ↦ ⟨X(p + s u), u⟩` has derivative
`⟨DX(p + s u) u, u⟩` (chain rule; `u` is constant). Only differentiability of `X` is used. -/
theorem hasDerivAt_inner_line {X : E → E} (hX : ContDiff ℝ 1 X) (p u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪X (p + s • u), u⟫) ⟪fderiv ℝ X (p + t • u) u, u⟫ t := by
  have hline : HasDerivAt (fun s : ℝ => p + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add p
  have hc := (hX.differentiable one_ne_zero (p + t • u)).hasFDerivAt.comp_hasDerivAt t hline
  simpa using hc.inner ℝ (hasDerivAt_const t u)

/-- **Endpoint terms of a segment** (`junctions#balance`). Let `X` be `C¹`, `p, q ∈ E`, and
`u = |q - p|⁻¹ (q - p)` the unit direction from `p` to `q` (`u = 0` if `p = q`). Then
`∫₀^{|q-p|} ⟨DX(p + t u) u, u⟩ dt = ⟨X q, u⟩ - ⟨X p, u⟩`. For `p ≠ q` the integrand is the
tangential divergence of `X` along the segment (`inner_eq_tangentialDivergence_span`), so the
first variation of the unit-weight segment is `⟨X q, u⟩ + ⟨X p, -u⟩`: outward conormal `u` at
`q` and `-u` at `p`. Continuity of `DX` makes the integrand integrable. -/
theorem integral_segment_eq {X : E → E} (hX : ContDiff ℝ 1 X) (p q : E) :
    ∫ t in (0 : ℝ)..‖q - p‖,
      ⟪fderiv ℝ X (p + t • (‖q - p‖⁻¹ • (q - p))) (‖q - p‖⁻¹ • (q - p)),
        ‖q - p‖⁻¹ • (q - p)⟫ =
      ⟪X q, ‖q - p‖⁻¹ • (q - p)⟫ - ⟪X p, ‖q - p‖⁻¹ • (q - p)⟫ := by
  set u := ‖q - p‖⁻¹ • (q - p) with hu
  have hq : p + ‖q - p‖ • u = q := by
    rcases eq_or_ne q p with h | h
    · subst h
      simp
    · rw [hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)), one_smul,
        add_sub_cancel]
  have hDX : Continuous (fderiv ℝ X) := hX.continuous_fderiv one_ne_zero
  have hcont : Continuous fun t : ℝ => ⟪fderiv ℝ X (p + t • u) u, u⟫ :=
    ((hDX.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).inner continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => ⟪X (p + s • u), u⟫) (fun t _ => hasDerivAt_inner_line hX p u t)
    (hcont.intervalIntegrable 0 ‖q - p‖)
  rw [h]
  simp only [hq, zero_smul, add_zero]

/-- **The integrand is the tangential divergence** (bridge to `plane-jacobian#theorem`). For a
unit vector `u` and a linear map `B`, the tangential divergence of `B` along the line `ℝ u` is
`⟨B u, u⟩`. The unit length is used to write the orthogonal projection onto `ℝ u` as
`w ↦ ⟨u, w⟩ u`; the divergence is then the trace of the rank-one map `w ↦ ⟨u, B w⟩ u`. -/
theorem inner_eq_tangentialDivergence_span [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E) {u : E}
    (hu : ‖u‖ = 1) : ⟪B u, u⟫ = tangentialDivergence (ℝ ∙ u) B := by
  have h : ((ℝ ∙ u).starProjection : E →ₗ[ℝ] E) ∘ₗ B = ((innerₛₗ ℝ u) ∘ₗ B).smulRight u := by
    ext w
    simp [Submodule.starProjection_singleton, hu]
  rw [tangentialDivergence_eq_trace_starProjection, h, LinearMap.trace_smulRight,
    LinearMap.comp_apply, innerₛₗ_apply_apply, real_inner_comm]

/-- **First variation of a weighted fan of rays** (`junctions#rays`). The rays are
`t ↦ t uᵢ`, `t > 0`, from the origin, with directions `uᵢ` and constant real weights `aᵢ`.
For a field `X`, the expression is `∑ᵢ aᵢ ∫₀^∞ div_{ℝ uᵢ} DX(t uᵢ) dt`, where `div_{ℝ uᵢ}`
is the tangential divergence along the line `ℝ uᵢ`. When every `aᵢ ≥ 0` (the page assumes
positive weights) this is the first variation `δV(X) = ∫ div_S DX dμ_V` of the varifold
`V = ∑ᵢ aᵢ H¹⌞(ray i)`, in the unit-speed parametrization of each ray (for unit `uᵢ`). For
arbitrary real weights it is only the corresponding linear combination of the first variations
of the unit-weight rays: a single negative weight would give a ray of negative mass, which is
not a varifold. The definition and the theorems below allow all real weights. The integral is
the Lebesgue integral over `(0, ∞)`. For a compactly supported `C¹` field, the function
`t ↦ div_{ℝ uᵢ} DX(t uᵢ)` on the whole parameter line `ℝ` is continuous with compact support,
and the integral restricts it to `t > 0`. -/
noncomputable def firstVariation [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (u : ι → E) (X : E → E) : ℝ :=
  ∑ i, a i * ∫ t in Set.Ioi (0 : ℝ),
    tangentialDivergence (ℝ ∙ u i) (fderiv ℝ X (t • u i) : E →ₗ[ℝ] E)

/-- One ray: for `X` compactly supported and `C¹`, `∫₀^∞ ⟨DX(t u) u, u⟩ dt = -⟨X 0, u⟩`. The
integrand is the derivative of `g(t) = ⟨X(t u), u⟩`, which is `C¹` and has compact support
(the ray `t ↦ t u` is a closed embedding when `u ≠ 0`, and `g = 0` when `u = 0`); the far end
contributes nothing, leaving `-g(0)`. -/
theorem integral_ray_eq {X : E → E} (hX : ContDiff ℝ 1 X) (hXc : HasCompactSupport X) (u : E) :
    ∫ t in Set.Ioi (0 : ℝ), ⟪fderiv ℝ X (t • u) u, u⟫ = -⟪X 0, u⟫ := by
  set g : ℝ → ℝ := fun s => ⟪X (s • u), u⟫ with hg
  have hderiv : ∀ t, HasDerivAt g ⟪fderiv ℝ X (t • u) u, u⟫ t := by
    intro t
    simpa using hasDerivAt_inner_line hX 0 u t
  have hgc : ContDiff ℝ 1 g := (hX.comp (contDiff_id.smul contDiff_const)).inner ℝ contDiff_const
  have hgs : HasCompactSupport g := by
    rcases eq_or_ne u 0 with h | h
    · have h0 : g = 0 := by
        funext s
        simp [hg, h]
      rw [h0]
      exact HasCompactSupport.zero
    · have h1 : HasCompactSupport (X ∘ fun s : ℝ => s • u) :=
        hXc.comp_isClosedEmbedding (isClosedEmbedding_smul_left h)
      exact h1.mono fun s hs h0 => hs (by simp [hg, show X (s • u) = 0 from h0])
  have hint := hgs.integral_Ioi_deriv_eq hgc 0
  have hd : deriv g = fun t => ⟪fderiv ℝ X (t • u) u, u⟫ := funext fun t => (hderiv t).deriv
  rw [hd] at hint
  rw [hint, hg]
  simp only [zero_smul]

/-- **Junction law** (`junctions#junction-law`). For unit directions `uᵢ`, real weights `aᵢ`
and a compactly supported `C¹` field `X`, `δV(X) = -⟨X(0), ∑ᵢ aᵢ uᵢ⟩`. The unit length turns
each tangential divergence into `⟨DX u, u⟩` (`inner_eq_tangentialDivergence_span`); compact
support kills the far endpoint term of each ray (`integral_ray_eq`). The coefficient of `X(0)`
in each ray's term is its outward conormal `-uᵢ`. -/
theorem firstVariation_eq [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (a : ι → ℝ)
    {u : ι → E} (hu : ∀ i, ‖u i‖ = 1) {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXc : HasCompactSupport X) :
    firstVariation a u X = -⟪X 0, ∑ i, a i • u i⟫ := by
  have hray : ∀ i, ∫ t in Set.Ioi (0 : ℝ),
      tangentialDivergence (ℝ ∙ u i) (fderiv ℝ X (t • u i) : E →ₗ[ℝ] E) = -⟪X 0, u i⟫ := by
    intro i
    rw [← integral_ray_eq hX hXc (u i)]
    congr 1
    funext t
    exact (inner_eq_tangentialDivergence_span _ (hu i)).symm
  simp only [firstVariation, hray, inner_sum, real_inner_smul_right, mul_neg,
    Finset.sum_neg_distrib]

/-- **Stationarity** (`junctions#rays`). The fan of rays with unit directions `uᵢ` and weights
`aᵢ` is stationary, `δV(X) = 0` for all compactly supported `C¹` fields `X`, exactly when
`∑ᵢ aᵢ uᵢ = 0`. For the forward direction test with `X(y) = φ(y) s`, where `s = ∑ᵢ aᵢ uᵢ` and
`φ` is a smooth bump equal to `1` near `0`: then `δV(X) = -|s|²`. -/
theorem stationary_iff [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (a : ι → ℝ)
    {u : ι → E} (hu : ∀ i, ‖u i‖ = 1) :
    (∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → firstVariation a u X = 0) ↔
      ∑ i, a i • u i = 0 := by
  constructor
  · intro h
    set s := ∑ i, a i • u i with hs
    let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
    have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    have hX : ContDiff ℝ 1 (fun y => φ y • s) := φ.contDiff.smul contDiff_const
    have hXc : HasCompactSupport (fun y => φ y • s) :=
      φ.hasCompactSupport.mono fun y hy h0 => hy (by simp [show φ y = 0 from h0])
    have h0 := h _ hX hXc
    rw [firstVariation_eq a hu hX hXc] at h0
    simp only [hφ0, one_smul] at h0
    exact inner_self_eq_zero.mp (neg_eq_zero.mp h0)
  · intro h X hX hXc
    rw [firstVariation_eq a hu hX hXc, h, inner_zero_right, neg_zero]

/-- The weighted sum of three rays in the plane (`junctions#angle-derivation`): the ray
`(-1, 0)` with weight `w`, and the two unit rays `(cos α, sin α)`, `(cos α, -sin α)` with
weight one, making angles `±α` with the horizontal (opening angle `2α` between them). -/
noncomputable def threeRaySum (w α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  w • !₂[-1, 0] + !₂[Real.cos α, Real.sin α] + !₂[Real.cos α, -Real.sin α]

/-- The vertical components cancel: the weighted sum is `(2 cos α - w, 0)`. -/
theorem threeRaySum_eq (w α : ℝ) : threeRaySum w α = !₂[2 * Real.cos α - w, 0] := by
  ext i
  fin_cases i
  · simp [threeRaySum]
    ring
  · simp [threeRaySum]

/-- **Balance of the weighted triple** (`junctions#weighted-balance`). The three rays with
weights `w, 1, 1` balance, i.e. by `stationary_iff` form a stationary junction, exactly when
`2 cos α = w`. -/
theorem threeRaySum_eq_zero_iff (w α : ℝ) : threeRaySum w α = 0 ↔ 2 * Real.cos α = w := by
  rw [threeRaySum_eq]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp at h0
    linarith
  · intro h
    ext i
    fin_cases i <;> simp [h]

/-- Equal weights (`w = 1`): for `α ∈ [0, π]` the triple balances exactly at `α = π/3`, so the
two unit rays meet at `120°`. The restriction to `[0, π]`, where `cos` is injective, is used. -/
theorem threeRaySum_one_eq_zero_iff {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    threeRaySum 1 α = 0 ↔ α = Real.pi / 3 := by
  rw [threeRaySum_eq_zero_iff]
  have hπ : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  constructor
  · intro h
    exact Real.injOn_cos hα hπ (by rw [Real.cos_pi_div_three]; linarith)
  · rintro rfl
    rw [Real.cos_pi_div_three]
    norm_num

/-- Weight `w = √2`: for `α ∈ [0, π]` the triple balances exactly at `α = π/4`, so the two unit
rays meet at a right angle. -/
theorem threeRaySum_sqrt_two_eq_zero_iff {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    threeRaySum (√2) α = 0 ↔ α = Real.pi / 4 := by
  rw [threeRaySum_eq_zero_iff]
  have hπ : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  constructor
  · intro h
    exact Real.injOn_cos hα hπ (by rw [Real.cos_pi_div_four]; linarith)
  · rintro rfl
    rw [Real.cos_pi_div_four]
    ring

/-- Weight `w = 2`: for `α ∈ [0, π]` the triple balances exactly at `α = 0`; the two unit rays
coincide and, with the left ray, form a line of multiplicity two. -/
theorem threeRaySum_two_eq_zero_iff {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    threeRaySum 2 α = 0 ↔ α = 0 := by
  rw [threeRaySum_eq_zero_iff]
  have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  constructor
  · intro h
    exact Real.injOn_cos hα h0 (by rw [Real.cos_zero]; linarith)
  · rintro rfl
    rw [Real.cos_zero]
    norm_num

/-- A left weight `w > 2` cannot be balanced by two unit rays: `2 cos α ≤ 2 < w`. -/
theorem threeRaySum_ne_zero_of_two_lt {w : ℝ} (hw : 2 < w) (α : ℝ) : threeRaySum w α ≠ 0 := by
  intro h
  rw [threeRaySum_eq_zero_iff] at h
  linarith [Real.cos_le_one α]

/-- The squared identity behind `junctions#three`: if `u, v, w` are unit vectors and
`a u + b v + c w = 0`, then `a² + 2ab⟨u, v⟩ + b² = |a u + b v|² = |c w|² = c²`. -/
theorem sq_identity_of_balanced {a b c : ℝ} {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (h : a • u + b • v + c • w = 0) :
    a ^ 2 + 2 * a * b * ⟪u, v⟫ + b ^ 2 = c ^ 2 := by
  have h1 : a • u + b • v = -(c • w) := eq_neg_of_add_eq_zero_left h
  have h2 : ‖a • u + b • v‖ ^ 2 = c ^ 2 := by
    rw [h1, norm_neg, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
  have h3 : ‖a • u + b • v‖ ^ 2 = a ^ 2 + 2 * a * b * ⟪u, v⟫ + b ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, real_inner_smul_left,
      real_inner_smul_right, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    ring
  rw [← h3, h2]

/-- **Angle between two of three balanced directions** (`junctions#three`). For weights
`a, b > 0` (used to divide by `2ab`), any real `c`, and unit vectors with
`a u + b v + c w = 0`: `⟨u, v⟩ = (c² - a² - b²)/(2ab)`. -/
theorem inner_eq_of_balanced {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) {u v w : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : a • u + b • v + c • w = 0) :
    ⟪u, v⟫ = (c ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) := by
  have h4 := sq_identity_of_balanced hu hv hw h
  rw [eq_div_iff (by positivity)]
  linear_combination h4

/-- **Triangle inequalities for balanced weights** (`junctions#three`). If `a, b, c > 0` and
unit vectors satisfy `a u + b v + c w = 0`, then `|a - b| ≤ c ≤ a + b`. This is
`-1 ≤ ⟨u, v⟩ ≤ 1` (Cauchy–Schwarz) in the squared identity; `ab > 0` gives the direction of
the inequalities and `c > 0` lets us take square roots. -/
theorem triangle_of_balanced {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {u v w : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : a • u + b • v + c • w = 0) :
    |a - b| ≤ c ∧ c ≤ a + b := by
  have k := sq_identity_of_balanced hu hv hw h
  have hx := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at hx
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have hab : 0 < a * b := mul_pos ha hb
  have e1 : c ^ 2 ≤ (a + b) ^ 2 := by nlinarith [mul_nonneg hab.le (sub_nonneg.mpr hx2)]
  have e2 : (a - b) ^ 2 ≤ c ^ 2 := by
    nlinarith [mul_nonneg hab.le (by linarith : (0 : ℝ) ≤ 1 + ⟪u, v⟫)]
  constructor
  · rw [← sq_le_sq₀ (abs_nonneg _) hc.le, sq_abs]
    exact e2
  · exact (sq_le_sq₀ hc.le (by linarith)).mp e1

/-- **Three equal weights** (`junctions#three`). Unit vectors with `u + v + w = 0` satisfy
`⟨u, v⟩ = -1/2`: the angle between them is `120°`. -/
theorem inner_eq_neg_half_of_add_add_eq_zero {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (h : u + v + w = 0) : ⟪u, v⟫ = -1 / 2 := by
  have h1 : (1 : ℝ) • u + (1 : ℝ) • v + (1 : ℝ) • w = 0 := by simpa using h
  rw [inner_eq_of_balanced one_pos one_pos hu hv hw h1]
  norm_num

/-- **Which weights balance** (`junctions#three`). For `a, b, c > 0`, there are unit vectors
`u, v, w` in the plane with `a u + b v + c w = 0` exactly when `|a - b| ≤ c ≤ a + b`. For the
converse take `u = e₁`, `v = (k, √(1 - k²))` with `k = (c² - a² - b²)/(2ab) ∈ [-1, 1]` (this is
where the two inequalities are used), and `w = -(a u + b v)/c`; the squared identity
`|a u + b v|² = a² + 2abk + b² = c²` makes `w` a unit vector. -/
theorem exists_balanced_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∃ u v w : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      a • u + b • v + c • w = 0) ↔ |a - b| ≤ c ∧ c ≤ a + b := by
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, h⟩
    exact triangle_of_balanced ha hb hc hu hv hw h
  · rintro ⟨h1, h2⟩
    set k := (c ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) with hk
    have hab : 0 < 2 * a * b := by positivity
    have e1 : c ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    have e2 : (a - b) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs (a - b)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hk1 : k ≤ 1 := by
      rw [hk, div_le_one hab]
      nlinarith
    have hk2 : -1 ≤ k := by
      rw [hk, le_div_iff₀ hab]
      nlinarith
    have hk3 : 0 ≤ 1 - k ^ 2 := by nlinarith
    have hkc : a ^ 2 + 2 * a * b * k + b ^ 2 = c ^ 2 := by
      rw [hk]
      field_simp
      ring
    have hu : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      simp
    have hv : ‖(!₂[k, √(1 - k ^ 2)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      simp [Real.sq_sqrt hk3]
    have huv : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[k, √(1 - k ^ 2)]⟫ = k := by
      simp [PiLp.inner_apply]
    have hs : ‖a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + b • !₂[k, √(1 - k ^ 2)]‖ = c := by
      have hsq : ‖a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + b • !₂[k, √(1 - k ^ 2)]‖ ^ 2
          = c ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, real_inner_smul_left,
          real_inner_smul_right, huv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, ← hkc]
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hc.le]
    refine ⟨!₂[1, 0], !₂[k, √(1 - k ^ 2)],
      -c⁻¹ • (a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + b • !₂[k, √(1 - k ^ 2)]),
      hu, hv, ?_, ?_⟩
    · rw [norm_smul, hs, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos hc,
        inv_mul_cancel₀ hc.ne']
    · rw [smul_smul, mul_neg, mul_inv_cancel₀ hc.ne', neg_smul, one_smul, add_neg_cancel]

end RicciFlow.MeasureTheory.WeightedJunction
