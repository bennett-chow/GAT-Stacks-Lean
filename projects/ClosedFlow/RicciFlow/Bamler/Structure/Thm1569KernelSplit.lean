/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SelfSimilar
import RicciFlow.Bamler.Structure.Thm1560KernelTimeDerivProof

/-! # Theorem 15.69, (15.71): the kernel node `hK` split into a weak identity and continuity

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), identity (15.71) `eq_K_dt_nab_f_invariance` (l.5589),
proof l.5615–5723 (J688).

The proof of (15.71) has two stages. The analytic core (l.5615–5722) produces, for `x₁ ∈ ℛ_{t₁}`
and every `u^∞ ∈ C_c^∞(ℛ_{t₀})`, `t₀ < t₁`, the tested identity
`∫ u^∞ (x) [(τ∂_𝔱 - τ∇f)_{x₁} K(x₁; x) + (τ∂_𝔱 - τ∇f)_x K(x₁; x) - (n/2) K(x₁; x)] dg_{t₀} = 0`
(last line of the display l.5710–5722, moved to one side). The last sentence (l.5723, "since
`u^∞` was arbitrary") is the fundamental lemma, which needs the bracket to be continuous in `x`.

## Results

* `thm1569KernelDefect`: left side minus right side of `Thm1569KernelIdentity`, as a function of
  the two chart points.
* `thm1569Kernel_of_children : Thm1569KernelStatement E` over the two children below
  (composition only: the fundamental lemma `eq_zero_of_forall_integral_mul_eq_zero` on the whole
  chart carrier).
* Refinement: `thm1569Kernel_of_leaves : Thm1569KernelStatement E` over the four leaves
  (K-W-L) `Thm1569KernelWeakLeftStatement` (analytic core, l.5615–5716),
  (K-W-R) `Thm1569KernelWeakRightStatement` (integration by parts, l.5716–5722),
  (K-C-L) `Thm1569KernelDefectLeftContinuousStatement`,
  (K-C-R) `Thm1569KernelDefectRightContinuousStatement`; the defect is the sum of the two sides
  (`thm1569KernelDefect_eq_add`), (K-W) is `thm1569KernelWeak_of_sides`, (K-C) is
  `thm1569KernelDefectContinuous_of_sides`.

## Children (both are consequences of `Thm1569KernelStatement`, which J678 read as true)

* (K-W) `Thm1569KernelWeakStatement` (l.5615–5722; est. 600+ lines, split again): the tested
  identity in one regular chart `c₀` at an interior time `s₀ < s₁ < 0`. Planned sub-steps:
  (K-W1) row heat flows `u''ⁱ_h` with `(τ∂_t - τ∇fᵢ)u''ⁱ_h + τ∂_h u''ⁱ_h = 0` at `t = h`
  converging to `u''^∞_h = ∫ u''^∞_h K(·; x) dg_h(x)` (l.5617–5625, as in Thm 15.60);
  (K-W2) the commutator `□((τ∂_t - τ∇fᵢ)u'') = (2τRic + 2τ∇²fᵢ - g)·∇²u'' - ∇□(τfᵢ)·∇u''`
  (l.5626–5633, a row computation); (K-W3) the first error term `→ 0` from the row `L²`
  soliton defect and `∫∫ |∇²u''|² ≤ ∫ |∇u''|²` (l.5634–5648); (K-W4) the Claim (l.5655–5705:
  Perelman's `w ≤ 0`, `□*(wv) ≤ 0`, the `L²` bound `eq_nab_f_4_bound_special`); (K-W5) limit
  passage to `τ(h)∂_h u''^∞ + (τ∂_t - τ∇f)u''^∞ = 0` (l.5707–5709); (K-W6) the integration by
  parts of l.5710–5722 on `ℛ_{t₀}`, using `Δf = n/2τ - R - ...` from (15.70) (the conjugate
  heat equation for `K(x₁; ·)` is `hasDerivAt_chartValue_kernel_right_eq`).
* (K-C) `Thm1569KernelDefectContinuousStatement` (Bamler II Thm 9.12(f); est. 150–250 lines):
  `p ↦ thm1569KernelDefect … p₁ p` is continuous on the chart carrier. Ingredients: joint
  smoothness of `K` on `ℛ × ℛ` (`contMDiffOn_regularPartHeatKernel_chartProd`,
  `continuous_deriv_chartValue_kernel_left`, `hasDerivAt_chartValue_kernel_right_eq`), and for the
  `∇f` terms smoothness of `-log K(x₀; ·)` on `ℛ_{s₀}`, i.e. `K(x₀; ·) > 0` there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **The defect of (15.71)** at `x₁ = c₁(p₁, s₁)`, `x = c₀(p₀, s₀)`: the left side of
`Thm1569KernelIdentity` minus `(n/2) K(x₁; x)`, with `τ = 𝔱(x₀) - 𝔱(·)` at each point. -/
def thm1569KernelDefect {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₁ c₀ : F.RegularChart) {s₁ s₀ : ℝ} (h₁ : s₁ ∈ interior c₁.times)
    (h₀ : s₀ ∈ interior c₀.times) (p₁ : c₁.Carrier) (p₀ : c₀.Carrier) : ℝ :=
  (((x₀.time : ℝ) - s₁) * (deriv (fun σ => c₁.chartValue
        (fun z => F.regularPartHeatKernel z (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩)))
        σ p₁) s₁ -
      (c₁.metric s₁).inner p₁
        (gradientFun (c₁.metric s₁) (fun q => thm1569Potential F n x₀
          (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁)
        (gradientFun (c₁.metric s₁) (fun q => F.regularPartHeatKernel
          (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
          (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩))) p₁)) +
    ((x₀.time : ℝ) - s₀) * (deriv (fun σ => c₀.chartValue
        (fun z => F.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)) z)
        σ p₀) s₀ -
      (c₀.metric s₀).inner p₀
        (gradientFun (c₀.metric s₀) (fun q => thm1569Potential F n x₀
          (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p₀)
        (gradientFun (c₀.metric s₀) (fun q => F.regularPartHeatKernel
          (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
          (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p₀))) -
    (n : ℝ) / 2 * F.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
      (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩))

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (K-W): (15.71) tested in the second point** (TeX l.5615–5722). In the setting of
`Thm1569KernelStatement`, for regular charts `c₁`, `c₀`, interior chart times
`s₀ < s₁ < 𝔱(x₀)`, `p₁ ∈ c₁`, and every compactly supported smooth `v` on the carrier of `c₀`:
`∫ v · thm1569KernelDefect(p₁, ·) dg_{s₀} = 0`.

*Why true:* it is the last line of the display l.5710–5722 moved to one side, with
`u^∞ = v` read on `ℛ_{s₀}` through `c₀` (`t₀ = s₀`, `t₁ = s₁`). The display rests on the limit
identity `τ(h)∂_h u''^∞ + (τ∂_t - τ∇f)u''^∞ = 0` (l.5707–5709, from the row error estimate
(l.5634–5648) and the Claim (l.5655)) and on (15.70) (`Δf = n/2τ - R + …` in the integration by
parts). It also follows from `Thm1569KernelStatement` itself (the integrand is `0`). -/
def Thm1569KernelWeakStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
            ∫ p, v p * thm1569KernelDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p
              ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) = 0

variable (E) in
/-- **Child (K-C): the defect of (15.71) is continuous in the second point** (Bamler II,
Theorem 9.12(f), used implicitly at TeX l.5723). In the setting of `Thm1569KernelStatement`, for
regular charts `c₁`, `c₀`, interior chart times `s₀ < s₁ < 𝔱(x₀)` and `p₁ ∈ c₁`, the map
`p ↦ thm1569KernelDefect(p₁, p)` is continuous on the carrier of `c₀`.

*Why true:* `K` is jointly smooth on `{(x; y) ∈ ℛ × ℛ : 𝔱(x) > 𝔱(y)}`, so the two time
derivatives (`continuous_deriv_chartValue_kernel_left`; the conjugate heat equation
`hasDerivAt_chartValue_kernel_right_eq` for the second one), the two kernel gradients and `K`
itself are continuous in `p`; `K(x₀; ·) > 0` on `ℛ_{<0}` (`dν_{x₀} = (4πτ)^{-n/2} e^{-f} dg`), so
`f = -log K(x₀; ·) - (n/2) log(4πτ)` is smooth on the slices and `∇f` is continuous. It also
follows from `Thm1569KernelStatement` (the defect is `0`). -/
def Thm1569KernelDefectContinuousStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          Continuous fun p : c₀.Carrier =>
            thm1569KernelDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p

/-- **`hK`: (15.71) over (K-W) and (K-C)** (TeX l.5723, "since `u^∞` was arbitrary"). The defect
is continuous on the chart carrier and its integrals against all compactly supported smooth
tests vanish, so it is `0` at every point (`eq_zero_of_forall_integral_mul_eq_zero` with
`U = univ`). -/
theorem thm1569Kernel_of_children (hW : Thm1569KernelWeakStatement.{u} E)
    (hC : Thm1569KernelDefectContinuousStatement.{u} E) :
    Thm1569KernelStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ p₀
  have hzero := eq_zero_of_forall_integral_mul_eq_zero (c₀.metric s₀) isOpen_univ
    (hC Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁).continuousOn
    (fun v hv hvc _ => hW Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x
      p₁ v hv hvc) (mem_univ p₀)
  unfold thm1569KernelDefect at hzero
  exact sub_eq_zero.1 hzero


/-! ## Refinement: the two sides of the tested identity -/

section Sides

variable {I : Set ℝ}

/-- The `x₁`-side of (15.71): `τ₁ ((∂_𝔱 - ∇f)_{x₁} K)(x₁; c₀(p₀, s₀))`, `τ₁ = 𝔱(x₀) - s₁`. -/
def thm1569KernelDefectLeft (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₁ c₀ : F.RegularChart) {s₁ s₀ : ℝ} (h₁ : s₁ ∈ interior c₁.times)
    (h₀ : s₀ ∈ interior c₀.times) (p₁ : c₁.Carrier) (p₀ : c₀.Carrier) : ℝ :=
  ((x₀.time : ℝ) - s₁) * (deriv (fun σ => c₁.chartValue
      (fun z => F.regularPartHeatKernel z (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩)))
      σ p₁) s₁ -
    (c₁.metric s₁).inner p₁
      (gradientFun (c₁.metric s₁) (fun q => thm1569Potential F n x₀
        (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁)
      (gradientFun (c₁.metric s₁) (fun q => F.regularPartHeatKernel
        (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
        (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩))) p₁))

/-- The `x`-side of (15.71) minus `(n/2) K`: `τ₀ ((∂_𝔱 - ∇f)_x K)(x₁; x) - (n/2) K(x₁; x)` at
`x = c₀(p₀, s₀)`, `τ₀ = 𝔱(x₀) - s₀`. -/
def thm1569KernelDefectRight (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₁ c₀ : F.RegularChart) {s₁ s₀ : ℝ} (h₁ : s₁ ∈ interior c₁.times)
    (h₀ : s₀ ∈ interior c₀.times) (p₁ : c₁.Carrier) (p₀ : c₀.Carrier) : ℝ :=
  ((x₀.time : ℝ) - s₀) * (deriv (fun σ => c₀.chartValue
      (fun z => F.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)) z)
      σ p₀) s₀ -
    (c₀.metric s₀).inner p₀
      (gradientFun (c₀.metric s₀) (fun q => thm1569Potential F n x₀
        (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p₀)
      (gradientFun (c₀.metric s₀) (fun q => F.regularPartHeatKernel
        (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
        (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p₀)) -
  (n : ℝ) / 2 * F.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
    (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩))

/-- The drift Laplacian `Δv - ∇f·∇v` of a test function `v` on the slice `c₀(·, s₀)`. -/
def thm1569DriftLaplacian (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₀ : F.RegularChart) {s₀ : ℝ} (h₀ : s₀ ∈ interior c₀.times) (v : c₀.Carrier → ℝ)
    (p : c₀.Carrier) : ℝ :=
  sliceLaplacian c₀.metric s₀ v p -
    (c₀.metric s₀).inner p
      (gradientFun (c₀.metric s₀) (fun q => thm1569Potential F n x₀
        (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p)
      (gradientFun (c₀.metric s₀) v p)

theorem thm1569KernelDefect_eq_add (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₁ c₀ : F.RegularChart) {s₁ s₀ : ℝ} (h₁ : s₁ ∈ interior c₁.times)
    (h₀ : s₀ ∈ interior c₀.times) (p₁ : c₁.Carrier) (p₀ : c₀.Carrier) :
    thm1569KernelDefect F n x₀ c₁ c₀ h₁ h₀ p₁ p₀ =
      thm1569KernelDefectLeft F n x₀ c₁ c₀ h₁ h₀ p₁ p₀ +
        thm1569KernelDefectRight F n x₀ c₁ c₀ h₁ h₀ p₁ p₀ := by
  unfold thm1569KernelDefect thm1569KernelDefectLeft thm1569KernelDefectRight
  ring

end Sides

variable (E) in
/-- **Leaf (K-W-L): the `x₁`-side tested in `x`** (TeX l.5615–5716: the display's first four
lines; the analytic core, est. 500+ lines, split again into (K-W1)–(K-W5) of the module
docstring). In the setting of `Thm1569KernelStatement`, for `s₀ < s₁ < 𝔱(x₀)` and compactly
supported smooth `v` on the carrier of `c₀`:
`∫ v · τ₁ (∂_𝔱 - ∇f)_{x₁} K(x₁; ·) dg_{s₀} = τ₀ ∫ (Δv - ∇f·∇v) K(x₁; ·) dg_{s₀}`.

*Why true:* `u^∞ = v`, `t₀ = s₀`, `t₁ = s₁`; the limit heat flows
`u''^∞_h = ∫ u''^∞_h K(·; x) dg_h(x)` satisfy `τ(h)∂_h u''^∞ + (τ∂_t - τ∇f)u''^∞ = 0`
(l.5707–5709), whence the first line of the display equals `-τ₀ ∫ ∂_h u''^∞ K = τ₀ ∫
((∂_𝔱 - ∇f) u''^∞) K = τ₀ ∫ (Δv - ∇f·∇v) K` (`u''^∞` solves the heat equation). Gaussian check:
both sides agree for the Euclidean kernel (J678's check of (15.71) plus the `x`-side identity
below). -/
def Thm1569KernelWeakLeftStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
            ∫ p, v p * thm1569KernelDefectLeft R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p
              ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) =
            ((x₀.time : ℝ) - s₀) *
              ∫ p, thm1569DriftLaplacian R.flow (Module.finrank ℝ E) x₀ c₀ h₀ v p *
                R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
                  (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))
                ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)

variable (E) in
/-- **Leaf (K-W-R): the `x`-side by parts** (TeX l.5716–5722, the display's last four lines;
est. 150–250 lines). Same setting:
`∫ v · [τ₀ (∂_𝔱 - ∇f)_x K(x₁; x) - (n/2) K(x₁; x)] dg_{s₀} = -τ₀ ∫ (Δv - ∇f·∇v) K(x₁; ·) dg_{s₀}`.

*Why true:* the conjugate heat equation `∂_{𝔱,x} K = -ΔK + RK`
(`hasDerivAt_chartValue_kernel_right_eq`) and the trace of (15.70), `R + Δf = n/2τ₀`, turn the
bracket into `-τ₀ (ΔK + ∇f·∇K + Δf K) = -τ₀ (ΔK + div(K∇f))`; two integrations by parts against
the compactly supported `v` (Green's identities) give `-τ₀ ∫ (Δv - ∇f·∇v) K`. -/
def Thm1569KernelWeakRightStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
            ∫ p, v p * thm1569KernelDefectRight R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p
              ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) =
            -(((x₀.time : ℝ) - s₀) *
              ∫ p, thm1569DriftLaplacian R.flow (Module.finrank ℝ E) x₀ c₀ h₀ v p *
                R.flow.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
                  (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))
                ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))

variable (E) in
/-- **Leaf (K-C-L): the `x₁`-side is continuous in `x`** (Bamler II Thm 9.12(f); est. 100–150
lines). Same setting: `p ↦ thm1569KernelDefectLeft(p₁, p)` is continuous on the carrier of `c₀`.
*Why true:* `K` is jointly smooth on `ℛ × ℛ` off the diagonal in time; the time derivative is
`continuous_deriv_chartValue_kernel_left`, and the pairing of the fixed vector `∇f(p₁)` with
the first-variable gradient of a jointly smooth function is continuous in the parameter (as
`continuous_inner_gradientFun_param`). -/
def Thm1569KernelDefectLeftContinuousStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          Continuous fun p : c₀.Carrier =>
            thm1569KernelDefectLeft R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p

variable (E) in
/-- **Leaf (K-C-R): the `x`-side is continuous in `x`** (Bamler II Thm 9.12(f); est. 100–150
lines). Same setting: `p ↦ thm1569KernelDefectRight(p₁, p)` is continuous on the carrier of `c₀`.
*Why true:* the time derivative is `-(ΔK - RK)` (`hasDerivAt_chartValue_kernel_right_eq`), `K` is
smooth on the slice, and `f = -log K(x₀; ·) - (n/2) log(4πτ₀)` is smooth there since
`K(x₀; ·) > 0` on `ℛ_{<0}` (`MetricFlowPair.regularPartHeatKernel_pos`, times `(-∞, 0]`). -/
def Thm1569KernelDefectRightContinuousStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time → ∀ p₁ : c₁.Carrier,
          Continuous fun p : c₀.Carrier =>
            thm1569KernelDefectRight R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p

/-- (K-C) from (K-C-L) and (K-C-R): the defect is the sum of the two sides. -/
theorem thm1569KernelDefectContinuous_of_sides
    (hCL : Thm1569KernelDefectLeftContinuousStatement.{u} E)
    (hCR : Thm1569KernelDefectRightContinuousStatement.{u} E) :
    Thm1569KernelDefectContinuousStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁
  refine ((hCL Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁).add
    (hCR Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁)).congr
    fun p => ?_
  exact (thm1569KernelDefect_eq_add _ _ _ _ _ _ _ _ _).symm

/-- (K-W) from (K-W-L), (K-W-R) and the continuity of both sides (integrability against the
compactly supported test): the two tested sides cancel. -/
theorem thm1569KernelWeak_of_sides (hL : Thm1569KernelWeakLeftStatement.{u} E)
    (hR : Thm1569KernelWeakRightStatement.{u} E)
    (hCL : Thm1569KernelDefectLeftContinuousStatement.{u} E)
    (hCR : Thm1569KernelDefectRightContinuousStatement.{u} E) :
    Thm1569KernelWeakStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (c₀.metric s₀)
  have iL : Integrable (fun p =>
      v p * thm1569KernelDefectLeft R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p)
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    (hv.continuous.mul (hCL Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁
      c₀ s₁ s₀ h₁ h₀ h01 h1x p₁)).integrable_of_hasCompactSupport hvc.mul_right
  have iR : Integrable (fun p =>
      v p * thm1569KernelDefectRight R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p)
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    (hv.continuous.mul (hCR Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁
      c₀ s₁ s₀ h₁ h₀ h01 h1x p₁)).integrable_of_hasCompactSupport hvc.mul_right
  have hsplit : (fun p => v p *
      thm1569KernelDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p) = fun p =>
      v p * thm1569KernelDefectLeft R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p +
        v p * thm1569KernelDefectRight R.flow (Module.finrank ℝ E) x₀ c₁ c₀ h₁ h₀ p₁ p := by
    funext p
    rw [thm1569KernelDefect_eq_add]
    ring
  rw [hsplit, integral_add iL iR,
    hL Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc,
    hR Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc]
  ring

/-- **`hK` over the four leaves** (K-W-L), (K-W-R), (K-C-L), (K-C-R). -/
theorem thm1569Kernel_of_leaves (hL : Thm1569KernelWeakLeftStatement.{u} E)
    (hR : Thm1569KernelWeakRightStatement.{u} E)
    (hCL : Thm1569KernelDefectLeftContinuousStatement.{u} E)
    (hCR : Thm1569KernelDefectRightContinuousStatement.{u} E) :
    Thm1569KernelStatement.{u} E :=
  thm1569Kernel_of_children (thm1569KernelWeak_of_sides hL hR hCL hCR)
    (thm1569KernelDefectContinuous_of_sides hCL hCR)

end RicciFlow.Bamler.Structure
