/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569KernelSplit

/-! # Theorem 15.69, (15.71): the leaf (K-W-L) split into differentiation and translation

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof of (15.71), l.5615–5716 (J696).

The leaf `Thm1569KernelWeakLeftStatement E` (`Thm1569KernelSplit`, J688) is the first four lines
of the display l.5710–5716. Write `x₁ = c₁(p₁, s₁)`, `τ₁ = 𝔱(x₀) - s₁`, `τ₀ = 𝔱(x₀) - s₀`,
`μ = dg_{s₀}` on the carrier of `c₀`, and for the test function `v`

  `U(x) = ∫ v(p) K(x; c₀(p, s₀)) dμ(p)`   (`thm1569ReproducedValue`),

the limit heat flow `u''^∞_{s₀}` with initial value `v` (the reproduction formula
`eq_uhpp_uh_K_soliton`, l.5623–5625, at `h = t₀`). The proof of the display reads:

1. `∫ v (τ₁ ∂_𝔱 - τ₁ ∇f)_{x₁} K(x₁; ·) dμ = (τ₁ ∂_𝔱 - τ₁ ∇f) U (x₁)` (differentiation under the
   integral in `x₁`; child (K-W-a) `Thm1569KernelWeakLeftUnderIntegralStatement`);
2. `(τ₁ ∂_𝔱 - τ₁ ∇f) U (x₁) = -τ₀ Q'(s₀)` with `Q(h) = u''^∞_h(x₁)` and
   `Q'(s₀) = ∫ ((∇f·∇v - R v) K(x₁; ·) + v ∂_{𝔱,x} K(x₁; ·)) dμ` (the analytic core: row heat
   flows, the commutator, the two error terms, the Claim and the limit passage, l.5615–5709;
   child (K-W-b) `Thm1569ReproducedTranslationStatement`);
3. `∂_{𝔱,x} K = -ΔK + R K` (conjugate heat equation, `hasDerivAt_chartValue_kernel_right_eq`)
   and Green's second identity for the compactly supported `v` turn `-τ₀ Q'(s₀)` into
   `τ₀ ∫ (Δv - ∇f·∇v) K(x₁; ·) dμ` (proved here: `integral_mul_sliceLaplacian_kernel_right`,
   `thm1569KernelWeakLeft_of_children`).

## Results

* `thm1569ReproducedValue`: `U` above.
* `integral_mul_sliceLaplacian_kernel_right`: `∫ v ΔK(x; ·) dg_s = ∫ Δv K(x; ·) dg_s` on a
  chart slice (Green's second identity; no curvature assumption).
* `thm1569KernelWeakLeft_of_children : Thm1569KernelWeakLeftStatement E` over (K-W-a), (K-W-b).

## Children

* (K-W-a) `Thm1569KernelWeakLeftUnderIntegralStatement` (est. 120–150 lines): differentiation
  under the integral in the first variable of `K` (time: `hasDerivAt_integral_mul_compact_support`
  as in `thm1560KernelWeakLeftChart_of_translation`; gradient: the same for the chart
  derivative in `q`, joint smoothness `contMDiffOn_regularPartHeatKernel_chartProd`).
* (K-W-b) `Thm1569ReproducedTranslationStatement` (the analytic core, est. 500+ lines; split
  again at the row level along (K-W1)–(K-W5) of its docstring).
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

section Reproduced

variable {I : Set ℝ}

/-- **The limit heat flow with initial value `v`** on the slice `c₀(·, s₀)`, read through the
reproduction formula (`eq_uhpp_uh_K_soliton`, TeX l.5623–5625, at `h = t₀`):
`U(x) = ∫ v(p) K(x; c₀(p, s₀)) dg_{s₀}(p)`. -/
def thm1569ReproducedValue (F : MetricFlow.{u} I) (c₀ : F.RegularChart) {s₀ : ℝ}
    (h₀ : s₀ ∈ c₀.times) (v : c₀.Carrier → ℝ) (x : F.SpaceTime) : ℝ :=
  ∫ p, v p * F.regularPartHeatKernel x (c₀.toSpaceTime (p, ⟨s₀, h₀⟩))
    ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)

/-- **Green's second identity against the kernel on a chart slice**: for a compactly supported
smooth `v` on the slice `c(·, s)`, `s < 𝔱(x)`,
`∫ v ΔK(x; ·) dg_s = ∫ Δv K(x; ·) dg_s`. -/
theorem integral_mul_sliceLaplacian_kernel_right {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x : F.SpaceTime)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (hsx : s < x.time)
    {v : c.Carrier → ℝ} (hv : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ v) (hvc : HasCompactSupport v) :
    ∫ p, v p * sliceLaplacian c.metric s (c.chartValue (F.regularPartHeatKernel x) s) p
        ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s) =
      ∫ p, sliceLaplacian c.metric s v p * c.chartValue (F.regularPartHeatKernel x) s p
        ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s) := by
  have : BorelSpace c.Carrier := ⟨rfl⟩
  obtain ⟨hk, -⟩ := hasDerivAt_chartValue_kernel_right_eq hI hIl x c hs hsx
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (c.metric s)
  have hlc : HasCompactSupport (laplacian (LeviCivita (c.metric s)) (c.metric s) v) := by
    apply hvc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport v)
    intro q hq
    by_contra hqv
    exact hq ((laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (c.metric s))
      (c.metric s) (notMem_tsupport_iff_eventuallyEq.mp hqv)).1)
  have hfi : Integrable (fun p => v p * laplacian (LeviCivita (c.metric s)) (c.metric s)
      (c.chartValue (F.regularPartHeatKernel x) s) p)
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) :=
    (hv.continuous.mul (contMDiff_laplacian_leviCivita (c.metric s) hk).continuous)
      |>.integrable_of_hasCompactSupport hvc.mul_right
  have hhi : Integrable (fun p => c.chartValue (F.regularPartHeatKernel x) s p *
      laplacian (LeviCivita (c.metric s)) (c.metric s) v p)
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)) :=
    (hk.continuous.mul (contMDiff_laplacian_leviCivita (c.metric s) hv).continuous)
      |>.integrable_of_hasCompactSupport hlc.mul_left
  have hsecond := green_second_identity_of_hasCompactSupport (c.metric s) hv hk (Or.inl hvc)
  simp_rw [← laplacian_levi_eq (c.metric s) hk, ← laplacian_levi_eq (c.metric s) hv] at hsecond
  rw [integral_sub hfi hhi, sub_eq_zero] at hsecond
  simp only [sliceLaplacian]
  rw [hsecond]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

end Reproduced

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (K-W-a): differentiation under the integral in `x₁`** (TeX l.5710–5711, the first
equality of the display read backwards: `(τ ∂_𝔱 - τ ∇f)_{x₁}` of `u''^∞_{t₀}(x₁) =
∫ u^∞ K(x₁; ·) dg_{t₀}`). Same setting as `Thm1569KernelWeakLeftStatement`:
`∫ v · thm1569KernelDefectLeft(p₁, ·) dg_{s₀} =
  τ₁ (∂_σ U(c₁(p₁, σ))|_{s₁} - ∇f · ∇_q U(c₁(q, s₁))|_{p₁})`
with `U = thm1569ReproducedValue … v`, `τ₁ = 𝔱(x₀) - s₁`.

*Why true:* `(σ, q) ↦ K(c₁(q, σ); c₀(p, s₀))` is jointly smooth near `(s₁, p₁)`, uniformly
for `p` in the compact `supp v` (`contMDiffOn_regularPartHeatKernel_chartProd`, `s₀ < s₁ < 0`),
so the `σ`-derivative and the `q`-differential pass under `∫ v(p) · dg_{s₀}(p)`
(`hasDerivAt_integral_mul_compact_support` and its `fderiv` analogue in the chart of `c₁`);
the gradient is linear in the differential, the pairing with the fixed vector `∇f(p₁)` is
linear, and `τ₁` is a constant. Est. 120–150 lines. -/
def Thm1569KernelWeakLeftUnderIntegralStatement : Prop :=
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
            ((x₀.time : ℝ) - s₁) *
              (deriv (fun σ => c₁.chartValue
                  (thm1569ReproducedValue R.flow c₀ (interior_subset h₀) v) σ p₁) s₁ -
                (c₁.metric s₁).inner p₁
                  (gradientFun (c₁.metric s₁) (fun q => thm1569Potential R.flow
                    (Module.finrank ℝ E) x₀ (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁)
                  (gradientFun (c₁.metric s₁) (fun q => thm1569ReproducedValue R.flow c₀
                    (interior_subset h₀) v (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁))

variable (E) in
/-- **Child (K-W-b): the translation law `τ(h) ∂_h u''^∞_h + (τ ∂_t - τ ∇f) u''^∞_h = 0` at
`x₁`, `h = s₀`** (TeX l.5615–5709, the analytic core). Same setting as
`Thm1569KernelWeakLeftStatement`; `U = thm1569ReproducedValue … v`, `τ₁ = 𝔱(x₀) - s₁`,
`τ₀ = 𝔱(x₀) - s₀`, `K₁ = K(x₁; c₀(·, s₀))`, `x₁ = c₁(p₁, s₁)`:
`τ₁ (∂_σ U(c₁(p₁, σ))|_{s₁} - ∇f · ∇U (x₁)) =
  -τ₀ ∫ ((∇f · ∇v - R v) K₁ + v ∂_σ K(x₁; c₀(·, σ))|_{s₀}) dg_{s₀}`.

The integral on the right is `Q'(s₀)` for `Q(h) = u''^∞_h(x₁)`: in the coordinates of `c₀`,
`u''^∞_h(·, h)` is `v` transported along `∂_𝔱 - ∇f` (from `(τ∂_t - τ∇f) u'' + τ ∂_h u'' = 0`
at `t = h`, l.5620), so `Q(h) = ∫ W(p, h) K(x₁; c₀(p, h)) dg_{s₀}(p)` with `W(·, s₀) = v`,
`∂_h W(·, s₀) = ∇f · ∇v - R v` (the `-R v` from `∂_h dg_h = -R dg_h` in a regular chart).

*Why true* (to be split again at the row level, est. 500+ lines in all):
* (K-W1) l.5617–5625: row heat flows `u''ⁱ_h` on `Mᵢ × [h, 0]`, `□ u''ⁱ_h = 0`,
  `(τ∂_t - τ∇fᵢ) u''ⁱ_h + τ ∂_h u''ⁱ_h = 0` at `t = h`, converging locally smoothly to `u''^∞`
  with `u''^∞_{t₀} = v` on `ℛ_{t₀}` and the reproduction formula (as in Theorem 15.60,
  `Thm1560RowTranslationAsymptoticStatement`); est. 150.
* (K-W2) l.5626–5633: `□ (τ(h) ∂_h u''ⁱ) = 0` and
  `□ ((τ∂_t - τ∇fᵢ) u''ⁱ) = (2τ Ric + 2τ ∇²fᵢ - g) · ∇²u''ⁱ - ∇□(τfᵢ) · ∇u''ⁱ`; with the
  initial condition this gives the bound (`eq_diff_i_integral_soliton`) of
  `∫ |τ(h) ∂_h u''ⁱ + (τ∂_t - τ∇fᵢ) u''ⁱ| dνⁱ_{t₁}` by the two error terms; est. 120.
* (K-W3) l.5634–5648: the first error term `→ 0` (Cauchy–Schwarz, the row `L²` soliton defect
  `→ 0` from Case (b) via Prop. 15.46-type almost-selfsimilarity, and
  `∫∫ 2|∇²u''|² dν ≤ ∫ |∇u''|² dν_h` from `□|∇u''|² = -2|∇²u''|²`); est. 100.
* (K-W4) l.5650–5705, the Claim: `∫∫ ∇□(τfᵢ) · ∇u''ⁱ dνⁱ → 0`, by parts into two terms, the
  first by (`eq_nab_f_4_bound_special`) and `|∇u''| ≤ C`, the second by Perelman's `wᵢ ≤ 0`,
  `□*(wᵢvᵢ) ≤ 0` and `b → 0`; est. 150 (split the two terms).
* (K-W5) l.5707–5709: the limit passage `τ(h) ∂_h u''^∞_h + (τ∂_t - τ∇f) u''^∞_h = 0` from the
  `L¹(dνⁱ_{t₁})` convergence and local smooth convergence (`density_lower`), read at `x₁` with
  `h = s₀`, and `Q'(s₀)` computed in the chart of `c₀`; est. 120. -/
def Thm1569ReproducedTranslationStatement : Prop :=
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
            ((x₀.time : ℝ) - s₁) *
              (deriv (fun σ => c₁.chartValue
                  (thm1569ReproducedValue R.flow c₀ (interior_subset h₀) v) σ p₁) s₁ -
                (c₁.metric s₁).inner p₁
                  (gradientFun (c₁.metric s₁) (fun q => thm1569Potential R.flow
                    (Module.finrank ℝ E) x₀ (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁)
                  (gradientFun (c₁.metric s₁) (fun q => thm1569ReproducedValue R.flow c₀
                    (interior_subset h₀) v (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁)) =
            -(((x₀.time : ℝ) - s₀) *
              ∫ p, (((c₀.metric s₀).inner p
                      (gradientFun (c₀.metric s₀) (fun q => thm1569Potential R.flow
                        (Module.finrank ℝ E) x₀ (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩)))
                        p)
                      (gradientFun (c₀.metric s₀) v p) -
                    metricScalarAt (c₀.metric s₀) p * v p) *
                  c₀.chartValue (R.flow.regularPartHeatKernel
                    (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) s₀ p +
                v p * deriv (fun σ => c₀.chartValue (R.flow.regularPartHeatKernel
                  (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))) σ p) s₀)
                ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))

/-- **(K-W-L) over (K-W-a) and (K-W-b)** (TeX l.5710–5716). After (K-W-a) and (K-W-b) the left
side is `-τ₀ ∫ ((∇f·∇v - R v) K₁ + v ∂_𝔱 K₁)`; the conjugate heat equation
`∂_𝔱 K₁ = -ΔK₁ + R K₁` makes the integrand `∇f·∇v K₁ - v ΔK₁`, and Green's second identity
(`integral_mul_sliceLaplacian_kernel_right`) replaces `v ΔK₁` by `Δv K₁` under the integral
(if `∇f·∇v K₁` is not integrable, both integrals are `0`). -/
theorem thm1569KernelWeakLeft_of_children
    (ha : Thm1569KernelWeakLeftUnderIntegralStatement.{u} E)
    (hb : Thm1569ReproducedTranslationStatement.{u} E) :
    Thm1569KernelWeakLeftStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc
  rw [ha Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc,
    hb Y Z hlim φ R C hZ hWS x₀ hx₀ W hB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x p₁ v hv hvc]
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (c₀.metric s₀)
  let x₁ := c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)
  have hs₀x : s₀ < x₁.time := h01
  obtain ⟨hk, hder⟩ := hasDerivAt_chartValue_kernel_right_eq hRo hRl x₁ c₀ h₀ hs₀x
  let μ := riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)
  let Kc : c₀.Carrier → ℝ := c₀.chartValue (R.flow.regularPartHeatKernel x₁) s₀
  let A : c₀.Carrier → ℝ := fun p => (c₀.metric s₀).inner p
    (gradientFun (c₀.metric s₀) (fun q => thm1569Potential R.flow (Module.finrank ℝ E) x₀
      (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p) (gradientFun (c₀.metric s₀) v p)
  let LK : c₀.Carrier → ℝ := sliceLaplacian c₀.metric s₀ Kc
  let LV : c₀.Carrier → ℝ := sliceLaplacian c₀.metric s₀ v
  have hpt : ∀ p, (A p - metricScalarAt (c₀.metric s₀) p * v p) * Kc p +
      v p * deriv (fun σ => c₀.chartValue (R.flow.regularPartHeatKernel x₁) σ p) s₀ =
      A p * Kc p - v p * LK p := by
    intro p
    rw [(hder p).deriv]
    simp only [LK, Kc]
    ring
  have hgreen : ∫ p, v p * LK p ∂μ = ∫ p, LV p * Kc p ∂μ :=
    integral_mul_sliceLaplacian_kernel_right hRo hRl x₁ c₀ h₀ hs₀x hv hvc
  have hiv : Integrable (fun p => v p * LK p) μ :=
    (hv.continuous.mul (contMDiff_laplacian_leviCivita (c₀.metric s₀) hk).continuous)
      |>.integrable_of_hasCompactSupport hvc.mul_right
  have hlc : HasCompactSupport LV := by
    apply hvc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport v)
    intro q hq
    by_contra hqv
    have h0 := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (c₀.metric s₀))
      (c₀.metric s₀) (notMem_tsupport_iff_eventuallyEq.mp hqv)).1
    exact hq (by simp only [LV, sliceLaplacian]; exact h0)
  have hil : Integrable (fun p => LV p * Kc p) μ :=
    ((contMDiff_laplacian_leviCivita (c₀.metric s₀) hv).continuous.mul hk.continuous)
      |>.integrable_of_hasCompactSupport hlc.mul_right
  have hswap : ∫ p, (A p * Kc p - v p * LK p) ∂μ = ∫ p, (A p * Kc p - LV p * Kc p) ∂μ := by
    by_cases hA : Integrable (fun p => A p * Kc p) μ
    · rw [integral_sub hA hiv, integral_sub hA hil, hgreen]
    · rw [integral_undef fun h => hA ((h.add hiv).congr (Eventually.of_forall fun p => by
          simp only [Pi.add_apply]; ring)),
        integral_undef fun h => hA ((h.add hil).congr (Eventually.of_forall fun p => by
          simp only [Pi.add_apply]; ring))]
  have hKc : ∀ p, Kc p = R.flow.regularPartHeatKernel x₁
      (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩)) := fun p =>
    c₀.chartValue_of_mem _ (interior_subset h₀) p
  change -(((x₀.time : ℝ) - s₀) * ∫ p, ((A p - metricScalarAt (c₀.metric s₀) p * v p) * Kc p +
      v p * deriv (fun σ => c₀.chartValue (R.flow.regularPartHeatKernel x₁) σ p) s₀) ∂μ) =
    ((x₀.time : ℝ) - s₀) * ∫ p, thm1569DriftLaplacian R.flow (Module.finrank ℝ E) x₀ c₀ h₀ v p *
      R.flow.regularPartHeatKernel x₁ (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩)) ∂μ
  simp_rw [hpt]
  rw [hswap, ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [thm1569DriftLaplacian, ← hKc, LV, A]
  ring

end RicciFlow.Bamler.Structure
