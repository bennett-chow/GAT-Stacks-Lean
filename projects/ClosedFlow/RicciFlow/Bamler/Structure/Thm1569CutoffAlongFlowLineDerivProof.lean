/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowMapJointContinuityProof
import RicciFlow.Bamler.Structure.Thm1569CutoffSectionVolumeSplit
import RicciFlow.Bamler.Structure.Lem222Worldline

/-! # Deriv: the cutoff along flow lines of `∂_𝔱 - ∇f` has derivative `O(r⁻²)` (Theorem 15.69)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX l.5559–5560 transplanted to
`∂_𝔱 - ∇f` at TeX l.5722–5724, with (15.70) (TeX l.5585–5586). This file closes
`Thm1569CutoffAlongFlowLineDerivStatement'` (`Thm1569CutoffGraphFlowLineProof.lean`) over

* `R ≥ 0` on `ℛ_{<0}` (`Lem222ScalarNonnegStatement`, a binder);
* CT-F `Thm1569FlowLinePotentialConstStatement'` (`f` constant along flow lines, a binder);
* two children stated here: the chart chain rule for `η_r ∘ β`
  (`Thm1569CutoffFlowLineChainRuleStatement`) and the gradient bound
  `τ |∇f|² ≤ f - W` (`Thm1569PotentialGradientSqBoundStatement'`).

The route avoids Lemma 15.16(g) (`Thm1560IsLimitCutoff` leaves `Rad` abstract): the trace of the
first line of (15.70) in the second gives `τ (R + |∇f|²) = f - W`; with `R ≥ 0` and `f ≤ L`
along `β`, `|∇f|² ≤ max(L - W, 0)/|T₀|` at times `≤ T₀ < 0`, and (b3) gives
`|(η_r ∘ β)'| ≤ C₀ r⁻² + C₀ r⁻¹ |∇f| ≤ C₀ (1 + √(max(L - W, 0)/|T₀|)) r⁻²` for `r < 1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Chain rule for the cutoff along a flow line of `∂_𝔱 - ∇f`** (Bamler III (b3) of
Lemma 15.27, TeX l.4952; used at l.5559–5560). For cutoffs `η` with `Thm1560IsLimitCutoff`,
`r > 0`, and a flow line `β` of `∂_𝔱 - ∇f` (any `f`) on an open `W' ⊆ (-∞, 0)`,
`h = η_r ∘ β` is differentiable at every `t ∈ W'`, and if `|∇f|_{g_t}(β t) ≤ G` in every regular
chart at `β t` (interior chart time `t`), then `|h'(t)| ≤ C₀⁺ r⁻² + C₀⁺ r⁻¹ G`, `C₀⁺ = max C₀ 0`.

*Why true.* Take a regular chart `c` with `t ∈ interior c.times` at `β t` (`β t ∈ ℛ`,
`t < 0 = sup I`); its `toRegularPartChart` lies in the atlas of `thm1560Spacetime`. (b3) gives a
smooth local extension `w(y, s)` of `η_r ∘ c` near `(p, t)`; the flow-line lift `β_c` has
`β_c'(t) = -∇f`. By `hasDerivAt_timeSpace_comp` (`Thm1569FlowLinePotentialConstProof.lean`),
`h'(t) = ∂_s w(p, t) + dw_t(-∇f)`. (b3): `|∂_s w| ≤ C₀/r²`, and for a global smooth extension
`g` of `w(·, t)` near `p` (smooth bump), `|dg|_{g_t} = funDerivNorm ≤ C₀/r`, so
`|dw_t(∇f)| ≤ (C₀/r)|∇f|_{g_t} ≤ (C₀/r) G` (Cauchy–Schwarz for `g_t`). Size: 200–260 lines
(chart extension bookkeeping, bump extension, Cauchy–Schwarz for `funDerivNorm`). -/
def Thm1569CutoffFlowLineChainRuleStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
  ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (Δ : ℕ) (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
    Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η →
  ∀ (f : R.flow.SpaceTime → ℝ) (r : ℝ), 0 < r →
  ∀ (W' : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen W' → W' ⊆ Iio 0 →
    Thm1569IsFlowLine R.flow f β W' →
    ∀ t ∈ W', DifferentiableAt ℝ (thm1569CutoffAlong R.flow η r β) t ∧
      ∀ G : ℝ, 0 ≤ G →
        (∀ (c : R.flow.RegularChart) (ht : t ∈ interior c.times) (p : c.Carrier),
          c.toSpaceTime (p, ⟨t, interior_subset ht⟩) = β t →
          (c.metric t).inner p
            (gradientFun (c.metric t)
              (fun q => f (c.toSpaceTime (q, ⟨t, interior_subset ht⟩))) p)
            (gradientFun (c.metric t)
              (fun q => f (c.toSpaceTime (q, ⟨t, interior_subset ht⟩))) p) ≤ G ^ 2) →
        |deriv (thm1569CutoffAlong R.flow η r β) t| ≤ max C₀ 0 / r ^ 2 + max C₀ 0 / r * G

variable (E) in
/-- **`τ |∇f|² ≤ f - W` on `ℛ_{<0}`, given `R ≥ 0`** (Bamler III, (15.70), TeX l.5585–5586).
Given `Lem222ScalarNonnegStatement E`, in the setting of `Thm1569CutoffTransportStatement'`, in
every regular chart `c` at an interior chart time `t < 0` and `p ∈ c`:
`(-t) |∇_{g_t} f|²(p) ≤ f(c(p, t)) - W`.

*Why true.* The trace of the first line (`Thm1569SolitonEq`, chart dimension `n` by
`thm1569_regularChart_dim_eq`) is `R + Δf = n/(2τ)`; substituted in the second line
(`Thm1569ScalarEq`, `τ(2Δf - |∇f|² + R) + f - n = W`) it gives `τ (R + |∇f|²) = f - W`
(dimension-free). `R ≥ 0` there: `Lem222ScalarNonnegStatement` with the bridge
`(lem222Spacetime hZ).scalar z = metricScalarAt (c.metric t) p` (the atlas of `lem222Spacetime` is
the restricted regular charts). Sanity check: the Gaussian shrinker `f = |x|²/(4τ)`, `W = 0`, on
static `ℝⁿ`: `τ |∇f|² = |x|²/(4τ) = f`. Size: 100–150 lines (trace as in
`scalar_add_laplacian_eq`; the scalar bridge). -/
def Thm1569PotentialGradientSqBoundStatement' (n Δ : ℕ) : Prop :=
  Lem222ScalarNonnegStatement.{u} E →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        ∀ (c : R.flow.RegularChart) (t : ℝ) (ht : t ∈ interior c.times), t < 0 →
        ∀ p : c.Carrier,
          -t * (c.metric t).inner p
            (gradientFun (c.metric t)
              (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset ht⟩)))
              p)
            (gradientFun (c.metric t)
              (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset ht⟩)))
              p) ≤
            thm1569Potential R.flow n x₀ (c.toSpaceTime (p, ⟨t, interior_subset ht⟩)) - W

/-! ## Deriv over the children -/

/-- **Deriv (`Thm1569CutoffAlongFlowLineDerivStatement'`) over `R ≥ 0`, CT-F and the two
children**, with `Cst = max(C₀, 0) (1 + √(max(L - W, 0)/|T₀|))`. -/
theorem thm1569CutoffAlongFlowLineDeriv'_of_scalarNonneg {n Δ : ℕ}
    (hR : Lem222ScalarNonnegStatement.{u} E)
    (hFc : Thm1569FlowLinePotentialConstStatement'.{u} E n Δ)
    (hA : Thm1569CutoffFlowLineChainRuleStatement.{u})
    (hB : Thm1569PotentialGradientSqBoundStatement'.{u} E n Δ) :
    Thm1569CutoffAlongFlowLineDerivStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB' hsol hsc hker hI hIn hcompat C₀ Rad η hcd
    _hfc T₀ hT₀ L
  have hI0 : R.times = Iic 0 := hZ.2.1
  set M : ℝ := max (L - W) 0 with hM
  set G : ℝ := Real.sqrt (M / -T₀) with hG
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hT : 0 < -T₀ := by linarith
  refine ⟨max C₀ 0 * (1 + G), mul_nonneg hC0 (by linarith), ?_⟩
  intro r hr hr1 W' β hW'o hW'c hW'0 hfl hσ t ht
  obtain ⟨σ, hσ, hσL⟩ := hσ
  obtain ⟨hd, hbd⟩ := hA R hI0 hI hIn hcompat Δ C₀ Rad η hcd (thm1569Potential R.flow n x₀) r hr
    W' β hW'o hW'0 hfl t ht
  refine ⟨hd, fun htT => ?_⟩
  have ht0 : t < 0 := mem_Iio.1 (hW'0 ht)
  have hft : thm1569Potential R.flow n x₀ (β t) ≤ L := by
    rcases le_total σ t with h | h
    · rw [← hFc hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB' hsol hsc hker W' β hW'o hW'0 hfl
        σ t h (hW'c.out hσ ht)]
      exact hσL
    · rw [hFc hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB' hsol hsc hker W' β hW'o hW'0 hfl
        t σ h (hW'c.out ht hσ)]
      exact hσL
  have hgrad : ∀ (c : R.flow.RegularChart) (ht' : t ∈ interior c.times) (p : c.Carrier),
      c.toSpaceTime (p, ⟨t, interior_subset ht'⟩) = β t →
      (c.metric t).inner p
        (gradientFun (c.metric t)
          (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset ht'⟩))) p)
        (gradientFun (c.metric t)
          (fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset ht'⟩))) p)
        ≤ G ^ 2 := by
    intro c ht' p hp
    have h1 := hB hR hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB' hsol hsc c t ht' ht0 p
    rw [hp] at h1
    have htpos : 0 < -t := by linarith
    rw [hG, Real.sq_sqrt (div_nonneg (le_max_right _ _) hT.le)]
    calc _ ≤ M / -t := by
          rw [le_div_iff₀ htpos]
          have : L - W ≤ M := le_max_left _ _
          linarith
      _ ≤ M / -T₀ := div_le_div_of_nonneg_left (le_max_right _ _) hT (by linarith)
  have hmain := hbd G hG0 hgrad
  have hr2 : 0 < r ^ 2 := by positivity
  have hCG : 0 ≤ max C₀ 0 * G := mul_nonneg hC0 hG0
  have hstep : max C₀ 0 / r * G ≤ max C₀ 0 * G / r ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hr hr2]
    have : max C₀ 0 * G * r ≤ max C₀ 0 * G * 1 := mul_le_mul_of_nonneg_left hr1.le hCG
    nlinarith
  calc |deriv (thm1569CutoffAlong R.flow η r β) t|
      ≤ max C₀ 0 / r ^ 2 + max C₀ 0 / r * G := hmain
    _ ≤ max C₀ 0 / r ^ 2 + max C₀ 0 * G / r ^ 2 := by linarith
    _ = max C₀ 0 * (1 + G) / r ^ 2 := by ring

/-- **`hmass′` over `R ≥ 0`, CT-F, the two Deriv children, CT-2/3 and `hP`**
(`thm1569BackwardCutoffMass'_of_deriv`). -/
theorem thm1569BackwardCutoffMass'_of_scalarNonneg {n Δ : ℕ}
    (hR : Lem222ScalarNonnegStatement.{u} E)
    (hFc : Thm1569FlowLinePotentialConstStatement'.{u} E n Δ)
    (hA : Thm1569CutoffFlowLineChainRuleStatement.{u})
    (hB : Thm1569PotentialGradientSqBoundStatement'.{u} E n Δ)
    (hSec : Thm1569CutoffSectionVolumeStatement'.{u} E n Δ)
    (hP : Thm1569PotentialSublevelPStarStatement.{u} E n) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_deriv
    (thm1569CutoffAlongFlowLineDeriv'_of_scalarNonneg hR hFc hA hB) hSec hP

end RicciFlow.Bamler.Structure
