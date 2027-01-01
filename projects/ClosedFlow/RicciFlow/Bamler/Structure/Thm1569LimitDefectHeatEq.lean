/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LimitDefectMassSplit

/-! # Theorem 15.69, (15.71), limit route: the split of (L-eq) (J767)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71),
l.5615–5709, the computation l.5629–5636 read on the limit. Research note:
the project notes, §2 (L-eq).

The child (L-eq) `Thm1569LimitDefectHeatEqStatement` of the (L-mass) split (J753) is closed here
over two named children:

* (L-eq-chart) `Thm1569LimitDefectChartIndepStatement`: the chart defect
  `Λ_c(q, s) = thm1569LimitTranslationDefect … c … s … q` depends only on the spacetime point
  `c(q, s)`, for times `s ∈ (s₀, 𝔱(x₀))`;
* (L-eq-heat) `Thm1569LimitDefectChartHeatStatement`: in every regular chart `c`, the chart
  reading `(q, s) ↦ Λ_c(q, s)` is `C²` on `M' × (I'° ∩ (s₀, 𝔱(x₀)))` and solves
  `∂_s Λ_c = Δ_{g'_s} Λ_c` there (`I'°` the relatively open chart times, the times of the
  chart of `ℛ`).

(L-eq-chart) is split further by the regularity of the point: (L-eq-chart-reg)
`Thm1569LimitDefectChartIndepRegStatement` (compatible charts, `thm1560_compat`) and
(L-eq-chart-end) `Thm1569LimitDefectChartIndepEndStatement` (a chart point that is not regular
lies at an end of every chart interval through it; Myers–Steenrod at the slice level).

## Result

* `thm1569LimitDefectField_eq_of_chartIndep`: (L-eq-chart) gives the first conjunct of (L-eq):
  the field `thm1569LimitDefectField` reads `Λ_c` in every regular chart;
* `thm1569LimitDefectHeatEq_of_children : Thm1569LimitDefectHeatEqStatement E`: the heat equation
  on `ℛ_{(s₀, 𝔱(x₀))}` (`SolvesHeatEquationOn` on `thm1560Spacetime`) follows chartwise, since the
  atlas of `thm1560Spacetime` is the restricted regular charts (`regularPartSpacetime`);
* `thm1569LimitDefectChartIndep_of_children`, `thm1569LimitDefectHeatEq_of_children'`: the same
  over the three leaves (L-eq-chart-reg), (L-eq-chart-end), (L-eq-heat).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Objects

variable {I : Set ℝ}

open Classical in
/-- **The chart reading of the defect** `(s, q) ↦ Λ_c(q, s)` in a regular chart `c`
(`thm1569LimitTranslationDefect` with `c₁ = c`, `s₁ = s`), extended by `0` off the chart
interval. -/
def thm1569LimitDefectChartFun (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c c₀ : F.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ c₀.times) (v : c₀.Carrier → ℝ)
    (Wt : ℝ → c₀.Carrier → ℝ) (s : ℝ) (q : c.Carrier) : ℝ :=
  if h : s ∈ c.times then thm1569LimitTranslationDefect F n x₀ c c₀ s s₀ h h₀ v Wt q else 0

end Objects

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (L-eq-chart): the defect is intrinsic** (TeX l.5620, l.5707). Setting of
`Thm1569LimitDefectHeatEqStatement`. If `c(p) = c'(p')` at a time in `(s₀, 𝔱(x₀))`, then
`Λ_c(p) = Λ_{c'}(p')`.

*Why true.* The last term `τ₀ ∂_h u''^∞_h(c(p))` depends only on the point. If the point is
regular, its time is a relatively open time of both charts (`mem_openTimes_of_isRegularPoint`),
and the compatibility of the regular charts (`thm1560_compat`) gives a local isometry `χ` with
`c(y, σ) = c'(χ y, σ)` for `σ` near the time: the chart lines are the same worldlines, so the
`∂_σ U` terms agree, and `⟨∇f, ∇U⟩_{g_σ}` is invariant under the isometry `χ`. If the point is
not regular, the time is an end of both chart intervals (a relatively open time would make the
point regular), the `∂_σ` term is `0` in both charts (the chart reading is extended by `0` on one
side), and the slice maps at that time are local distance isometries into `(X_t, d_t)`
(condition (3)), so `χ = (c'_t)⁻¹ ∘ c_t` is a smooth isometry (Myers–Steenrod) and the gradient
terms agree. *Model check:* static `ℝⁿ`, two translated charts. Est. 100 (regular case) + 150
(end-time case, Myers–Steenrod). -/
def Thm1569LimitDefectChartIndepStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ (c c' : R.flow.RegularChart) (p : c.Carrier × c.times) (p' : c'.Carrier × c'.times),
            c.toSpaceTime p = c'.toSpaceTime p' → s₀ < (p.2 : ℝ) → (p.2 : ℝ) < x₀.time →
            thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c c₀ p.2 s₀ p.2.2
                (interior_subset h₀) v Wt p.1 =
              thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c' c₀ p'.2 s₀ p'.2.2
                (interior_subset h₀) v Wt p'.1

variable (E) in
/-- **Child (L-eq-chart-reg): the defect is intrinsic at regular points.** Setting of
`Thm1569LimitDefectHeatEqStatement`. If `c(p) = c'(p')` is a regular point at a time in
`(s₀, 𝔱(x₀))`, then `Λ_c(p) = Λ_{c'}(p')`.

*Why true.* The time is a relatively open time of both charts
(`RegularChart.mem_openTimes_of_isRegularPoint`), and the compatibility of the regular charts
(`thm1560_compat`) gives a local isometry `χ` with `c(y, σ) = c'(χ y, σ)` for `σ` near the time:
the chart lines are the same worldlines, so the `∂_σ U` terms agree; `⟨∇f, ∇U⟩_{g_σ}` is invariant
under the isometry `χ`; the last term `τ₀ ∂_h u''^∞_h(c(p))` depends only on the point.
*Model check:* static `ℝⁿ`, two translated charts. Est. 100. -/
def Thm1569LimitDefectChartIndepRegStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ (c c' : R.flow.RegularChart) (p : c.Carrier × c.times) (p' : c'.Carrier × c'.times),
            c.toSpaceTime p = c'.toSpaceTime p' → (c.toSpaceTime p) ∈ R.flow.regularPart →
            s₀ < (p.2 : ℝ) → (p.2 : ℝ) < x₀.time →
            thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c c₀ p.2 s₀ p.2.2
                (interior_subset h₀) v Wt p.1 =
              thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c' c₀ p'.2 s₀ p'.2.2
                (interior_subset h₀) v Wt p'.1

variable (E) in
/-- **Child (L-eq-chart-end): the defect is intrinsic at chart points that are not regular.**
Setting of `Thm1569LimitDefectHeatEqStatement`. If `c(p) = c'(p')` is not a regular point and
its time lies in `(s₀, 𝔱(x₀))`, then `Λ_c(p) = Λ_{c'}(p')`.

*Why true.* The time `b < 0` is an end of both chart intervals (a relatively open chart time would
make the point regular, `RegularChart.isRegularPoint`). The chart reading `σ ↦ U(c(q, σ))` is
extended by `0` on one side of `b`, so its `deriv` at `b` is `0` in both charts. The slice maps at
time `b` are local distance isometries into `(X_b, d_b)` (regular-chart condition (3)), so
`χ = (c'_b)⁻¹ ∘ c_b` is a distance isometry near `p.1`, hence a smooth Riemannian isometry
(Myers–Steenrod), and the gradient terms agree; the last term depends only on the point.
*Model check:* a static flow with a chart over `(a, b]`: both readings give
`-τ ⟨∇f, ∇U⟩ + τ₀ ∂_h u''`. Est. 150 (Myers–Steenrod at the slice level). -/
def Thm1569LimitDefectChartIndepEndStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ (c c' : R.flow.RegularChart) (p : c.Carrier × c.times) (p' : c'.Carrier × c'.times),
            c.toSpaceTime p = c'.toSpaceTime p' → (c.toSpaceTime p) ∉ R.flow.regularPart →
            s₀ < (p.2 : ℝ) → (p.2 : ℝ) < x₀.time →
            thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c c₀ p.2 s₀ p.2.2
                (interior_subset h₀) v Wt p.1 =
              thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c' c₀ p'.2 s₀ p'.2.2
                (interior_subset h₀) v Wt p'.1

variable (E) in
/-- **Child (L-eq-heat): `□ Λ_c = 0` in every regular chart** (TeX l.5629–5636 on the limit).
Setting of `Thm1569LimitDefectHeatEqStatement`. In every regular chart `c`, on
`M' × (I'° ∩ (s₀, 𝔱(x₀)))` (`I'° = c.openTimes`), the chart reading
`(q, s) ↦ Λ_c(q, s)` is `C²` and `∂_s Λ_c = Δ_{g'_s} Λ_c`.

*Why true.* With `τ = 𝔱(x₀) - s`, `Λ_c = τ (∂_s - ∇f) U + τ₀ ∂_h u''^∞_h|_{h = s₀}`, `U` the
reproduced value of `v`. Both pieces are smooth on `ℛ_{(s₀, 𝔱(x₀))}`. `U` and `∂_h u''_h` are heat
flows (regular-chart condition (4); `d/dh P_{h,t} φ = -P_{h,t} Δ φ` with `supp W(·, h)` compact
near `s₀`), and `□ (τ (∂_t - ∇f) U) = 2τ S · ∇²U - ∇F · ∇U` with `S = Ric + ∇²f - g/(2τ) = 0`
(`Thm1569SolitonEq`) and `F = □(τ f) + n/2 + W = 0` (trace of (15.70) combined with
`Thm1569ScalarEq`). *Model check:* Gaussian soliton: `Λ ≡ 0`. Est. 150 (to be split into the
`U`-term, the `∂_h`-term and the commutator identity). -/
def Thm1569LimitDefectChartHeatStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ c : R.flow.RegularChart,
            ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2
              (fun q : c.Carrier × ℝ => thm1569LimitDefectChartFun R.flow (Module.finrank ℝ E)
                x₀ c c₀ s₀ (interior_subset h₀) v Wt q.2 q.1)
              (univ ×ˢ (c.openTimes ∩ Ioo s₀ x₀.time)) ∧
            ∀ (y : c.Carrier) (s : ℝ), s ∈ c.openTimes → s₀ < s → s < x₀.time →
              derivWithin (fun r => thm1569LimitDefectChartFun R.flow (Module.finrank ℝ E) x₀ c
                  c₀ s₀ (interior_subset h₀) v Wt r y) (c.openTimes ∩ Ioo s₀ x₀.time) s =
                laplacianAt (leviCivitaFamily c.metric) s
                  (thm1569LimitDefectChartFun R.flow (Module.finrank ℝ E) x₀ c c₀ s₀
                    (interior_subset h₀) v Wt s) y

/-! ## The glue -/

/-- **(L-eq), first conjunct, from (L-eq-chart)**: the field reads the chart defect in every
regular chart at times in `(s₀, 𝔱(x₀))`. -/
theorem thm1569LimitDefectField_eq_of_chartIndep (hA : Thm1569LimitDefectChartIndepStatement.{u} E)
    [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (hWS : Thm1569WindowSetting Z φ R C)
    {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0) {W : ℝ} (hCB : Thm1569CaseB E R x₀ W)
    (hS : Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀)
    (hSc : Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W)
    {c₀ : R.flow.RegularChart} {s₀ : ℝ} (h₀ : s₀ ∈ interior c₀.times) (hs₀ : s₀ < x₀.time)
    {v : c₀.Carrier → ℝ} (hv : ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v) (hvc : HasCompactSupport v)
    {Wt : ℝ → c₀.Carrier → ℝ} (hW : Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt)
    (c : R.flow.RegularChart) (p : c.Carrier × c.times) (hp₀ : s₀ < (p.2 : ℝ))
    (hp₁ : (p.2 : ℝ) < x₀.time) :
    thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt
        (c.toSpaceTime p) =
      thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c c₀ p.2 s₀ p.2.2
        (interior_subset h₀) v Wt p.1 := by
  have hex : ∃ (c' : R.flow.RegularChart) (p' : c'.Carrier × c'.times),
      c'.toSpaceTime p' = c.toSpaceTime p := ⟨c, p, rfl⟩
  have ht : ((hex.choose_spec.choose.2 : ℝ)) = p.2 := by
    have h := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hex.choose_spec.choose_spec
    simpa using h
  unfold thm1569LimitDefectField
  rw [dite_eq_left hex]
  exact hA Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc Wt hW _ c _ p
    hex.choose_spec.choose_spec (ht ▸ hp₀) (ht ▸ hp₁)

/-- **(L-eq) from (L-eq-chart) and (L-eq-heat).** -/
theorem thm1569LimitDefectHeatEq_of_children (hA : Thm1569LimitDefectChartIndepStatement.{u} E)
    (hB : Thm1569LimitDefectChartHeatStatement.{u} E) :
    Thm1569LimitDefectHeatEqStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc Wt hW hI hIn hcompat
  have h1 := thm1569LimitDefectField_eq_of_chartIndep hA hlim hZ hWS hx₀ hCB hS hSc h₀ hs₀ hv hvc
    hW
  refine ⟨h1, ?_⟩
  have hL : ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s₀ < s →
      s < x₀.time → ∀ y : c.Carrier,
      c.toRegularPartChart.pullback (fun z : R.flow.regularPart =>
          thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt
            z) s y =
        thm1569LimitDefectChartFun R.flow (Module.finrank ℝ E) x₀ c c₀ s₀ (interior_subset h₀)
          v Wt s y := by
    intro c s hs hs₀' hs₁ y
    have hdef : thm1569LimitDefectChartFun R.flow (Module.finrank ℝ E) x₀ c c₀ s₀
        (interior_subset h₀) v Wt s y =
        thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c c₀ s s₀ hs.1
          (interior_subset h₀) v Wt y :=
      dite_eq_left hs.1
    exact (c.toRegularPartChart.pullback_of_mem _ hs y).trans
      ((h1 c (y, ⟨s, hs.1⟩) hs₀' hs₁).trans hdef.symm)
  refine ⟨fun ψ hψ => ?_, fun ψ hψ y s hsJ => ?_⟩
  · obtain ⟨c, rfl⟩ := hψ
    exact (hB Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc Wt hW c).1.congr
      fun q hq => hL c q.2 hq.2.1 hq.2.2.1 hq.2.2.2 q.1
  · obtain ⟨c, rfl⟩ := hψ
    have hBc := hB Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc Wt hW c
    have hfun : c.toRegularPartChart.pullback (fun z : R.flow.regularPart =>
          thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt
            z) s =
        thm1569LimitDefectChartFun R.flow (Module.finrank ℝ E) x₀ c c₀ s₀ (interior_subset h₀)
          v Wt s :=
      funext (hL c s s.2 hsJ.1 hsJ.2)
    have hder : derivWithin (fun r => c.toRegularPartChart.pullback
          (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀
            c₀ s₀ (interior_subset h₀) v Wt z) r y)
          (c.toRegularPartChart.times ∩ Ioo s₀ x₀.time) s =
        derivWithin (fun r => thm1569LimitDefectChartFun R.flow (Module.finrank ℝ E) x₀ c c₀ s₀
          (interior_subset h₀) v Wt r y) (c.openTimes ∩ Ioo s₀ x₀.time) s :=
      derivWithin_congr (fun r hr => hL c r hr.1 hr.2.1 hr.2.2 y) (hL c s s.2 hsJ.1 hsJ.2 y)
    have e := congrArg₂ (fun a b : ℝ => a - b) hder
      (congrArg (fun g => laplacianAt (leviCivitaFamily c.metric) (s : ℝ) g y) hfun)
    exact e.trans (sub_eq_zero.2 (hBc.2 y s s.2 hsJ.1 hsJ.2))

/-- **(L-eq-chart) from its regular and end-time cases.** -/
theorem thm1569LimitDefectChartIndep_of_children
    (hAr : Thm1569LimitDefectChartIndepRegStatement.{u} E)
    (hAe : Thm1569LimitDefectChartIndepEndStatement.{u} E) :
    Thm1569LimitDefectChartIndepStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc Wt hW c c' p p' hpp
  by_cases hreg : c.toSpaceTime p ∈ R.flow.regularPart
  · exact hAr Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc Wt hW c c' p p' hpp
      hreg
  · exact hAe Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc Wt hW c c' p p' hpp
      hreg

/-- **(L-eq) over the three leaves** (L-eq-chart-reg), (L-eq-chart-end), (L-eq-heat). -/
theorem thm1569LimitDefectHeatEq_of_children'
    (hAr : Thm1569LimitDefectChartIndepRegStatement.{u} E)
    (hAe : Thm1569LimitDefectChartIndepEndStatement.{u} E)
    (hB : Thm1569LimitDefectChartHeatStatement.{u} E) :
    Thm1569LimitDefectHeatEqStatement.{u} E :=
  thm1569LimitDefectHeatEq_of_children (thm1569LimitDefectChartIndep_of_children hAr hAe) hB

end RicciFlow.Bamler.Structure
