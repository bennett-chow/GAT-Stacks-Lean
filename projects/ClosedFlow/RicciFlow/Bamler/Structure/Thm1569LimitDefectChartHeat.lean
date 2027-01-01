/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LimitDefectHeatEq

/-! # Theorem 15.69, (15.71), limit route: the split of (L-eq-heat) (J781)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71),
l.5615–5709, the computation l.5629–5636 read on the limit. Research note:
the project notes, §2 (L-eq).

The child (L-eq-heat) `Thm1569LimitDefectChartHeatStatement` of the (L-eq) split (J767) is closed
here over three named children. In a regular chart `c`, at chart times `s ∈ J`,
`J = I'° ∩ (s₀, 𝔱(x₀))`, the chart reading of the defect is
`Λ_c(q, s) = Λ^M_c(q, s) + τ₀ Λ^D_c(q, s)` with
* `Λ^M_c(q, s) = τ (∂_s U(c(q, s)) - ⟨∇f, ∇U⟩_{g_s}(q))`, `τ = 𝔱(x₀) - s`, `U` the reproduced
  value of `v` (`thm1569LimitDefectChartMainFun`);
* `Λ^D_c(q, s) = ∂_h u''^∞_h(c(q, s))|_{h = s₀}` (`thm1569LimitDefectChartTransFun`).

Children:
* (he-U) `Thm1569LimitReproducedChartHeatStatement`: the chart reading of `U` is `C^∞` on
  `M' × J` and solves the heat equation there;
* (he-comm) `Thm1569LimitDefectChartCommStatement`: given (he-U), `Λ^M_c` is a `C²` heat solution
  on `M' × J` (the commutator identity `□(τ(∂_t - ∇f)U) = 2τ S · ∇²U - ∇F · ∇U` with `S = 0`,
  `F = 0`);
* (he-∂h) `Thm1569LimitDefectChartTransHeatStatement`: `Λ^D_c` is a `C²` heat solution on
  `M' × J`.

## Result

* `IsChartHeatOn.add_const_mul`: generic, a combination `P + a Q` of two `C²` chart heat
  solutions is a `C²` chart heat solution;
* `thm1569LimitDefectChartFun_eq_main_add`: the decomposition `Λ_c = Λ^M_c + τ₀ Λ^D_c`;
* `thm1569LimitDefectChartHeat_of_children : Thm1569LimitDefectChartHeatStatement E` over
  (he-U), (he-comm), (he-∂h).

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt` in new statements, unproved (g)-type
Statement, SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall`
lemma, `Box216BridgeTransport`, `Thm1569TensorStatement` binder, CSR binder, `hDevWA`, spine box,
`d_s|ℛ = d_g` or time-shift invariance is used.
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

/-! ## Generic: linear combinations of chart heat solutions -/

section Generic

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]

/-- **A `C²` chart heat solution on `M × J`**: `(y, s) ↦ P s y` is `C²` on `M × J` and
`∂_s P = Δ_{g_s} P` (derivative within `J`) at every time of `J`. -/
def IsChartHeatOn (g : ℝ → SmoothRiemannianMetric IM M) (J : Set ℝ) (P : ℝ → M → ℝ) : Prop :=
  ContMDiffOn (IM.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 (fun q : M × ℝ => P q.2 q.1) (univ ×ˢ J) ∧
    ∀ (y : M) (s : ℝ), s ∈ J →
      derivWithin (fun r => P r y) J s = laplacianAt (leviCivitaFamily g) s (P s) y

/-- **`P + a Q` of two `C²` chart heat solutions is one.** -/
theorem IsChartHeatOn.add_const_mul {g : ℝ → SmoothRiemannianMetric IM M} {J : Set ℝ}
    {P Q : ℝ → M → ℝ} (hP : IsChartHeatOn g J P) (hQ : IsChartHeatOn g J Q) (a : ℝ) :
    IsChartHeatOn g J (fun s y => P s y + a * Q s y) := by
  have hsl : ∀ {R : ℝ → M → ℝ}, IsChartHeatOn g J R → ∀ s ∈ J,
      ContMDiff IM 𝓘(ℝ, ℝ) 2 (R s) := fun {R} hR s hs => by
    have hι : ContMDiff IM (IM.prod 𝓘(ℝ, ℝ)) 2 (fun y : M => (y, s)) :=
      contMDiff_id.prodMk contMDiff_const
    exact contMDiffOn_univ.1 (hR.1.comp hι.contMDiffOn fun y _ => ⟨mem_univ y, hs⟩)
  have htm : ∀ {R : ℝ → M → ℝ}, IsChartHeatOn g J R → ∀ y : M,
      DifferentiableOn ℝ (fun r => R r y) J := fun {R} hR y => by
    have hκ : ContMDiff 𝓘(ℝ, ℝ) (IM.prod 𝓘(ℝ, ℝ)) 2 (fun r : ℝ => (y, r)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (contMDiffOn_iff_contDiffOn.1
      (hR.1.comp hκ.contMDiffOn fun r hr => ⟨mem_univ y, hr⟩)).differentiableOn (by simp)
  have hQa : ∀ s ∈ J, ContMDiff IM 𝓘(ℝ, ℝ) 2 (fun y => a * Q s y) :=
    fun s hs => contMDiff_const.mul (hsl hQ s hs)
  refine ⟨hP.1.add (contMDiffOn_const.mul hQ.1), fun y s hs => ?_⟩
  beta_reduce
  have hsm : laplacianAt (leviCivitaFamily g) s (fun y' => a * Q s y') y =
      a * laplacianAt (leviCivitaFamily g) s (Q s) y :=
    laplacianAt_smul (leviCivitaFamily g) s a
      (fun y' => (hsl hQ s hs y').mdifferentiableAt (by simp))
      ((gradientFun_contMDiffAt_one (g s) (hsl hQ s hs y)).mdifferentiableAt (by simp))
  rw [derivWithin_fun_add (htm hP y s hs) ((htm hQ y s hs).const_mul a),
    derivWithin_const_mul a (htm hQ y s hs), hP.2 y s hs, hQ.2 y s hs, ← hsm]
  exact (laplacianAt_add (leviCivitaFamily g) s
    (fun y' => (hsl hP s hs y').mdifferentiableAt (by simp))
    (fun y' => (hQa s hs y').mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt_one (g s) (hsl hP s hs y)).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt_one (g s) (hQa s hs y)).mdifferentiableAt (by simp))).symm

end Generic

/-! ## The two pieces of the chart defect -/

section Objects

variable {I : Set ℝ}

open Classical in
/-- **The main piece** `Λ^M_c(q, s) = τ (∂_s U(c(q, s)) - ⟨∇f, ∇U⟩_{g_s}(q))`, `τ = 𝔱(x₀) - s`,
`U = thm1569ReproducedValue … v`, extended by `0` off the chart interval. -/
def thm1569LimitDefectChartMainFun (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c c₀ : F.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ c₀.times) (v : c₀.Carrier → ℝ) (s : ℝ)
    (q : c.Carrier) : ℝ :=
  if h : s ∈ c.times then
    ((x₀.time : ℝ) - s) *
      (deriv (fun σ => c.chartValue (thm1569ReproducedValue F c₀ h₀ v) σ q) s -
        (c.metric s).inner q
          (gradientFun (c.metric s)
            (fun q' => thm1569Potential F n x₀ (c.toSpaceTime (q', ⟨s, h⟩))) q)
          (gradientFun (c.metric s)
            (fun q' => thm1569ReproducedValue F c₀ h₀ v (c.toSpaceTime (q', ⟨s, h⟩))) q))
  else 0

open Classical in
/-- **The transport piece** `Λ^D_c(q, s) = ∂_h u''^∞_h(c(q, s))|_{h = s₀}`, extended by `0` off
the chart interval. -/
def thm1569LimitDefectChartTransFun (F : MetricFlow.{u} I) (c c₀ : F.RegularChart)
    (Wt : ℝ → c₀.Carrier → ℝ) (s₀ s : ℝ) (q : c.Carrier) : ℝ :=
  if h : s ∈ c.times then
    deriv (fun h' => thm1569TransportedValue F c₀ Wt h' (c.toSpaceTime (q, ⟨s, h⟩))) s₀
  else 0

/-- **The decomposition** `Λ_c = Λ^M_c + τ₀ Λ^D_c`, `τ₀ = 𝔱(x₀) - s₀`. -/
theorem thm1569LimitDefectChartFun_eq_main_add (F : MetricFlow.{u} I) (n : ℕ)
    (x₀ : F.SpaceTime) (c c₀ : F.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ c₀.times)
    (v : c₀.Carrier → ℝ) (Wt : ℝ → c₀.Carrier → ℝ) :
    thm1569LimitDefectChartFun F n x₀ c c₀ s₀ h₀ v Wt = fun s q =>
      thm1569LimitDefectChartMainFun F n x₀ c c₀ s₀ h₀ v s q +
        ((x₀.time : ℝ) - s₀) * thm1569LimitDefectChartTransFun F c c₀ Wt s₀ s q := by
  funext s q
  unfold thm1569LimitDefectChartFun thm1569LimitDefectChartMainFun
    thm1569LimitDefectChartTransFun
  split_ifs with h
  · rfl
  · simp

end Objects

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (he-U): the reproduced value is a smooth heat flow in every regular chart.** Setting
of `Thm1569LimitDefectChartHeatStatement`. In every regular chart `c`, the chart reading
`(q, s) ↦ U(c(q, s))`, `U(x) = ∫ v(p) K(x; c₀(p, s₀)) dg_{s₀}(p)`, is `C^∞` on
`M' × J`, `J = I'° ∩ (s₀, 𝔱(x₀))`, and `∂_s U = Δ_{g'_s} U` there.

*Why true.* For `s > s₀` the kernel `K(c(q, s); c₀(p, s₀))` is jointly smooth in `(q, s, p)`
(regular-chart condition (4), Bamler II Theorem 9.12(c)) and solves `□ K = 0` in its first slot;
`v` is smooth with compact support, so every `(q, s)`-derivative passes under the integral
(`ContMDiff.integral_smul_compact_support`, as in J761's `thm1569ReproducedSliceSmooth`) and
`□ U = ∫ v □K = 0`. *Model check:* static `ℝⁿ`: `U` is the Euclidean heat flow of `v`.
Est. 80–120. -/
def Thm1569LimitReproducedChartHeatStatement : Prop :=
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
          ∀ c : R.flow.RegularChart,
            ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
              (fun q : c.Carrier × ℝ =>
                c.chartValue (thm1569ReproducedValue R.flow c₀ (interior_subset h₀) v) q.2 q.1)
              (univ ×ˢ (c.openTimes ∩ Ioo s₀ x₀.time)) ∧
            ∀ (y : c.Carrier) (s : ℝ), s ∈ c.openTimes ∩ Ioo s₀ x₀.time →
              derivWithin (fun r => c.chartValue
                  (thm1569ReproducedValue R.flow c₀ (interior_subset h₀) v) r y)
                  (c.openTimes ∩ Ioo s₀ x₀.time) s =
                laplacianAt (leviCivitaFamily c.metric) s
                  (c.chartValue (thm1569ReproducedValue R.flow c₀ (interior_subset h₀) v) s) y

variable (E) in
/-- **Child (he-comm): the commutator identity on the soliton.** Setting of
`Thm1569LimitDefectChartHeatStatement`, plus the conclusion of (he-U) for the chart `c`. Then
`Λ^M_c = τ (∂_s - ∇f) U` is a `C²` chart heat solution on `M' × J`.

*Why true* (TeX l.5629–5636). In the chart `∂_s g = -2 Ric` (regular-chart condition) and `f`
satisfies `∂_s f = -Δf + |∇f|² - R + n/(2τ)` (`K(x₀; ·)` solves the conjugate heat equation).
For a heat flow `U`, `□(τ(∂_s - ∇f)U) = 2τ S · ∇²U - ∇F · ∇U` with
`S = Ric + ∇²f - g/(2τ)` and `F = □(τf) + n/2 + W`. `S = 0` is `Thm1569SolitonEq`; its trace with
`Thm1569ScalarEq` gives `F = 0`. `C²` regularity: `U` is `C^∞` and `f` is `C^∞` on the chart
(the kernel is smooth and positive). *Model check:* Gaussian soliton, `∇f = x/(2τ)`, `U` a
Euclidean heat flow: `□(τ ∂_t U) = -∂_t U = □(x · ∇U / 2)`, so `τ(∂_t - ∇f)U` is a heat flow.
Est. 150–250 (the commutator computation in a chart). -/
def Thm1569LimitDefectChartCommStatement : Prop :=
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
          ∀ c : R.flow.RegularChart,
            (ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
              (fun q : c.Carrier × ℝ =>
                c.chartValue (thm1569ReproducedValue R.flow c₀ (interior_subset h₀) v) q.2 q.1)
              (univ ×ˢ (c.openTimes ∩ Ioo s₀ x₀.time)) ∧
            ∀ (y : c.Carrier) (s : ℝ), s ∈ c.openTimes ∩ Ioo s₀ x₀.time →
              derivWithin (fun r => c.chartValue
                  (thm1569ReproducedValue R.flow c₀ (interior_subset h₀) v) r y)
                  (c.openTimes ∩ Ioo s₀ x₀.time) s =
                laplacianAt (leviCivitaFamily c.metric) s
                  (c.chartValue (thm1569ReproducedValue R.flow c₀ (interior_subset h₀) v) s)
                  y) →
            IsChartHeatOn c.metric (c.openTimes ∩ Ioo s₀ x₀.time)
              (thm1569LimitDefectChartMainFun R.flow (Module.finrank ℝ E) x₀ c c₀ s₀
                (interior_subset h₀) v)

variable (E) in
/-- **Child (he-∂h): the `∂_h u''` piece is a heat flow.** Setting of
`Thm1569LimitDefectChartHeatStatement`. In every regular chart `c`,
`Λ^D_c(q, s) = ∂_h u''^∞_h(c(q, s))|_{h = s₀}` is a `C²` chart heat solution on `M' × J`.

*Why true.* By (K-W-D) (J719, `thm1569TransportedValueDeriv`; `Wt` jointly smooth with supports
in one compact set near `s₀`, `∂_h dg_h = -R dg_h`),
`Λ^D_c(q, s) = ∫ ((∇f · ∇v - R v)(p) K(x; c₀(p, s₀)) + v(p) ∂_σ K(x; c₀(p, σ))|_{s₀}) dg_{s₀}`,
`x = c(q, s)`. Both kernels are jointly smooth in `(q, s, p)` for `s > s₀` and solve `□ = 0` in
`x` (the second is the `σ`-derivative of a family of solutions); differentiate under the integral
as in (he-U). *Model check:* Gaussian soliton, `f = |x|²/(4τ)`: `∂_h u''` is the heat flow of
`∇f · ∇v - Δv` from time `s₀`. Est. 100–150. -/
def Thm1569LimitDefectChartTransHeatStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₀ : ℝ) (_h₀ : s₀ ∈ interior c₀.times), s₀ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ c : R.flow.RegularChart,
            IsChartHeatOn c.metric (c.openTimes ∩ Ioo s₀ x₀.time)
              (thm1569LimitDefectChartTransFun R.flow c c₀ Wt s₀)

/-! ## The glue -/

/-- **(L-eq-heat) over (he-U), (he-comm) and (he-∂h).** -/
theorem thm1569LimitDefectChartHeat_of_children
    (hU : Thm1569LimitReproducedChartHeatStatement.{u} E)
    (hC : Thm1569LimitDefectChartCommStatement.{u} E)
    (hD : Thm1569LimitDefectChartTransHeatStatement.{u} E) :
    Thm1569LimitDefectChartHeatStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc Wt hW c
  have hM := hC Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc c
    (hU Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc c)
  have hT := hD Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hS hSc c₀ s₀ h₀ hs₀ v hv hvc Wt hW c
  have h := hM.add_const_mul hT ((x₀.time : ℝ) - s₀)
  rw [thm1569LimitDefectChartFun_eq_main_add]
  exact ⟨h.1, fun y s h1 h2 h3 => h.2 y s ⟨h1, h2, h3⟩⟩

end RicciFlow.Bamler.Structure
