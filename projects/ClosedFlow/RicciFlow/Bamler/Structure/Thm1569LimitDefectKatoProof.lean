/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LimitDefectMassPrimed

/-! # Theorem 15.69, (L-kato′): the split into far cutoffs and the Kato estimate (J785)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71) on the limit
(l.5615–5709), with the cutoff argument of Theorem 15.28(d) (l.5135–5200). Research note
`the project notes`, §2, (L-kato) with correction (C2).

The node (L-kato′) `Thm1569LimitDefectKatoStatement'` (J774) is closed here over two named
children, through an intermediate node:

* (K-cont) `Thm1569LimitDefectKatoContStatement`: (L-kato′) with "each `φ_L` is continuous on an
  open set and `≡ 1` off it" in place of Borel measurability. Proved from (K-far) and (K-est)
  (`thm1569LimitDefectKatoCont_of_children`).
* (K-far) `Thm1569LimitFarCutoffStatement`: far cutoffs `φ_L = η ∘ w_L` (`w_L` the heat flow from
  `s₀` of a `10/L`-Lipschitz bump on `B(z, 2L)`, l.5168–5185), extended by `1` off
  `ℛ_{(s₀, 0)}`: continuous on that open set, `[0, 1]`-valued, `→ 1` on `ℛ_{<0}`, `C²` with
  `|□ φ_L|, |∇ φ_L| ≤ Cw / L` on `ℛ_{(s₀, s₁]}`, and `φ_L ≡ 0` on `ℛ_{(s₀, s₁]} ∖ P*(x₀; A(L))`.
* (K-est) `Thm1569LimitDefectKatoFarStatement`: for every such family, the Kato bound
  (`□ √(D² + δ²) ≤ 0`, worldline integration, only the `Δη_r` from `□η_r` moved by parts).
* `measurable_of_continuousOn_of_eqOn_one` (proved): continuous on an open set and `≡ 1` off it
  implies Borel measurable. `thm1569LimitDefectKato'_of_cont` (proved): (K-cont) ⇒ (L-kato′).
* `thm1569LimitDefectKato'_of_children`, `thm1569_four_coneALE_limitRoute'''''`: (L-kato′) and
  Theorem 15.69 at `Δ = 4` over (K-far), (K-est) and J774's other leaves.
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

/-! ## Measurability -/

/-- A real function on a topological space that is continuous on an open set `U` and `≡ 1` off
`U` is Borel measurable. -/
theorem measurable_of_continuousOn_of_eqOn_one {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    {U : Set X} (hU : IsOpen U) (hg : ContinuousOn g U) (h1 : EqOn g 1 Uᶜ) :
    Measurable g := by
  have : BorelSpace X := borelSpace_borelOf X
  classical
  have hpw : g = U.piecewise g (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : z ∈ U
    · simp [Set.piecewise, hz]
    · simp [Set.piecewise, hz, h1 hz]
  rw [hpw]
  exact hg.measurable_piecewise continuousOn_const hU.measurableSet

/-! ## The predicates -/

section Predicates

variable (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hI : R.times.OrdConnected)
  (hIn : R.times.Nontrivial)
  (hcompat : ∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)

/-- **The Kato/cutoff bound with piecewise-continuous far cutoffs**: `Thm1569LimitDefectKatoBound'`
with `∀ L, Measurable (φ_L)` replaced by "`φ_L` is continuous on an open set `U_L` and `≡ 1` off
it" (intended `U_L = ℛ_{(s₀, 0)}`). -/
def Thm1569LimitDefectKatoBoundCont (x₀ : R.flow.SpaceTime) (Rad : R.flow.SpaceTime → ℝ≥0∞)
    (η : ℝ → R.flow.regularPart → ℝ) (m : (R.flow.SpaceTime → ℝ) → ℝ≥0∞) : Prop :=
  ∃ Cf : ℝ, 0 ≤ Cf ∧ ∃ φL : ℕ → R.flow.SpaceTime → ℝ,
    (∀ L, ∃ U : Set R.flow.SpaceTime, IsOpen U ∧ ContinuousOn (φL L) U ∧ EqOn (φL L) 1 Uᶜ) ∧
    (∀ L z, φL L z ∈ Icc (0 : ℝ) 1) ∧
    (∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) < 0 →
      Tendsto (fun L => φL L z) atTop (𝓝 1)) ∧
    ∀ L : ℕ, 1 ≤ L → ∃ (A Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times) (CL : ℝ),
      ∀ r : ℝ≥0, 0 < r → (r : ℝ) < 1 →
        m (fun z => φL L z * thm1569CutoffAt R.flow η r z) ≤
          ENNReal.ofReal (CL / (r : ℝ) ^ 3) *
            (∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
                Rad x ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) ∧
                (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}) +
          ENNReal.ofReal (Cf / L)

variable {R hI hIn hcompat} in
/-- The piecewise-continuous Kato bound implies the primed one: each `φ_L` is Borel measurable
(`measurable_of_continuousOn_of_eqOn_one`). -/
theorem Thm1569LimitDefectKatoBoundCont.katoBound' {x₀ : R.flow.SpaceTime}
    {Rad : R.flow.SpaceTime → ℝ≥0∞} {η : ℝ → R.flow.regularPart → ℝ}
    {m : (R.flow.SpaceTime → ℝ) → ℝ≥0∞}
    (h : Thm1569LimitDefectKatoBoundCont R hI hIn hcompat x₀ Rad η m) :
    Thm1569LimitDefectKatoBound' R hI hIn hcompat x₀ Rad η m := by
  obtain ⟨Cf, hCf, φL, hc, h01, h1, hb⟩ := h
  refine ⟨Cf, hCf, φL, fun L => ?_, h01, h1, hb⟩
  obtain ⟨U, hU, hcU, h1U⟩ := hc L
  exact measurable_of_continuousOn_of_eqOn_one hU hcU h1U

/-- **The far cutoff family** (TeX l.5168–5200) on `ℛ_{(s₀, s₁]}` with constant `Cw`: each `φ_L`
is continuous on an open set and `≡ 1` off it, `[0, 1]`-valued, `φ_L → 1` on `ℛ_{<0}`, and for
`L ≥ 1`: `□ φ_L = g_L` on `ℛ_{(s₀, x₀.time)}` (so `φ_L ∈ C²` there) with `|g_L| ≤ Cw / L` and
`|∇ φ_L| ≤ Cw / L` on `ℛ_{(s₀, s₁]}`. The support condition is `Thm1569FarCutoffSupport`. -/
def Thm1569FarCutoffFamily (x₀ : R.flow.SpaceTime) (s₀ s₁ Cw : ℝ)
    (φL : ℕ → R.flow.SpaceTime → ℝ) : Prop :=
  (∀ L, ∃ U : Set R.flow.SpaceTime, IsOpen U ∧ ContinuousOn (φL L) U ∧ EqOn (φL L) 1 Uᶜ) ∧
  (∀ L z, φL L z ∈ Icc (0 : ℝ) 1) ∧
  (∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) < 0 →
    Tendsto (fun L => φL L z) atTop (𝓝 1)) ∧
  ∀ L : ℕ, 1 ≤ L →
    (∃ g : R.flow.regularPart → ℝ,
      (thm1560Spacetime R.flow hI hIn hcompat).HeatOperatorEqOn (Ioo s₀ x₀.time)
        (fun z : R.flow.regularPart => φL L z) g ∧
      ∀ z : R.flow.regularPart, s₀ < ((z : R.flow.SpaceTime).time : ℝ) →
        ((z : R.flow.SpaceTime).time : ℝ) ≤ s₁ → |g z| ≤ Cw / L) ∧
    ∀ φ ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas, ∀ (y : φ.Carrier) (s : φ.times),
      s₀ < (s : ℝ) → (s : ℝ) ≤ s₁ →
      _root_.Bamler.StdParabolic.funDerivNorm (φ.metric s) 1
          (φ.pullback (fun z : R.flow.regularPart => φL L z) s) y ≤ Cw / L

/-- **The support of a far cutoff**: `ψ ≡ 0` on `ℛ_{(s₀, s₁]} ∖ P*(x₀; A, Tm, 0)`
(TeX (`eq_supp_phi_L_P_var`), l.5187). -/
def Thm1569FarCutoffSupport (x₀ : R.flow.SpaceTime) (s₀ s₁ : ℝ) (ψ : R.flow.SpaceTime → ℝ)
    (A Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times) : Prop :=
  ∀ z : R.flow.regularPart, s₀ < ((z : R.flow.SpaceTime).time : ℝ) →
    ((z : R.flow.SpaceTime).time : ℝ) ≤ s₁ →
    (z : R.flow.SpaceTime) ∉ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase → ψ z = 0

end Predicates

/-! ## The children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Node (K-cont): (L-kato′) with piecewise-continuous far cutoffs.** Exactly
`Thm1569LimitDefectKatoStatement'` with the conclusion `Thm1569LimitDefectKatoBoundCont`.
Proved from (K-far) and (K-est) below. -/
def Thm1569LimitDefectKatoContStatement : Prop :=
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
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
            (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
            (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ) (Cb : ℝ),
          Thm1560IsLimitCutoff R hI hIn hcompat 4 C₀ Rad η → 0 ≤ Cb →
          ((∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times), s₀ < (p.2 : ℝ) →
              (p.2 : ℝ) < x₀.time →
              thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀)
                  v Wt (c.toSpaceTime p) =
                thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c c₀ p.2 s₀ p.2.2
                  (interior_subset h₀) v Wt p.1) ∧
            (thm1560Spacetime R.flow hI hIn hcompat).SolvesHeatEquationOn (Ioo s₀ x₀.time)
              (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt z)) →
          (∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) = s₀ →
            Tendsto (fun w : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt w)
              (𝓝[{w : R.flow.regularPart | s₀ < ((w : R.flow.SpaceTime).time : ℝ)}] z) (𝓝 0)) →
          Thm1569LimitDefectBounds R hI hIn hcompat
              (thm1569Potential R.flow (Module.finrank ℝ E) x₀)
              (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt z) Rad s₀ s₁ Cb →
          Thm1569LimitDefectKatoBoundCont R hI hIn hcompat x₀ Rad η
            (thm1569LimitDefectCutoffMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
              (interior_subset h₁) (interior_subset h₀) v Wt)

variable (E) in
/-- **Child (K-far): the far cutoffs of Theorem 15.28(d)** (TeX l.5168–5200). Setting of the
limit (no defect data): for `s₀ < s₁ < x₀.time = 0` there are `Cw ≥ 0` and a far cutoff family
(`Thm1569FarCutoffFamily`) such that each `φ_L` (`L ≥ 1`) vanishes on
`ℛ_{(s₀, s₁]} ∖ P*(x₀; A(L), Tm(L), 0)`.

*Why true.* Let `z` be an `H_n`-centre of `x₀` at time `s₀`, `w*_L` a `10/L`-Lipschitz bump
(`≡ 1` on `B(z, L)`, `≡ 0` off `B(z, 2L)`, smooth on `ℛ_{s₀}`, row approximants with
`|∇w*_{L,i}| ≤ 10/L`), `w_L` its heat flow on `𝒳_{[s₀, 0)}`, `φ_L = η ∘ w_L` on `ℛ_{(s₀, 0)}`
(`η ≡ 0` on `[0, .1]`, `≡ 1` on `[.9, 1]`, `|η'|, |η''| ≤ 100`) and `φ_L = 1` elsewhere. Then
`|∇w_L| ≤ 10/L` (row limits), `□ φ_L = -η''(w_L)|∇w_L|²`, so `|□ φ_L| ≤ 10⁴/L²`; `w_L(y) ≥
ν_{y;s₀}(B(z, L)) → 1` (`φ_L → 1`); and `w_L(y) ≤ H_n|s₀| / (A - 2√(H_n|s₀|) - 2L)² ≤ .1` off
`P*(x₀; A, |s₀|)` for `A = A(L)` large (l.5187–5200), with `Tm = -s₀`. `U_L = ℛ_{(s₀, 0)}` is open.
*Model check:* Gaussian soliton: `w_L` the Euclidean heat flow of a radial bump. Est. 150. -/
def Thm1569LimitFarCutoffStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
        ∀ (s₁ s₀ : ℝ), s₀ < s₁ → s₁ < x₀.time →
          ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
            (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
          ∃ Cw : ℝ, 0 ≤ Cw ∧ ∃ φL : ℕ → R.flow.SpaceTime → ℝ,
            Thm1569FarCutoffFamily R hI hIn hcompat x₀ s₀ s₁ Cw φL ∧
            ∀ L : ℕ, 1 ≤ L → ∃ (A Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times),
              Thm1569FarCutoffSupport R x₀ s₀ s₁ (φL L) A Tm hbase

variable (E) in
/-- **Child (K-est): the Kato estimate for a given far cutoff family** (TeX l.5135–5160 with
correction (C2) of the note). Setting of (L-kato′); for every far cutoff family `φ_L` with constant
`Cw` there is `Cf ≥ 0` such that for every `L ≥ 1` and every `P*(x₀; A, Tm, 0)` containing the
support of `φ_L` on `ℛ_{(s₀, s₁]}`, `m(φ_L η_r) ≤ C(L) r⁻³ |{0 < r̃ ≤ 2r} ∩ P*| + Cf / L` for
`0 < r < 1`.

*Why true.* `□ √(D² + δ²) ≤ 0` by (L-eq); with `ψ = φ_L η_r` integrate `|D| ψ dν` along worldlines
from `s₀` (Lemma 15.27(b6), (L-init) with the (L-bd) majorant) to `s₁`, move only the `Δη_r` of
`□η_r` onto `|D| φ_L v` by parts, let `δ → 0`. Terms with `∇η_r` or `∂_t η_r` live on
`{r ≤ r̃ ≤ 2r} ∩ P*` (b1, b2, support) and are `≤ C(L) r⁻³` pointwise by (L-bd), (b3), `Cw`. The
rest is `≤ (Cw / L) ∫∫ |D| (1 + 2|∇f|) dν dt`, finite (`∫∫ D² dν < ∞` by Bochner on the rows and
(15.72), Fatou; `∫∫ |∇f|² dν < ∞`) and independent of `L`. *Model check:* Gaussian soliton:
`D ≡ 0`. Est. 200. -/
def Thm1569LimitDefectKatoFarStatement : Prop :=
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
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
            (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
            (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ) (Cb : ℝ),
          Thm1560IsLimitCutoff R hI hIn hcompat 4 C₀ Rad η → 0 ≤ Cb →
          ((∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times), s₀ < (p.2 : ℝ) →
              (p.2 : ℝ) < x₀.time →
              thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀)
                  v Wt (c.toSpaceTime p) =
                thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c c₀ p.2 s₀ p.2.2
                  (interior_subset h₀) v Wt p.1) ∧
            (thm1560Spacetime R.flow hI hIn hcompat).SolvesHeatEquationOn (Ioo s₀ x₀.time)
              (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt z)) →
          (∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) = s₀ →
            Tendsto (fun w : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt w)
              (𝓝[{w : R.flow.regularPart | s₀ < ((w : R.flow.SpaceTime).time : ℝ)}] z) (𝓝 0)) →
          Thm1569LimitDefectBounds R hI hIn hcompat
              (thm1569Potential R.flow (Module.finrank ℝ E) x₀)
              (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt z) Rad s₀ s₁ Cb →
          ∀ (Cw : ℝ) (φL : ℕ → R.flow.SpaceTime → ℝ), 0 ≤ Cw →
            Thm1569FarCutoffFamily R hI hIn hcompat x₀ s₀ s₁ Cw φL →
            ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ L : ℕ, 1 ≤ L →
              ∀ (A Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times),
                Thm1569FarCutoffSupport R x₀ s₀ s₁ (φL L) A Tm hbase →
                ∃ CL : ℝ, ∀ r : ℝ≥0, 0 < r → (r : ℝ) < 1 →
                  thm1569LimitDefectCutoffMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
                      (interior_subset h₁) (interior_subset h₀) v Wt
                      (fun z => φL L z * thm1569CutoffAt R.flow η r z) ≤
                    ENNReal.ofReal (CL / (r : ℝ) ^ 3) *
                      (∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
                        {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧
                          0 < Rad x ∧ Rad x ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) ∧
                          (x : R.flow.SpaceTime) ∈
                            R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}) +
                    ENNReal.ofReal (Cf / L)

/-! ## The glue -/

/-- **(K-cont) over (K-far) and (K-est).** The far cutoff family is obtained once, from (K-far);
for each `L ≥ 1` its `P*(x₀; A(L), Tm(L))` is obtained once and passed to (K-est). -/
theorem thm1569LimitDefectKatoCont_of_children
    (hfar : Thm1569LimitFarCutoffStatement.{u} E)
    (hest : Thm1569LimitDefectKatoFarStatement.{u} E) :
    Thm1569LimitDefectKatoContStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v hv hvc Wt hWt
    hI hIn hcompat C₀ Rad η Cb hcut hCb hE hIz hB
  obtain ⟨Cw, hCw, φL, hfam, hsupp⟩ :=
    hfar Y Z hlim φ R C hZ hWS x₀ hx₀ s₁ s₀ h01 h1x hI hIn hcompat
  obtain ⟨Cf, hCf, hbd⟩ := hest Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀
    h01 h1x v hv hvc Wt hWt hI hIn hcompat C₀ Rad η Cb hcut hCb hE hIz hB Cw φL hCw hfam
  obtain ⟨hc, h01', h1', -⟩ := hfam
  refine ⟨Cf, hCf, φL, hc, h01', h1', fun L hL => ?_⟩
  obtain ⟨A, Tm, hbase, hS⟩ := hsupp L hL
  obtain ⟨CL, hCL⟩ := hbd L hL A Tm hbase hS
  exact ⟨A, Tm, hbase, CL, hCL⟩

/-- **(L-kato′) from (K-cont)**: piecewise-continuous far cutoffs are Borel measurable. -/
theorem thm1569LimitDefectKato'_of_cont (hcont : Thm1569LimitDefectKatoContStatement.{u} E) :
    Thm1569LimitDefectKatoStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v hv hvc Wt hWt
    hI hIn hcompat C₀ Rad η Cb hcut hCb hE hIz hB
  exact (hcont Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v hv hvc
    Wt hWt hI hIn hcompat C₀ Rad η Cb hcut hCb hE hIz hB).katoBound'

/-- **(L-kato′) over (K-far) and (K-est).** -/
theorem thm1569LimitDefectKato'_of_children
    (hfar : Thm1569LimitFarCutoffStatement.{u} E)
    (hest : Thm1569LimitDefectKatoFarStatement.{u} E) :
    Thm1569LimitDefectKatoStatement'.{u} E :=
  thm1569LimitDefectKato'_of_cont (thm1569LimitDefectKatoCont_of_children hfar hest)

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (L-eq), (L-init), (L-bd), (K-far), (K-est)
and `hP`** (box 2.18 binder shape), via J774's `thm1569_four_coneALE_limitRoute''''`. -/
theorem thm1569_four_coneALE_limitRoute'''''
    (heq : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectHeatEqStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hinit : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectInitStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hbd : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectBoundsStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hfar : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitFarCutoffStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hest : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectKatoFarStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_limitRoute'''' heq hinit hbd
    (fun n _ => thm1569LimitDefectKato'_of_children (hfar n) (hest n)) hP

end RicciFlow.Bamler.Structure
