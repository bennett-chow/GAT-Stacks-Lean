/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569TranslationLawLimitRoute
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof
import RicciFlow.Bamler.Structure.Thm1560BackwardNonSurvivorProof
import RicciFlow.Bamler.Spacetime.HeatOperator

/-! # Theorem 15.69, (15.71), limit route: the split of (L-mass) (J753)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71),
l.5615–5709; `η_r` of Lemma 15.27 (`Lem_eta_r_on_RR`, l.4952–4985); the cutoff argument of
Theorem 15.28(d) (l.5091–5200). Research note:
the project notes, §2 with the
corrections (C1) (the sharpened bound `|D| ≲ 1 + √f + r̃⁻¹`) and (C2) (only the `Δη_r` coming
from `□η_r` is integrated by parts).

The node `Thm1569LimitDefectMassZeroStatement` (J744) is closed here over six named children:

* (L-str) `Thm1569LimitTimesIntervalStatement`: `R.times` is a nontrivial interval (proved,
  `thm1569LimitTimesInterval`: `R.times = Iic 0` is part of `IsLimitRowSlabLimit`);
* (L-eq) `Thm1569LimitDefectHeatEqStatement`: the spacetime defect field `D` reads the chart
  defect `Λ` in every regular chart at times in `(s₀, 0)`, and `□ D = 0` on `ℛ_{(s₀, 0)}`;
* (L-init) `Thm1569LimitDefectInitStatement`: `D → 0` at every point of `ℛ_{s₀}` from the future;
* (L-bd) `Thm1569LimitDefectBoundsStatement`: under `CSR(finrank E, 4)` a Lemma 15.27 cutoff
  `(C₀, r̃, η)` at `Δ = 4` with `|D| ≤ C (1 + √f + r̃⁻¹)`, `|∇D| ≤ C (1 + √f)(1 + r̃⁻²)`,
  `|∇f| ≤ C (1 + √f + r̃⁻¹)` on `ℛ_{(s₀, s₁]}`;
* (L-kato) `Thm1569LimitDefectKatoStatement`: for every such cutoff, the Kato/cutoff inequality
  with the `η_r`-terms bounded by `C(L) r⁻³ |{0 < r̃ ≤ 2r} ∩ P*(x₀; A(L))|` and the far terms by
  `C / L` (`Thm1569LimitDefectKatoBound`);
* (L-tube) `Thm1569LimitDefectTubeStatement`: Lemma 15.27(a) at `Δ = 4`, `r → 0`, `L → ∞`
  (Fatou twice) give zero chart mass.

## Result

* `thm1569LimitDefectMassZero_of_children : Thm1569LimitDefectMassZeroStatement E`, using the
  proved `thm1560_compat` for the compatibility of the regular charts;
* `thm1569LimitDefectMassZero_of_children'`: the same over the five open children.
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

/-! ## The objects -/

section Objects

variable {I : Set ℝ}

open Classical in
/-- **The spacetime defect field `D^∞`** (TeX l.5620, l.5707): at a point `z` in the image of a
regular chart `c`, `z = c(q, t)`, the chart defect `Λ_c(q, t)` (`thm1569LimitTranslationDefect`
with `c₁ = c`, `s₁ = t`) for one chosen such chart; `0` elsewhere. (L-eq) says it does not depend
on the chart at times in `(s₀, 0)`. -/
def thm1569LimitDefectField (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₀ : F.RegularChart) (s₀ : ℝ) (h₀ : s₀ ∈ c₀.times) (v : c₀.Carrier → ℝ)
    (Wt : ℝ → c₀.Carrier → ℝ) (z : F.SpaceTime) : ℝ :=
  if h : ∃ (c : F.RegularChart) (p : c.Carrier × c.times), c.toSpaceTime p = z then
    thm1569LimitTranslationDefect F n x₀ h.choose c₀ h.choose_spec.choose.2 s₀
      h.choose_spec.choose.2.2 h₀ v Wt h.choose_spec.choose.1
  else 0

open Classical in
/-- The cutoff `η_r` read at a point of spacetime (`0` off the regular part). -/
def thm1569CutoffAt (F : MetricFlow.{u} I) (η : ℝ → F.regularPart → ℝ) (r : ℝ)
    (z : F.SpaceTime) : ℝ :=
  if hz : z ∈ F.regularPart then η r ⟨z, hz⟩ else 0

/-- **The cut-off `ν`-mass of the defect on the chart slice `c₁(·, s₁)`**:
`∫⁻ |Λ(q)| K(x₀; c₁(q, s₁)) ψ(c₁(q, s₁)) dg_{s₁}(q)`. With `ψ ≡ 1` it is
`thm1569LimitDefectChartMass`. -/
def thm1569LimitDefectCutoffMass (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime)
    (c₁ c₀ : F.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times)
    (v : c₀.Carrier → ℝ) (Wt : ℝ → c₀.Carrier → ℝ) (ψ : F.SpaceTime → ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (|thm1569LimitTranslationDefect F n x₀ c₁ c₀ s₁ s₀ h₁ h₀ v Wt q| *
      c₁.chartValue (F.regularPartHeatKernel x₀) s₁ q * ψ (c₁.toSpaceTime (q, ⟨s₁, h₁⟩)))
    ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)

end Objects

section Predicates

variable (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hI : R.times.OrdConnected)
  (hIn : R.times.Nontrivial)
  (hcompat : ∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)

/-- **The bounds (L-bd)** on `ℛ_{(s₀, s₁]}` with constant `Cb` and radius `Rad = r̃`:
`|D| ≤ Cb (1 + √f + r̃⁻¹)`, `|∇D| ≤ Cb (1 + √f)(1 + r̃⁻²)` and `|∇f| ≤ Cb (1 + √f + r̃⁻¹)`
(gradients read in the charts of the regular-part spacetime). -/
def Thm1569LimitDefectBounds (f : R.flow.SpaceTime → ℝ) (D : R.flow.regularPart → ℝ)
    (Rad : R.flow.SpaceTime → ℝ≥0∞) (s₀ s₁ Cb : ℝ) : Prop :=
  (∀ z : R.flow.regularPart, s₀ < ((z : R.flow.SpaceTime).time : ℝ) →
      ((z : R.flow.SpaceTime).time : ℝ) ≤ s₁ →
      |D z| ≤ Cb * (1 + Real.sqrt (f z) + (Rad z).toReal⁻¹)) ∧
  (∀ φ ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas, ∀ (y : φ.Carrier) (s : φ.times),
      s₀ < (s : ℝ) → (s : ℝ) ≤ s₁ →
      _root_.Bamler.StdParabolic.funDerivNorm (φ.metric s) 1 (φ.pullback D s) y ≤
        Cb * (1 + Real.sqrt (f (φ (y, s)).val)) * (1 + (Rad (φ (y, s)).val).toReal⁻¹ ^ 2)) ∧
  ∀ φ ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas, ∀ (y : φ.Carrier) (s : φ.times),
    s₀ < (s : ℝ) → (s : ℝ) ≤ s₁ →
    _root_.Bamler.StdParabolic.funDerivNorm (φ.metric s) 1
        (φ.pullback (fun z : R.flow.regularPart => f z) s) y ≤
      Cb * (1 + Real.sqrt (f (φ (y, s)).val) + (Rad (φ (y, s)).val).toReal⁻¹)

/-- **The Kato/cutoff bound (output of (L-kato))** for a cut-off mass functional `m`: there are far
cutoffs `φ_L ∈ [0, 1]` with `φ_L → 1` on `ℛ_{<0}` and a constant `Cf` such that for `L ≥ 1` and
`0 < r < 1`, `m(φ_L η_r) ≤ C(L) r⁻³ |{0 < r̃ ≤ 2r} ∩ P*(x₀; A(L), Tm(L))| + Cf / L`. -/
def Thm1569LimitDefectKatoBound (x₀ : R.flow.SpaceTime) (Rad : R.flow.SpaceTime → ℝ≥0∞)
    (η : ℝ → R.flow.regularPart → ℝ) (m : (R.flow.SpaceTime → ℝ) → ℝ≥0∞) : Prop :=
  ∃ Cf : ℝ, 0 ≤ Cf ∧ ∃ φL : ℕ → R.flow.SpaceTime → ℝ,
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

end Predicates

/-! ## The children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (L-str): the limit lives on an interval.** In the setting of Theorem 15.69,
`R.times` is order connected and nontrivial.

*Why true.* By `Thm1569WindowSetting`, for every `a < 0` the window family satisfies `Setting`,
so its limit member is fully defined on `(a, 0]` (`Setting.ordConnected_times`); the limit
member of the window is `R` restricted to `(a, 0]`, hence `(a, 0] ⊆ R.times ⊆ Iic 0` for all
`a < 0`, i.e. `R.times = Iic 0`. *Model check:* static `ℝⁿ` over `(-∞, 0]`. Est. 40–80. -/
def Thm1569LimitTimesIntervalStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      R.times.OrdConnected ∧ R.times.Nontrivial

/-- **(L-str) is proved**: `R.times = Iic 0` is part of `IsLimitRowSlabLimit`. -/
theorem thm1569LimitTimesInterval : Thm1569LimitTimesIntervalStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS
  rw [hZ.2.1]
  exact ⟨ordConnected_Iic, thm1560_nontrivial_Iic⟩

variable (E) in
/-- **Child (L-eq): `□ D^∞ = 0`** (TeX l.5629–5636 on the limit). Setting of
`Thm1569LimitDefectMassZeroStatement` (no CSR). The field `D = thm1569LimitDefectField` reads
the chart defect in every regular chart at times in `(s₀, 0)`, and it solves the heat equation on
`ℛ_{(s₀, 0)}`.

*Why true.* The regular charts have time-independent transitions (`thm1560_compat`), so chart
lines are worldlines of `∂_𝔱` and `Λ_c` is intrinsic. On `ℛ`,
`□ D = (2τ S) · ∇²u - ∇F · ∇u` with `S = Ric + ∇²f - g/(2τ) = 0` ((15.69), `Thm1569SolitonEq`) and
`F = □(τ f) + n/2 + W = 0` ((15.70), `Thm1569ScalarEq`); `τ(s₀) ∂_h u''^∞_h` is a heat flow
(`d/dh P_{h,t} φ = -P_{h,t} Δ φ`). *Model check:* Gaussian soliton: `D ≡ 0`. Est. 150. -/
def Thm1569LimitDefectHeatEqStatement : Prop :=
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
          ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
            (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
          (∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times), s₀ < (p.2 : ℝ) →
              (p.2 : ℝ) < x₀.time →
              thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀)
                  v Wt (c.toSpaceTime p) =
                thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c c₀ p.2 s₀ p.2.2
                  (interior_subset h₀) v Wt p.1) ∧
          (thm1560Spacetime R.flow hI hIn hcompat).SolvesHeatEquationOn (Ioo s₀ x₀.time)
            (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow (Module.finrank ℝ E)
              x₀ c₀ s₀ (interior_subset h₀) v Wt z)

variable (E) in
/-- **Child (L-init): `D^∞(·, s₀) = 0`** (TeX l.5620 at `t = h`). Setting of
`Thm1569LimitDefectMassZeroStatement` (no CSR): at every point `z ∈ ℛ_{s₀}`, `D(w) → 0` as
`w → z` through `ℛ_{(s₀, ·)}`.

*Why true.* `D` is smooth on `ℛ_{[s₀, s₁]}` up to `t = s₀`: `τ₀ ∂_h u''_h` is the heat flow of
`τ₀ (∂_h W - ΔW)(·, s₀)` and `U` of `v`, both from smooth compactly supported data on `ℛ_{s₀}`.
At `t = s₀`, `D = τ₀ (∂_h W - ΔW + ΔW - ∇f · ∇W) = 0` since `∂_h W = ∇f · ∇W`
(`Thm1569IsTransport`). *Model check:* Gaussian soliton: `D ≡ 0`. Est. 100. -/
def Thm1569LimitDefectInitStatement : Prop :=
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
          ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) = s₀ →
            Tendsto (fun w : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt w)
              (𝓝[{w : R.flow.regularPart | s₀ < ((w : R.flow.SpaceTime).time : ℝ)}] z) (𝓝 0)

variable (E) in
/-- **Child (L-bd): the sharpened bounds** (correction (C1) of the note; TeX l.5612 (15.72),
Lemma 15.26(g), l.4741). Setting of `Thm1569LimitDefectMassZeroStatement` with
`CSR(finrank E, 4)`: there is a Lemma 15.27 cutoff `(C₀, r̃, η)` at `Δ = 4`
(`Thm1560IsLimitCutoff`) and `Cb ≥ 0` with `Thm1569LimitDefectBounds` on `ℛ_{(s₀, s₁]}`.

*Why true.* `r̃` is the radius of Lemma 15.16 (`P(x; r̃) ⊂ ℛ`, `|Rm| ≤ r̃⁻²` there), and the
cutoff is Lemma 15.27 at `Δ = 4` from `CSR(finrank E, 4)`. `|τ₀ ∂_h u''_h| ≤ C` (heat flow of
bounded data), `|u| ≤ sup |v|`, `|∇u| ≤ G` (Bochner on the rows, passed to the limit),
`|∇²u| ≤ C G (1 + r̃⁻¹)` (local estimate at scale `r̃`), `τ (|∇f|² + R) = f - W` (trace of
(15.69) in (15.70)) with `|R| ≤ C r̃⁻²` and `τ ∈ [-s₁, -s₀]`; so `|D| ≤ C (1 + √f + r̃⁻¹)`,
and local estimates for `□ D = 0` (boundary version near `s₀`, where `D = 0`) give `|∇D|`.
*Model check:* Gaussian soliton, `r̃ = ∞`, `η ≡ 1`, `D ≡ 0`, `|∇f| = √f / √τ`. Static flat cone
`ℝ⁴/Γ`: `r̃ ~ dist` to the vertex line, `|∇f|` bounded on compact sets. Est. 250. -/
def Thm1569LimitDefectBoundsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 4 →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ →
          s₁ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
            (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
          ∃ (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
            Thm1560IsLimitCutoff R hI hIn hcompat 4 C₀ Rad η ∧ ∃ Cb : ℝ, 0 ≤ Cb ∧
            Thm1569LimitDefectBounds R hI hIn hcompat (thm1569Potential R.flow
                (Module.finrank ℝ E) x₀)
              (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt z) Rad s₀ s₁ Cb

variable (E) in
/-- **Child (L-kato): the Kato/cutoff inequality** (TeX l.5135–5160 and l.5168–5200, with
correction (C2) of the note). Setting of `Thm1569LimitDefectMassZeroStatement` (no CSR): for every
Lemma 15.27 cutoff `(C₀, Rad, η)` at `Δ = 4` and `Cb ≥ 0`, if `D` reads the chart defect and solves
`□ D = 0` ((L-eq)), vanishes at `s₀` ((L-init)) and satisfies the bounds ((L-bd)), then the cut-off
masses on the slice `c₁(·, s₁)` satisfy `Thm1569LimitDefectKatoBound`.

*Why true.* `□ √(D² + δ²) ≤ 0`; with `ψ = φ_L η_r` (`φ_L = η ∘ w_L` the far cutoff of 15.28(d):
`|∇w_L| ≤ 10/L`, `∫∫ |∇²w_L|² dν ≤ 100 L⁻²`, `supp φ_L ⊂ P*(x₀; A(L))`) integrate along
worldlines (Lemma 15.27(b6), `D(·, s₀) = 0`), move only the `Δη_r` from `□η_r` onto `|D| φ_L v` by
parts, let `δ → 0`. The `η_r`-terms live on `{r ≤ r̃ ≤ 2r}` (b1, b2) and are pointwise
`≤ C (1 + √f)² e^{-f} r⁻³ ≤ C(L) r⁻³` by (L-bd) and (b3); the `φ_L`-terms are
`≤ ‖D‖_{L²(ν dt)} (C/L + C ‖∇f‖_{L²(ν dt)}/L)`, finite by Bochner on the rows, (15.72), Fatou.
The chart slice is part of `ℛ_{s₁}`, and `Λ = D` there by (L-eq).
*Model check:* Gaussian soliton: `D ≡ 0`, all masses `0`; take `φ_L ≡ 1`. Est. 200. -/
def Thm1569LimitDefectKatoStatement : Prop :=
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
          Thm1569LimitDefectKatoBound R hI hIn hcompat x₀ Rad η
            (thm1569LimitDefectCutoffMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
              (interior_subset h₁) (interior_subset h₀) v Wt)

variable (E) in
/-- **Child (L-tube): the tube terms vanish** (Lemma 15.27(a) at `Δ = 4`, TeX l.4952; correction
(C1) of the note). Setting of `Thm1569LimitDefectMassZeroStatement` (no CSR): for a Lemma 15.27
cutoff at `Δ = 4`, the Kato bound gives zero chart mass.

*Why true (measure theory only).* (a) with `ε = 1/2` and `2r ≤ r̄`: the tube volume is
`≤ Cv (2r)^{7/2}`, so `C(L) r⁻³ · Cv (2r)^{7/2} → 0` and `limsup_{r → 0} m(φ_L η_r) ≤ Cf / L`.
On the slice, `Rad > 0` (first clause) and `η_r = 1` once `2r ≤ Rad` (b2), so `η_r → 1`
pointwise; Fatou gives `m(φ_L) ≤ Cf / L`, then `φ_L → 1` and Fatou give chart mass `0`.
*Model check:* flat cone `ℝ⁴/Γ`: tube `~ r⁴`, `r⁻³ r⁴ → 0`; the crude `r⁻⁴` would not. Est. 150. -/
def Thm1569LimitDefectTubeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time →
          ∀ (v : c₀.Carrier → ℝ) (Wt : ℝ → c₀.Carrier → ℝ)
            (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
            (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
            (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
          Thm1560IsLimitCutoff R hI hIn hcompat 4 C₀ Rad η →
          Thm1569LimitDefectKatoBound R hI hIn hcompat x₀ Rad η
            (thm1569LimitDefectCutoffMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
              (interior_subset h₁) (interior_subset h₀) v Wt) →
          thm1569LimitDefectChartMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
            (interior_subset h₁) (interior_subset h₀) v Wt = 0

/-! ## The glue -/

/-- **(L-mass) over its children** (J753): (L-str), (L-eq), (L-init), (L-bd), (L-kato), (L-tube),
with the proved `thm1560_compat`. One cutoff `(C₀, r̃, η)` is obtained once, from (L-bd), and
passed to (L-kato) and (L-tube). -/
theorem thm1569LimitDefectMassZero_of_children
    (hstr : Thm1569LimitTimesIntervalStatement.{u} E)
    (heq : Thm1569LimitDefectHeatEqStatement.{u} E)
    (hinit : Thm1569LimitDefectInitStatement.{u} E)
    (hbd : Thm1569LimitDefectBoundsStatement.{u} E)
    (hkato : Thm1569LimitDefectKatoStatement.{u} E)
    (htube : Thm1569LimitDefectTubeStatement.{u} E) :
    Thm1569LimitDefectMassZeroStatement.{u} E := by
  intro _ hcsr Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v hv hvc
    a M ha hlt hS hI' hIn' hcompat' Dg Wt hWt
  obtain ⟨hI, hIn⟩ := hstr Y Z hlim φ R C hZ hWS
  have hcompat := thm1560_compat hZ
  obtain ⟨C₀, Rad, η, hcut, Cb, hCb, hB⟩ :=
    hbd hcsr Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₁ s₀ h₀ h01 h1x v hv hvc Wt hWt
      hI hIn hcompat
  have hE := heq Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ (h01.trans h1x) v hv hvc
    Wt hWt hI hIn hcompat
  have hIz := hinit Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ (h01.trans h1x) v hv
    hvc Wt hWt
  exact htube Y Z hlim φ R C hZ hWS x₀ hx₀ c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v Wt hI hIn hcompat C₀ Rad
    η hcut (hkato Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v hv hvc
      Wt hWt hI hIn hcompat C₀ Rad η Cb hcut hCb hE hIz hB)

/-- **(L-mass) over its five open children** (J753): (L-eq), (L-init), (L-bd), (L-kato),
(L-tube), with (L-str) proved (`thm1569LimitTimesInterval`). -/
theorem thm1569LimitDefectMassZero_of_children'
    (heq : Thm1569LimitDefectHeatEqStatement.{u} E)
    (hinit : Thm1569LimitDefectInitStatement.{u} E)
    (hbd : Thm1569LimitDefectBoundsStatement.{u} E)
    (hkato : Thm1569LimitDefectKatoStatement.{u} E)
    (htube : Thm1569LimitDefectTubeStatement.{u} E) :
    Thm1569LimitDefectMassZeroStatement.{u} E :=
  thm1569LimitDefectMassZero_of_children thm1569LimitTimesInterval heq hinit hbd hkato htube

end RicciFlow.Bamler.Structure
