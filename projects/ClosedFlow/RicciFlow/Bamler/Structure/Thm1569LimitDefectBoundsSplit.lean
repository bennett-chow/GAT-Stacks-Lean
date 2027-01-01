/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LimitDefectMassSplit
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffProof

/-! # Theorem 15.69, (15.71), limit route: the split of (L-bd) (J772)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm`, l.4741),
Lemma 15.27 (`Lem_eta_r_on_RR`, l.4952–4985), Theorem 15.69, (15.70) (l.5585–5586), (15.72)
(l.5612). Research note
the project notes, §2 (L-bd) with
correction (C1).

The node `Thm1569LimitDefectBoundsStatement` (J753, `Thm1569LimitDefectMassSplit.lean`) is closed
here over four named children and the two siblings (L-eq), (L-init) of the same split:

* (bd-cut) `Thm1569LimitCurvatureCutoffStatement`: under `CSR(finrank E, 4)` a Lemma 15.27
  cutoff `(C₀, r̃, η)` at `Δ = 4` whose radius is a Lemma 15.16 radius
  (`Thm1560IsLimitRadius`) and bounds the curvature, `|Rm| ≤ r̃⁻²`
  (`Thm1569RadiusCurvatureBound`);
* (bd-f) `Thm1569PotentialGradientBoundStatement`: for such a radius,
  `|∇f| ≤ Cf (1 + √f + r̃⁻¹)` at times `≤ s₁ < 0`, from `τ (|∇f|² + R) = f - W` (trace of the
  first line of (15.70) in the second) and `|R| ≤ C(n) |Rm|`;
* (bd-D) `Thm1569LimitDefectSupBoundStatement`: given the `|∇f|` bound,
  `|D| ≤ C₁ (1 + √f + r̃⁻¹)` on `ℛ_{(s₀, s₁]}`;
* (bd-∇D) `Thm1569LimitDefectGradBoundStatement`: given `□ D = 0` (L-eq), `D → 0` at `s₀`
  (L-init) and the two bounds above, `|∇D| ≤ C₂ (1 + √f)(1 + r̃⁻²)` on `ℛ_{(s₀, s₁]}`.

## Result

`thm1569LimitDefectBounds_of_children`: (L-bd) over (bd-cut), (bd-f), (bd-D), (bd-∇D), (L-eq),
(L-init). The cutoff is obtained once, from (bd-cut), and its radius is passed to the other three
children; the constant is `Cb = Cf + C₁ + C₂`.

## Conventions

`r̃⁻¹` is `(Rad z).toReal⁻¹`, so it is `0` where `Rad = ∞` (flat points: `r_Rm = ∞` forces
`Rm = 0` there, which is what `Thm1569RadiusCurvatureBound` says at such points).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The curvature bound of the radius -/

/-- **`|Rm| ≤ r̃⁻²` on `ℛ_{<0}`** (Lemma 15.16(a), l.4741: `r̃` is the limit of the curvature
scales `r_Rm` of the rows and `|Rm| ≤ r_Rm⁻²` at the base point of `P(x; r_Rm)`), read in the
charts of the regular-part spacetime. At points with `Rad = ∞` it says `Rm = 0`. -/
def Thm1569RadiusCurvatureBound (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (Rad : R.flow.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ ψ ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas, ∀ (y : ψ.Carrier) (s : ψ.times),
    (s : ℝ) < 0 →
    Real.sqrt (normSq0S (ψ.metric s) y 4 (metricRm04At (ψ.metric s) y)) ≤
      (Rad (ψ (y, s)).val).toReal⁻¹ ^ 2

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (bd-cut): a curvature-scale cutoff** (Lemma 15.16 and Lemma 15.27 at `Δ = 4`).
Under `CSR(finrank E, 4)`, for the `𝔽`-limit `R` of Theorem 15.69 there are `C₀`, a radius `Rad`
and cutoffs `η` with `Thm1560IsLimitCutoff … 4`, `Thm1560IsLimitRadius … 4` and
`Thm1569RadiusCurvatureBound`.

*Why true.* `Rad = r̃` of Lemma 15.16 (the limit of the row curvature scales along a further
subsequence, transported to `R`; `Thm1560LimitRadiusStatement'` gives `Thm1560IsLimitRadius`)
and `η_r` its smoothed cutoffs (`thm1569_exists_isLimitCutoff_of_isLimitRadius` pattern, same
radius). The curvature bound: `|Rm|(xᵢ) ≤ r_Rm(xᵢ)⁻²` on the rows and smooth convergence on `ℛ`
pass `|Rm| ≤ r̃⁻²` to the limit (`r̃ = ∞` forces `Rm = 0`). *Model check:* Gaussian soliton,
`r̃ = ∞`, `Rm = 0`, `η ≡ 1`. Est. 150–250 (mostly the curvature passage; the rest is the
existing radius/cutoff route at `Δ = 4`). -/
def Thm1569LimitCurvatureCutoffStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 4 →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
        ∃ (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
          Thm1560IsLimitCutoff R hI hIn hcompat 4 C₀ Rad η ∧
          Thm1560IsLimitRadius Z φ R C hI hIn hcompat 4 Rad ∧
          Thm1569RadiusCurvatureBound R hI hIn hcompat Rad

variable (E) in
/-- **Child (bd-f): `|∇f| ≤ Cf (1 + √f + r̃⁻¹)` at times `≤ s₁ < 0`** (trace of (15.70)).

*Why true.* Tracing the first line of (15.70) (`Thm1569SolitonEq`) gives
`R + Δf = n / (2τ)`; inserting `τ Δf = n/2 - τ R` in the second line (`Thm1569ScalarEq`) gives
`τ (|∇f|² + R) = f - W`. So `|∇f|² ≤ max(f, 0)/τ + |W|/τ + |R|`, with `τ = 𝔱(x₀) - s ≥ -s₁ > 0`
and `|R| ≤ C(n) |Rm| ≤ C(n) r̃⁻²` (`Thm1569RadiusCurvatureBound`). Hence the bound with
`Cf = (-s₁)^{-1/2} + (|W| / (-s₁))^{1/2} + C(n)^{1/2}`; `√f = 0` where `f < 0`. Atlas charts of
`thm1560Spacetime` are regular charts, where (15.70) is stated. *Model check:* Gaussian soliton:
`|∇f| = √f / √τ`, `R = 0`. Est. 80–150. -/
def Thm1569PotentialGradientBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ s₁ : ℝ, s₁ < x₀.time →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (Rad : R.flow.SpaceTime → ℝ≥0∞),
          Thm1569RadiusCurvatureBound R hI hIn hcompat Rad →
          ∃ Cf : ℝ, 0 ≤ Cf ∧
            ∀ ψ ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas, ∀ (y : ψ.Carrier)
              (s : ψ.times), (s : ℝ) ≤ s₁ →
              _root_.Bamler.StdParabolic.funDerivNorm (ψ.metric s) 1
                  (ψ.pullback (fun z : R.flow.regularPart =>
                    thm1569Potential R.flow (Module.finrank ℝ E) x₀ z) s) y ≤
                Cf * (1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀
                    (ψ (y, s)).val) + (Rad (ψ (y, s)).val).toReal⁻¹)

variable (E) in
/-- **Child (bd-D): `|D^∞| ≤ C₁ (1 + √f + r̃⁻¹)` on `ℛ_{(s₀, s₁]}`** (note §2 (L-bd), first four
items, correction (C1)). Setting of (L-bd), with a Lemma 15.16 radius bounding the curvature and
the `|∇f|` bound of (bd-f) as hypotheses.

*Why true.* At `z = c(q, t)`, `D = τ (∂_t U - ∇f · ∇U) + τ₀ ∂_h u''_h(z)|_{h = s₀}`
(`thm1569LimitTranslationDefect` in the chart chosen by `thm1569LimitDefectField`), `τ ≤ τ₀ = -s₀`.
(i) `τ₀ |∂_h u''_h| ≤ C`: `∂_h ∫ W K dg_h = ∫ (∂_h W - ΔW) K dg_h` (`□* K = 0`, `∂_h dg = -R dg`,
`supp W(·, h)` in one compact), and `∫ K dg ≤ 1`. (ii) `|∇U| ≤ G := sup |∇v|` (Bochner,
`|∇uᵢ|²` a subsolution on the rows, passed to the limit). (iii) `|∂_t U| = |ΔU| ≤ C G (1 + r̃⁻¹)`
(local estimate on `P(z; min(r̃, 1))`, unscathed in `ℛ` by `Thm1560IsLimitRadius` (v), with
`|Rm| ≤ C r̃⁻²` there; boundary version near `s₀` with the smooth compactly supported data `v`).
(iv) `|∇f| ≤ Cf (1 + √f + r̃⁻¹)` (hypothesis). *Model check:* Gaussian soliton: `D ≡ 0`. Est.
200–300; split first into (i), (ii), (iii). -/
def Thm1569LimitDefectSupBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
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
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
            (Rad : R.flow.SpaceTime → ℝ≥0∞) (Cf : ℝ),
          Thm1560IsLimitRadius Z φ R C hI hIn hcompat 4 Rad →
          Thm1569RadiusCurvatureBound R hI hIn hcompat Rad → 0 ≤ Cf →
          (∀ ψ ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas, ∀ (y : ψ.Carrier)
              (s : ψ.times), (s : ℝ) ≤ s₁ →
              _root_.Bamler.StdParabolic.funDerivNorm (ψ.metric s) 1
                  (ψ.pullback (fun z : R.flow.regularPart =>
                    thm1569Potential R.flow (Module.finrank ℝ E) x₀ z) s) y ≤
                Cf * (1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀
                    (ψ (y, s)).val) + (Rad (ψ (y, s)).val).toReal⁻¹)) →
          ∃ C₁ : ℝ, 0 ≤ C₁ ∧
            ∀ z : R.flow.regularPart, s₀ < ((z : R.flow.SpaceTime).time : ℝ) →
              ((z : R.flow.SpaceTime).time : ℝ) ≤ s₁ →
              |thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀)
                  v Wt z| ≤
                C₁ * (1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀ z) +
                  (Rad z).toReal⁻¹)

variable (E) in
/-- **Child (bd-∇D): `|∇D^∞| ≤ C₂ (1 + √f)(1 + r̃⁻²)` on `ℛ_{(s₀, s₁]}`** (note §2 (L-bd), fifth
item). Setting of (L-bd), with the conclusions of (L-eq), (L-init), (bd-f), (bd-D) for the same
data as hypotheses.

*Why true.* Put `ρ = min(r̃(z), 1)`. Extend `D` by `0` below `s₀`; by (L-init) the extension is
continuous and solves `□ D = 0` weakly across `s₀`. The parabolic neighbourhood `P(z; ρ/C)` is
unscathed in `ℛ` (`Thm1560IsLimitRadius` (v), slice `1`-Lipschitz and `|∂_𝔱 r̃²| ≤ Cn`) with
`|Rm| ≤ C ρ⁻²` there, and lies at times `≤ s₁`. The local gradient estimate gives
`|∇D|(z) ≤ C ρ⁻¹ sup_{P(z; ρ/C)} |D|`. On `P(z; ρ/C)`, `√(1 + f)` and `r̃⁻¹` change by bounded
factors (`|∇f|`, `|∂_t f| ≲ (1 + √f + r̃⁻¹)²` and `ρ ≤ min(r̃, 1)`), so
`sup |D| ≤ C (1 + √f(z) + r̃⁻¹(z))` by (bd-D), and
`(1 + r̃⁻¹)(1 + √f + r̃⁻¹) ≤ 3 (1 + √f)(1 + r̃⁻²)`. *Model check:* Gaussian soliton: `D ≡ 0`.
Est. 200–300; split first (zero extension; local gradient estimate at scale `ρ`; the
comparison of `f`, `r̃` on `P(z; ρ/C)`). -/
def Thm1569LimitDefectGradBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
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
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
            (Rad : R.flow.SpaceTime → ℝ≥0∞) (Cf C₁ : ℝ),
          Thm1560IsLimitRadius Z φ R C hI hIn hcompat 4 Rad →
          Thm1569RadiusCurvatureBound R hI hIn hcompat Rad → 0 ≤ Cf → 0 ≤ C₁ →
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
          (∀ ψ ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas, ∀ (y : ψ.Carrier)
              (s : ψ.times), (s : ℝ) ≤ s₁ →
              _root_.Bamler.StdParabolic.funDerivNorm (ψ.metric s) 1
                  (ψ.pullback (fun z : R.flow.regularPart =>
                    thm1569Potential R.flow (Module.finrank ℝ E) x₀ z) s) y ≤
                Cf * (1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀
                    (ψ (y, s)).val) + (Rad (ψ (y, s)).val).toReal⁻¹)) →
          (∀ z : R.flow.regularPart, s₀ < ((z : R.flow.SpaceTime).time : ℝ) →
              ((z : R.flow.SpaceTime).time : ℝ) ≤ s₁ →
              |thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀)
                  v Wt z| ≤
                C₁ * (1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀ z) +
                  (Rad z).toReal⁻¹)) →
          ∃ C₂ : ℝ, 0 ≤ C₂ ∧
            ∀ ψ ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas, ∀ (y : ψ.Carrier)
              (s : ψ.times), s₀ < (s : ℝ) → (s : ℝ) ≤ s₁ →
              _root_.Bamler.StdParabolic.funDerivNorm (ψ.metric s) 1
                  (ψ.pullback (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow
                    (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt z) s) y ≤
                C₂ * (1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀
                    (ψ (y, s)).val)) * (1 + (Rad (ψ (y, s)).val).toReal⁻¹ ^ 2)

/-! ## The glue -/

/-- **(L-bd) over its children** (J772): (bd-cut), (bd-f), (bd-D), (bd-∇D), with the siblings
(L-eq) and (L-init) of the (L-mass) split. The cutoff is obtained once, from (bd-cut); the
constant is `Cb = Cf + C₁ + C₂`. -/
theorem thm1569LimitDefectBounds_of_children
    (hcut : Thm1569LimitCurvatureCutoffStatement.{u} E)
    (hf : Thm1569PotentialGradientBoundStatement.{u} E)
    (hD : Thm1569LimitDefectSupBoundStatement.{u} E)
    (hgD : Thm1569LimitDefectGradBoundStatement.{u} E)
    (heq : Thm1569LimitDefectHeatEqStatement.{u} E)
    (hinit : Thm1569LimitDefectInitStatement.{u} E) :
    Thm1569LimitDefectBoundsStatement.{u} E := by
  intro _ hcsr Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₁ s₀ h₀ h01 h1x v hv hvc Wt hWt
    hI hIn hcompat
  obtain ⟨C₀, Rad, η, hcutR, hrad, hcurv⟩ := hcut hcsr Y Z hlim φ R C hZ hWS hI hIn hcompat
  obtain ⟨Cf, hCf, hfb⟩ := hf Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc s₁ h1x hI hIn hcompat
    Rad hcurv
  obtain ⟨C₁, hC₁, hDb⟩ := hD Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₁ s₀ h₀ h01 h1x
    v hv hvc Wt hWt hI hIn hcompat Rad Cf hrad hcurv hCf hfb
  have hE := heq Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ (h01.trans h1x) v hv hvc
    Wt hWt hI hIn hcompat
  have hIz := hinit Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ (h01.trans h1x) v hv
    hvc Wt hWt
  obtain ⟨C₂, hC₂, hgDb⟩ := hgD Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₁ s₀ h₀ h01
    h1x v hv hvc Wt hWt hI hIn hcompat Rad Cf C₁ hrad hcurv hCf hC₁ hE hIz hfb hDb
  refine ⟨C₀, Rad, η, hcutR, Cf + C₁ + C₂, by positivity, ?_, ?_, ?_⟩
  · intro z hz₀ hz₁
    have hX : 0 ≤ 1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀ z) +
        (Rad z).toReal⁻¹ := by positivity
    exact (hDb z hz₀ hz₁).trans (mul_le_mul_of_nonneg_right (by linarith) hX)
  · intro ψ hψ y s hs₀ hs₁
    have hX : 0 ≤ (1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀
        (ψ (y, s)).val)) * (1 + (Rad (ψ (y, s)).val).toReal⁻¹ ^ 2) := by positivity
    calc _ ≤ _ := hgDb ψ hψ y s hs₀ hs₁
      _ = C₂ * ((1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀
            (ψ (y, s)).val)) * (1 + (Rad (ψ (y, s)).val).toReal⁻¹ ^ 2)) := by ring
      _ ≤ (Cf + C₁ + C₂) * ((1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀
            (ψ (y, s)).val)) * (1 + (Rad (ψ (y, s)).val).toReal⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
      _ = _ := by ring
  · intro ψ hψ y s _ hs₁
    have hX : 0 ≤ 1 + Real.sqrt (thm1569Potential R.flow (Module.finrank ℝ E) x₀
        (ψ (y, s)).val) + (Rad (ψ (y, s)).val).toReal⁻¹ := by positivity
    exact (hfb ψ hψ y s hs₁).trans (mul_le_mul_of_nonneg_right (by linarith) hX)

end RicciFlow.Bamler.Structure
