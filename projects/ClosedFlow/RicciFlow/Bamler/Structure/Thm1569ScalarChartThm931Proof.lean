/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ScalarChartPullbackProof
import RicciFlow.Bamler.Structure.LimitRowSmoothConvergenceAlongPrime

/-! # Theorem 15.69, (Sc-2a1-i): Theorem 9.31 read on a chart slice, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613); Bamler II
(arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31 (`Thm_smooth_convergence`,
l.5430–5445, (a)); Bamler III `Cor_RRstar_RR` (l.5264, `ℛ ⊆ ℛ*`).

`Thm1569ScalarChartThm931Statement` (`Thm1569ScalarChartPullbackProof.lean:91`, frozen) is closed
here (`thm1569ScalarChartThm931_of_children`) over two named children, both stated for an
**arbitrary** set of glued maps `D : LimitRowSpacetimeMaps` of Theorem 9.31 on a window
`(a, 0) ∋ s`, so that the maps are chosen once:

* (i-w) `Thm1569ChartSliceWeightsStatement`: weights `wₖ` on the chart manifold, measurable,
  `wₖ → K(x₀; c(·, s))`, and eventually `ψₖ_*(wₖ dg_s) ≤ ν^k_{T_k + s}`;
* (i-c) `Thm1569ChartSliceBracketStatement`: the row bracket defect along `ψₖ` converges
  pointwise to the chart bracket defect (`C²`-jet continuity).

Here `ψₖ = thm1569ChartSliceMap D c hs k` is `D.map k ∘ c(·, s)` on the open set
`{p | c(p, s) ∈ U_k}` and the row pole off it; it is measurable
(`measurable_thm1569ChartSliceMap`, proved). The glue picks the window `a = s - 1`, a tail from
`Thm1569WindowSetting`, and `D` from the proved `limitRowSmoothConvergenceAlong'` (clause 2).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## The chart slice maps -/

section Map

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- The chart points `p` with `c(p, s) ∈ U_k`, the domain of the glued map `ψ_k`. -/
def thm1569ChartSliceDomain (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times) (k : ℕ) : Set c.Carrier :=
  {p | c.toSpaceTime (p, ⟨s, hs⟩) ∈ D.domain k}

open scoped Classical in
/-- **The chart slice map** `ψₖ = D.map k ∘ c(·, s)` on `{p | c(p, s) ∈ U_k}`, the row pole off
it. -/
def thm1569ChartSliceMap (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times) (k : ℕ) :
    c.Carrier → (Z (φ k)).M :=
  (thm1569ChartSliceDomain D c hs k).piecewise (fun p => D.map k (c.toSpaceTime (p, ⟨s, hs⟩)))
    fun _ => (show (Z (φ k)).M from (Z (φ k)).p)

/-- The domain of the chart slice map is open. -/
theorem isOpen_thm1569ChartSliceDomain (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times) (k : ℕ) :
    IsOpen (thm1569ChartSliceDomain D c hs k) :=
  (D.domain_open k).preimage (c.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_id.prodMk continuous_const))

open scoped Classical in
/-- The chart slice map is measurable: continuous on its open domain, constant off it. -/
theorem measurable_thm1569ChartSliceMap (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times) (k : ℕ) :
    Measurable (thm1569ChartSliceMap D c hs k) := by
  have := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf c.Carrier
  exact ContinuousOn.measurable_piecewise (D.slice_smooth c k s hs).continuousOn
    continuousOn_const (isOpen_thm1569ChartSliceDomain D c hs k).measurableSet

end Map

/-! ## Children -/

variable (E) in
/-- **(i-w) Weights and the push-forward bound on a chart slice.** For glued maps `D` of
Theorem 9.31 on a window `(a, 0)` and a regular chart `c` with a relatively open chart time
`s ∈ (a, 0)`, there are measurable weights `wₖ ≥ 0` on the chart manifold with
`wₖ(p) → K(x₀; c(p, s))` for every `p` and, eventually,
`ψₖ_*(wₖ dg_s) ≤ ν^k_{T_k + s}`, `ψₖ = thm1569ChartSliceMap D c hs k`.

*Source:* Bamler II Theorem 9.31 (`Thm_smooth_convergence`, l.5430–5445, (a)): `ψₖ` injective
on `U_k ∩ {t = s}`, `ψₖ^* g_k → g` and `v_k ∘ ψₖ → v^∞` in `C^∞_loc(ℛ*)`; Theorem 9.12(f)
(`dν_{x₀;s} = K(x₀; ·) dg_s` on `ℛ_s`).

*Why true.* `wₖ = 1_{Uₖ'} · ofReal(v_k ∘ ψₖ) · Jₖ`, `Uₖ' = thm1569ChartSliceDomain D c hs k`
(open), `v_k = K^k(p_k, T_k; ·, T_k + s)`, `Jₖ = |det dψₖ|` relative to `g_s` and `g_k(T_k + s)`
(in charts `√(det(ψₖ^* g_k)/det g_s)`, continuous on `Uₖ'`, hence measurable). Limit: `c(p, s)`
is regular (`s ∈ c.openTimes`), so in `ℛ*` (proved `limitRowRegularStar`) and in `U_k`
eventually (`D.exhausts`, `K = {c(p, s)}`); `v_k ∘ ψₖ → v^∞` (`D.density_tendsto`), `Jₖ → 1`
(`D.slice_metric`, `C⁰`), and `v^∞ = K(x₀; ·)` on the chart slice: `D.density_eq` and
Theorem 9.12(f) give two densities of `ν^∞_s` w.r.t. `dg_s` (`R.conjugate` is the kernel at the
singleton slice `{x₀}`, `R.HasSingletonSlice 0`), both continuous (`D.density_joint`,
`thm1569ChartKernel_contMDiff`), so equal on the support of `dg_s`. Push-forward: a nonempty
chart meeting `ℛ*` has `c.dim = dim E` (`D.dim_eq`), `ψₖ` is smooth and injective on `Uₖ'`
(`D.slice_smooth`, `D.injOn`), so the change of variables (in charts,
`lintegral_image_eq_lintegral_abs_det_fderiv_mul`) gives `ψₖ_*(1_{Uₖ'} Jₖ dg_s) ≤ dg_k`, and
`ν^k_{T_k + s} = v_k dg_k(T_k + s)` once `T_k + s` is a row time (`k ≥ M`, `shiftStart < a < s`).
*Model:* Gaussian limit, Euclidean charts: `wₖ` the Gaussian density, equality.
*Size:* 200–280 lines; next split: (w1) `v^∞ = K(x₀; ·)` on chart slices (60–100), (w2) the
Jacobian and its convergence (80–120), (w3) the change of variables bound (80–120). -/
def Thm1569ChartSliceWeightsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
        ∃ w : ℕ → c.Carrier → ℝ≥0∞, (∀ k, Measurable (w k)) ∧
          (∀ p, Tendsto (fun k => w k p) atTop
            (𝓝 (ENNReal.ofReal (thm1569ChartKernel R.flow x₀ c hs.1 p)))) ∧
          ∀ᶠ k in atTop,
            Measure.map (thm1569ChartSliceMap D c hs.1 k)
                ((riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
                  (w k)) ≤
              conjugateKernelMeasure (Z (φ k)).S.base.metric (Z (φ k)).K (Z (φ k)).T
                (Z (φ k)).p ((Z (φ k)).T - -s)

variable (E) in
/-- **(i-c) The bracket defect converges along the chart slice maps** (`C²`-jet continuity).
For glued maps `D` of Theorem 9.31 on a window `(a, 0)`, a regular chart `c`, a relatively open
chart time `s ∈ (a, 0)` and every chart point `p`,
`|τ₀(2Δfₖ - |∇fₖ|² + R_k) + fₖ - n - W|(ψₖ p) → |τ(2Δf - |∇f|² + R) + f - n - W|(p)`,
`τ₀ = τ = -s`, `fₖ = kernelPotential` of the row at `T_k + s`, `f = thm1569Potential` at `x₀`,
`ψₖ = thm1569ChartSliceMap D c hs k`.

*Source:* Bamler II Theorem 9.31 (a) (`C^∞_loc` convergence of `ψₖ^* g_k` and `v_k ∘ ψₖ` on
`ℛ*`), Theorem 9.12(f), Bamler III `Cor_RRstar_RR` (l.5264).

*Why true.* `c(p, s) ∈ ℛ ⊆ ℛ*` (proved `limitRowRegularStar`), so a compact chart
neighbourhood `N` of `p` maps into `U_k` eventually (`D.exhausts`), where `ψₖ = D.map k ∘ c(·, s)`.
On `N`: `ψₖ^* g_k(T_k + s) → g_s` in `C²` (`D.slice_metric`, `p = 2`), so `ψₖ` is eventually a
local diffeomorphism near `p` (`c.dim = dim E`, `D.dim_eq`) and an isometry
`(N, ψₖ^* g_k) → (M_k, g_k)`; `v_k ∘ ψₖ → v^∞ = K(x₀; ·) > 0` in `C²` (`D.density_joint` at
time `s`, the identification of (i-w)), so `fₖ ∘ ψₖ = -log(v_k ∘ ψₖ) - (n/2) log(4πτ) → f` in
`C²`. The bracket `τ(2Δf - |∇f|² + R) + f - n` at `p` is a continuous function of the `2`-jets
of `(g, f)` at `p` in coordinates (Laplacian, gradient, scalar curvature), and is invariant under
the local isometry `ψₖ`; `|· - W|` is continuous.
*Model:* Gaussian limit: both defects `0`.
*Size:* 150–250 lines; next split: (c1) isometry invariance of `perelmanDifferentialBracket`
under a local diffeomorphism (60–100), (c2) `C²` convergence of metric and potential coordinates
⇒ convergence of the bracket (generic, 80–120), (c3) `C²` convergence of `fₖ ∘ ψₖ` from
`D.density_joint` (40–60). -/
def Thm1569ChartSliceBracketStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ,
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
        ∀ p : c.Carrier,
          Tendsto (fun k => thm1569RowBracketDefect (Z (φ k)) W (-s)
              (thm1569ChartSliceMap D c hs.1 k p)) atTop
            (𝓝 (thm1569ChartScalarDefect R.flow (Module.finrank ℝ E) x₀ W c hs.1 p))

/-! ## The glue -/

/-- **(Sc-2a1-i) `Thm1569ScalarChartThm931Statement`** over (i-w) and (i-c): the window
`a = s - 1`, a tail `M` from `Thm1569WindowSetting`, the glued maps `D` of the proved
`limitRowSmoothConvergenceAlong'`, and `ψₖ = thm1569ChartSliceMap D c hs k`. -/
theorem thm1569ScalarChartThm931_of_children
    (hw : Thm1569ChartSliceWeightsStatement.{u} E)
    (hb : Thm1569ChartSliceBracketStatement.{u} E) :
    Thm1569ScalarChartThm931Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W c s hs hs0
  obtain ⟨M, hlt, hS⟩ := hW (s - 1) (by linarith)
  have hsw : s ∈ Ioo (s - 1) 0 := ⟨by linarith, hs0⟩
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨D⟩ := (limitRowSmoothConvergenceAlong'.{u} (E := E)).2 Y Z hlim φ R C hZ (s - 1) M
    hlt hS hI hIn hcompat
  obtain ⟨w, hwm, hwlim, hmap⟩ :=
    hw Y Z hlim φ R C hZ (s - 1) M hlt hS hI hIn hcompat D.toMaps x₀ hx₀ c s hs hsw
  exact ⟨thm1569ChartSliceMap D.toMaps c hs.1, w, hwm,
    measurable_thm1569ChartSliceMap D.toMaps c hs.1, hwlim,
    hb Y Z hlim φ R C hZ (s - 1) M hlt hS hI hIn hcompat D.toMaps x₀ hx₀ W c s hs hsw, hmap⟩

end RicciFlow.Bamler.Structure
