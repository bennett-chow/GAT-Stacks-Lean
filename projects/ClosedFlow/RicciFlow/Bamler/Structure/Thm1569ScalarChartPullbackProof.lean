/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ScalarLimitPassageProof
import RicciFlow.Bamler.Structure.Box218ChartRowPullbackSplit

/-! # Theorem 15.69, (Sc-2a1): the pull-back comparison family for the scalar defect, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), (`eq_soliton_eq_limit_2`, l.5586), proof second
paragraph (l.5612–5613); Bamler II (arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31
(`Thm_smooth_convergence`, l.5430–5445, (a)).

`Thm1569ScalarChartPullbackStatement` (`Thm1569ScalarLimitPassageProof.lean:177`, frozen) is
closed here (`thm1569ScalarChartPullback_of_children`) over two named children, in the shape of
J529's `box218ChartRowPullback_of_thm931`:

* (Sc-2a1-i) `Thm1569ScalarChartThm931Statement`: Theorem 9.31 read on a chart slice `c(·, s)`:
  maps `ψₖ` into the rows and weights `wₖ` with measurability, `wₖ → K(x₀; c(·, s))`,
  convergence of the row bracket defect along `ψₖ` to the chart defect (the bracket part (a2)),
  and eventually `ψₖ_*(wₖ dg_s) ≤ ν^k_{T_k + s}`;
* (Sc-2a1-ii) `Thm1569RowBracketIntegrableStatement` (a3): eventually the row bracket defect at
  a fixed scale is measurable and `ν^k`-integrable.

Then `Hₖ = (row defect ∘ ψₖ) · wₖ` (`0` for the finitely many bad `k`), the `liminf` of a
product (`ENNReal.mul_le_liminf_mul_of_tendsto`) and change of variables
(`lintegral_comp_mul_le_of_map_withDensity_le`), both from J529, give the three clauses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **The row bracket defect** `|τ₀(2Δf - |∇f|² + R) + f - n - W|` of a limit row at scale
`τ₀`, at time `T - τ₀`, `f = kernelPotential`; `thm1569RowScalarDefectL1` is its
`ν_{p,T; T - τ₀}`-integral. -/
def thm1569RowBracketDefect {Y : ℝ} (X : LimitRow.{u} E Y) (W τ₀ : ℝ) (x : X.M) : ℝ :=
  |perelmanDifferentialBracket (X.S.base.metric (X.T - τ₀)) τ₀
      (kernelPotential X.S.base.metric X.K (X.T - τ₀) X.T X.p) x - W|

theorem thm1569RowScalarDefectL1_eq_integral {Y : ℝ} (X : LimitRow.{u} E Y) (W τ₀ : ℝ) :
    thm1569RowScalarDefectL1 X W τ₀ = ∫ x, thm1569RowBracketDefect X W τ₀ x
      ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T - τ₀) := rfl

/-! ## Children -/

variable (E) in
/-- **(Sc-2a1-i) Theorem 9.31 read on a chart slice, scalar bracket.** For a regular chart `c`
of the limit and a relatively open chart time `s < 0` there are maps
`ψₖ : c.Carrier → M_{φ k}` and weights `wₖ ≥ 0` on the chart manifold with
(a) `wₖ`, `ψₖ` measurable; (b) `wₖ(p) → K(x₀; c(p, s))` for every `p`;
(c) `|τ₀(2Δfₖ - |∇fₖ|² + R) + fₖ - n - W|(ψₖ p) → |τ₀(2Δf - |∇f|² + R) + f - n - W|(p)`,
`τ₀ = -s`, for every `p`; (d) eventually `ψₖ_*(wₖ dg_s) ≤ ν^k_{T_k + s}`.

*Source:* Bamler II Theorem 9.31 (`Thm_smooth_convergence`, l.5430–5445, (a)) through the proved
`limitRowSmoothConvergenceAlong'` along `φ` (window `(a, 0) ∋ s` from `Thm1569WindowSetting`),
`ℛ ⊆ ℛ*` (`Cor_RRstar_RR`, l.5264; proved `limitRowRegularStar`), Theorem 9.12(f)
(`ν_{x₀;s} = K(x₀; ·) dg_s` on `ℛ_s`).

*Why true.* Take `ψₖ = ψ k ∘ c(·, s)` on the exhaustion `Uₖ` of the `SliceConvergence` of
clause (A) (extended by a constant off the open `Uₖ`, so measurable) and
`wₖ = 1_{Uₖ} · (vₖ ∘ ψₖ) · Jₖ`, `Jₖ = dvol(ψₖ^* gₖ)/dvol(g_s)`. (b): every `p` lies in `Uₖ`
eventually, `vₖ ∘ ψₖ → v^∞ = K(x₀; ·)` (`R.conjugate` is based at the singleton slice `{x₀}`)
and `Jₖ → 1` (`C⁰` convergence of the metrics). (c) = (a2): `v^∞ > 0` on `ℛ`, so
`fₖ ∘ ψₖ → f(·, s)` in `C²` near `p`, `ψₖ^* gₖ → g_s` in `C²`, and the bracket is a continuous
function of the `2`-jet of `(g, f)` (Laplacian, gradient and scalar curvature in coordinates),
invariant under the isometry `ψₖ : (Uₖ, ψₖ^* gₖ) → (M_k, g_k)`; a nonempty chart has
`c.dim = dim E`, so both `n` agree (an empty chart is vacuous). (d): `ψₖ` is injective on `Uₖ`
with Jacobian `Jₖ`, so `ψₖ_*(1_{Uₖ} Jₖ dg_s) = dg_{k}|_{ψₖ(Uₖ)}` and `ν^k = vₖ dg_k` once
`T_k + s` is a row time below `T_k` (eventually, tolerances `→ 0`).
*Model:* Gaussian limit: Euclidean charts, both defects `0`.
*Size:* 250–350 lines; next split: (b)+(d) from clause (A) of `limitRowSmoothConvergenceAlong'`
and the kernel clause of `limitRowSpacetimeAlong'`, (c) as a `C²`-jet continuity lemma. -/
def Thm1569ScalarChartThm931Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ,
        ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s < 0 →
          ∃ (ψ : ∀ k, c.Carrier → (Z (φ k)).M) (w : ℕ → c.Carrier → ℝ≥0∞),
            (∀ k, Measurable (w k)) ∧ (∀ k, Measurable (ψ k)) ∧
            (∀ p, Tendsto (fun k => w k p) atTop
              (𝓝 (ENNReal.ofReal (thm1569ChartKernel R.flow x₀ c hs.1 p)))) ∧
            (∀ p, Tendsto (fun k => thm1569RowBracketDefect (Z (φ k)) W (-s) (ψ k p)) atTop
              (𝓝 (thm1569ChartScalarDefect R.flow (Module.finrank ℝ E) x₀ W c hs.1 p))) ∧
            ∀ᶠ k in atTop,
              Measure.map (ψ k)
                  ((riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
                    (w k)) ≤
                conjugateKernelMeasure (Z (φ k)).S.base.metric (Z (φ k)).K (Z (φ k)).T
                  (Z (φ k)).p ((Z (φ k)).T - -s)

variable (E) in
/-- **(Sc-2a1-ii) The row bracket defect is eventually measurable and integrable** (a3).
For limit rows with tolerances `→ 0` and a scale `τ₀ > 0`, eventually
`x ↦ |τ₀(2Δf - |∇f|² + R) + f - n - W|(x)` at time `T - τ₀` is measurable and
`ν_{p,T; T - τ₀}`-integrable.
*Why true:* eventually `[T - τ₀, T]` lies in the row time interval
(`thm1569_eventually_slab`); there the conjugate kernel `K(p, T; ·, T - τ₀)` is smooth and
positive on the closed manifold `M`, so `f` and the bracket are smooth
(`perelmanDifferentialBracket_contMDiff`), hence continuous, Borel measurable and bounded on the
compact `M`; `ν_{p,T; T - τ₀}` is a probability measure. *Size:* 60–120 lines. -/
def Thm1569RowBracketIntegrableStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (W τ₀ : ℝ), 0 < τ₀ → ∀ᶠ k in atTop,
      Measurable (thm1569RowBracketDefect (X k) W τ₀) ∧
      Integrable (thm1569RowBracketDefect (X k) W τ₀)
        (conjugateKernelMeasure (X k).S.base.metric (X k).K (X k).T (X k).p ((X k).T - τ₀))

/-! ## The glue -/

open scoped Classical in
/-- **(Sc-2a1) `Thm1569ScalarChartPullbackStatement`** over (Sc-2a1-i) and (Sc-2a1-ii):
`Hₖ = (row defect ∘ ψₖ) · wₖ` for the `k` where the row defect is measurable and integrable,
`0` otherwise. -/
theorem thm1569ScalarChartPullback_of_children
    (h931 : Thm1569ScalarChartThm931Statement.{u} E)
    (hrow : Thm1569RowBracketIntegrableStatement.{u} E) :
    Thm1569ScalarChartPullbackStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W c s hs hs0
  obtain ⟨ψ, w, hw, hψ, hwlim, hdef, hmap⟩ := h931 Y Z hlim φ R C hZ hW x₀ hx₀ W c s hs hs0
  set D : ∀ k, (Z (φ k)).M → ℝ := fun k => thm1569RowBracketDefect (Z (φ k)) W (-s) with hD
  set ν : ∀ k, Measure (Z (φ k)).M := fun k => conjugateKernelMeasure (Z (φ k)).S.base.metric
    (Z (φ k)).K (Z (φ k)).T (Z (φ k)).p ((Z (φ k)).T - -s) with hν
  have hgood : ∀ᶠ k in atTop, Measurable (D k) ∧ Integrable (D k) (ν k) :=
    hrow Y (fun k => Z (φ k)) (hlim.comp hZ.1.tendsto_atTop) W (-s) (neg_pos.2 hs0)
  refine ⟨fun k p => if Measurable (D k) ∧ Integrable (D k) (ν k) then
      ENNReal.ofReal (D k (ψ k p)) * w k p else 0, fun k => ?_,
    Eventually.of_forall fun p => ?_, ?_⟩
  · by_cases hk : Measurable (D k) ∧ Integrable (D k) (ν k)
    · simp only [ite_eq_left hk]
      exact ((ENNReal.measurable_ofReal.comp (hk.1.comp (hψ k))).mul (hw k)).aemeasurable
    · simp only [ite_eq_right hk]
      exact aemeasurable_const
  · have hcongr : (fun k => if Measurable (D k) ∧ Integrable (D k) (ν k) then
        ENNReal.ofReal (D k (ψ k p)) * w k p else 0) =ᶠ[atTop]
          fun k => ENNReal.ofReal (D k (ψ k p)) * w k p :=
      hgood.mono fun k hk => ite_eq_left hk
    have h0 : 0 ≤ thm1569ChartScalarDefect R.flow (Module.finrank ℝ E) x₀ W c hs.1 p :=
      abs_nonneg _
    rw [liminf_congr hcongr, ENNReal.ofReal_mul h0]
    exact ENNReal.mul_le_liminf_mul_of_tendsto (ENNReal.tendsto_ofReal (hdef p)) (hwlim p)
      ENNReal.ofReal_ne_top
  · filter_upwards [hgood, hmap] with k hk hmk
    simp only [ite_eq_left hk]
    rw [thm1569RowScalarDefectL1_eq_integral,
      ofReal_integral_eq_lintegral_ofReal hk.2 (Eventually.of_forall fun x => abs_nonneg _)]
    exact lintegral_comp_mul_le_of_map_withDensity_le (hψ k) (hw k)
      (ENNReal.measurable_ofReal.comp hk.1) hmk

end RicciFlow.Bamler.Structure
