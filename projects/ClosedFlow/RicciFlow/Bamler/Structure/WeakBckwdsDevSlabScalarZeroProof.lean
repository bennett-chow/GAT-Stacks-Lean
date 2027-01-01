/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabPotentialSelfSimilarProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFlatLimitChartsProof
import RicciFlow.Bamler.Structure.Thm1560KernelTimeDerivProof

/-! # (Gb-3) the slab limit is scalar flat on `ℛ_{<0}` (J658)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Ric ≡ 0` in `eq_q_infty_idenitities`
(l.5753) of `Thm_limit_from_almost_cone`, in the setting of `Lem_weak_bckwds_pseudo`
(l.7165–7181).

**Where the flatness comes from (non-circular).** It is hypothesis (iii) of
`Lem_weak_bckwds_pseudo` (l.7174, "`(x_i, 0)` is `(ε_i, 1)`-static"), i.e. the field
`WeakBckwdsRowHyps.static` (`IsScaleNormalizedAlmostStatic … (ε i) 1 …`), with `ε i → 0`
(`tolerance_tendsto`). The source passes it to the limit through `Thm_limit_from_static`
(Theorem 15.60) inside `Thm_limit_from_almost_cone`; in Lean this is the proved
`weakBckwdsDevLimitRicciFlat` (`WeakBckwdsDevFlatLimitChartsProof.lean`): the Ricci energy of the
rows vanishes (`thm1560RicciEnergyVanishes_of_static`) and Theorem 15.60 (1)
(`thm1560RicciFlat_of_localCharts_closed` with `limitRowLocalChartsAlong_glue`) gives `Ric = 0`
at every interior chart time `s < 0`. It does not use the static-cone conclusion, the
Thm 15.80 Claim, `hsv_band`, `hDevWA` or any spine box.

* `weakBckwdsDevSlabScalarZero`: the frozen `WeakBckwdsDevSlabScalarZeroStatement`, proved
  (`R = tr Ric = 0`, `metricScalarAt_eq_zero_of_metricRicciAt_eq_zero`).
* `weakBckwdsDevSlabPotentialSelfSimilar_of_bracket_trace`: (G-b) over (Gb-1) and (Gb-2) only.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt` (in statements), `Lem_tdrrm` (g),
SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport`, `hDevWA`, spine box, `d_s|ℛ = d_g` or time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(Gb-3), proved: the slab limit is scalar flat at interior chart times `s < 0`.** The slab
rows are the limit rows of the reindexed row hypotheses, so the proved `Ric = 0`
(`weakBckwdsDevLimitRicciFlat`, from the `εᵢ`-static row hypothesis) applies; `R = tr Ric`. -/
theorem weakBckwdsDevSlabScalarZero : WeakBckwdsDevSlabScalarZeroStatement.{u} E := by
  intro _ n _ _ Y X D ε y U ψ h t _ L _ ξ hξ hD κ₀ Rl Cr hlim c s hsi hs0 p
  exact metricScalarAt_eq_zero_of_metricRicciAt_eq_zero (c.metric s)
    (weakBckwdsDevLimitRicciFlat (h.comp (L.strictMono.comp hξ).tendsto_atTop) hD hlim c hsi
      hs0 p)

/-- **(G-b) over (Gb-1) and (Gb-2)**: (Gb-3) is now proved. -/
theorem weakBckwdsDevSlabPotentialSelfSimilar_of_bracket_trace
    (hB : WeakBckwdsDevSlabPotentialBracketStatement.{u} E)
    (hTr : WeakBckwdsDevSlabPotentialTraceStatement.{u} E) :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E :=
  weakBckwdsDevSlabPotentialSelfSimilar_of_children hB hTr weakBckwdsDevSlabScalarZero

end RicciFlow.Bamler.Structure
