/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityEquation

/-! # One source Nash normalization for every chart of the same tangent

The bounded actual unit Nash anchors select one strict subsequence before any
window, chart, time or point. The resulting presentation has the identical
metric-flow-pair target and its literal original closed rows. On every regular
chart its differential Perelman bracket equals that one source entropy limit.

This is the source normalization in Bamler III, arXiv v2,
`Thm_limit_from_selfsimilar`, `eq_soliton_eq_limit_2`. No identification with the
distinguished limit measure's Nash integral is asserted here.
-/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- One strict extraction of the actual presenting rows supplies a finite
nonpositive entropy limit which normalizes all regular charts of the same
target. The extraction and the constant are chosen before every chart and
point; all original metric and density comparisons remain those of this
explicit subsequence presentation. -/
theorem exists_same_tangent_scalar_bracket_normalization {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    ∃ W ∈ Icc L (0 : ℝ), ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ,
      let R := P.subsequence σ hσ.tendsto_atTop
      Tendsto R.unitNashAnchor atTop (𝓝 W) ∧ Tendsto (ε ∘ σ) atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, R.rowAlmostSelfsimilar i 0 (R.pole i) (ε (σ i)) 1) ∧
      ∀ (a b : ℝ), b ≤ 0 →
      ∀ (htimes : ∀ o, (restrictFamily R.poleRows (Ioo a b) o).times = Ioo a b)
        (τ : ℕ → ℕ), StrictMono τ →
      ∀ (K : ConvergenceChart (fun o => restrictFamily R.poleRows (Ioo a b) (o.map τ))
          ((restrictCorrespondence (P := R.poleRows) R.comparison (Ioo a b)).reindex
            (Option.map τ)) ∅)
        (V : Opens K.lim.Carrier) [SigmaCompactSpace V] (t : ℝ),
      t ∈ interior K.lim.times → ∀ x : V,
        let A := restrictFamily R.poleRows (Ioo a b) none
        let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
        let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
        let g := (K.lim.metric t).restrictOpen V
        let f (y : V) := -Real.log (v (t,y.val)) -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
        perelmanDifferentialBracket g (0-t) f x = W := by
  obtain ⟨W, hW, σ, hσ, hlim, hε', hgood'⟩ :=
    P.exists_unitNashAnchor_limit_with_selfsimilar_rows hε hgood
  refine ⟨W, hW, σ, hσ, ?_⟩
  intro R
  have hlim' : Tendsto R.unitNashAnchor atTop (𝓝 W) := by
    simpa only [show R.unitNashAnchor = P.unitNashAnchor ∘ σ from rfl] using hlim
  refine ⟨hlim', hε', hgood', ?_⟩
  intro a b hb htimes τ hτ K V _ t ht x
  exact R.tangent_regular_chart_scalar_selfsimilarity hε' hgood' hlim' hb htimes τ hτ K V ht x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
