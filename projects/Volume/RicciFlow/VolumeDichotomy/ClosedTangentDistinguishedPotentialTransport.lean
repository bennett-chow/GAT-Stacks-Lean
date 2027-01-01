/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentDistinguishedScalarIdentities
import RicciFlow.VolumeDichotomy.ClosedShrinkingPotentialTimeDerivative
import RicciFlow.VolumeDichotomy.ClosedRegularChartActualConjugateEquation
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Transport of the distinguished potential on an original tangent chart -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- In chart time the distinguished log density obeys
`∂ₜ f = |∇f|²` on the actual shrinking tangent. -/
theorem tangent_regular_chart_distinguished_potential_hasDerivAt
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [SigmaCompactSpace W] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : W) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let g := (K.lim.metric t).restrictOpen W
    let f (r : ℝ) (y : W) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r))
    HasDerivAt (fun r => f r x) (normGradSqFun g (f t) x) t := by
  intro R hI v g f
  have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1
  have vs : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (fun y : K.lim.Carrier => v (t,y)) :=
    contMDiffOn_univ.mp (pos.1.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ht))
  have neg := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  apply closedTangent_potential_transport_of_conjugate_trace g (Module.finrank ℝ E)
    (fun r (z : W) => v (r,z.val)) neg (vs.comp contMDiff_subtype_val)
    (fun y => pos.2 (t,y.val) ht) x
  · have eqn := closedRegularChart_actual_density_conjugate_equation hI R.conjugate K.lim ht x.val
    dsimp only [g]
    rw [laplacian_restrictOpen (K.lim.metric t) W (fun y => v (t,y)) vs x,
      CheegerGromovCompactness.metricScalarAt_restrictOpen]
    exact eqn
  · exact P.tangent_regular_chart_scalar_trace hε hgood hb htimes σ hσ K W ht x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
