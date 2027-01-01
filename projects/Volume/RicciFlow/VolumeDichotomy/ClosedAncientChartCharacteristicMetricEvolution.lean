/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicMetricEvolution
import RicciFlow.VolumeDichotomy.ClosedAncientChartDistinguishedTransport

/-! # The metric evolution in the regular characteristic gauge -/
noncomputable section
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- In each prescribed regular comparison chart, the time derivative of the actual metric
minus its Lie derivative along the calibrated potential gradient is minus the metric
divided by age. This uses the Ricci flow and soliton equations on that same chart. -/
theorem ancient_chart_characteristic_metric_evolution (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E))) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) :
    let A := P.originalOpenPairs none
    let hI := (P.original_strict_past_setting full conc).ordConnected_times none
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let F (y : V) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t)) - W
    ∃ hF : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ F, ∀ (x : V) (v w : TangentSpace (𝓡 K.lim.dim) x),
      HasDerivAt (fun r => ((K.lim.metric r).restrictOpen V).inner x v w)
        (lieDerivMetric g (gradG g ⟨F,hF⟩) x v w - g.inner x v w / (0-t)) t := by
  intro A hI v g F
  let f (y : V) := -Real.log (v (t,y.val)) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
  obtain ⟨hf,base⟩ := P.ancient_chart_distinguished_gradient_soliton full conc hε hgood σ hσ K V ht
  change ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f at hf
  change gradientRicciSoliton g ⟨f,hf⟩ (1/(0-t)) at base
  have hF : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ F := hf.sub contMDiff_const
  have sol : gradientRicciSoliton g ⟨F,hF⟩ (1/(0-t)) := by
    have shift : (⟨f,hf⟩ + ContMDiffMap.const (-W) : C^∞⟮𝓡 K.lim.dim, V; ℝ⟯) = ⟨F,hF⟩ := by
      ext y
      change f y + -W = f y - W
      ring
    rw [← shift]
    exact gradientRicciSoliton_add_const base (-W)
  refine ⟨hF,?_⟩
  intro x u w
  have hlie := characteristic_lie_derivative_gradient_metric g F hF x u w
  have rf := ((K.lim.isRicciFlowOn.restrictOpen V).equation t (interior_subset ht) x u w).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have hs := sol x u w
  change ricciTensor g x u w + hessFun g F x u w = (1/(0-t)/2) * g.inner x u w at hs
  apply rf.congr_deriv
  rw [hlie]
  linear_combination -2*hs

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
