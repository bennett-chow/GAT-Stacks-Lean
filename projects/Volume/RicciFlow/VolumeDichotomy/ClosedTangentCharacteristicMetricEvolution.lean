/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketSoliton
import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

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
namespace RicciFlow.VolumeDichotomy

/-- The Lie derivative of a smooth metric in a gradient direction is twice its Hessian. -/
theorem characteristic_lie_derivative_gradient_metric
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (v w : TangentSpace I x) :
    lieDerivMetric g (gradG g ⟨f,hf⟩) x v w = 2 * hessFun g f x v w := by
  have one := hessFun_eq_cov_grad g hf x v w
  have two := hessFun_eq_cov_grad g hf x w v
  have symm := hessFun_symm_of_boundaryless g hf x w v
  have swap := g.symm x v ((LeviCivita g) (fun y => gradFun g f y) x w)
  exact (cartan_formula_for_lie_deriv_metric g (gradG g ⟨f,hf⟩) x v w).trans
    ((congrArg₂ (· + ·) one.symm (swap.trans (two.symm.trans symm))).trans (two_mul _).symm)

end RicciFlow.VolumeDichotomy
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

private theorem characteristic_metric_rate (R H g l τ : ℝ) (lie : l = 2 * H)
    (sol : R + H = (1 / τ / 2) * g) : -2*R = l-g/τ := by
  rw [lie]
  linear_combination -2*sol

/-- In each prescribed regular comparison chart, the time derivative of the actual metric
minus its Lie derivative along the calibrated potential gradient is minus the metric
divided by age. This uses the Ricci flow and soliton equations on that same chart. -/
theorem tangent_regular_chart_characteristic_metric_evolution {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let F (y : V) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t)) - W
    ∃ hF : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ F, ∀ (x : V) (v w : TangentSpace (𝓡 K.lim.dim) x),
      HasDerivAt (fun r => ((K.lim.metric r).restrictOpen V).inner x v w)
        (lieDerivMetric g (gradG g ⟨F,hF⟩) x v w - g.inner x v w / (0-t)) t := by
  intro A hI v g F
  obtain ⟨hF,sol,_⟩ := P.tangent_regular_chart_source_entropy_soliton hε hgood hW hb htimes
    σ hσ K V ht
  refine ⟨hF,?_⟩
  intro x u w
  have hlie := characteristic_lie_derivative_gradient_metric g F hF x u w
  have rf := ((K.lim.isRicciFlowOn.restrictOpen V).equation t (interior_subset ht) x u w).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have hs := sol x u w
  change ricciTensor g x u w + hessFun g F x u w = (1/(0-t)/2) * g.inner x u w at hs
  exact rf.congr_deriv (characteristic_metric_rate _ _ _ _ _ hlie hs)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
