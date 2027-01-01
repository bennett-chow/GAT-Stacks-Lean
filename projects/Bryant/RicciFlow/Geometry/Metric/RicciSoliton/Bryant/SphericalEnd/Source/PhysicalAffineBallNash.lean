/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalBallChartNash
import RicciFlow.Geometry.Metric.Convergence.HeatLagChart

/-! # Pointed entropy in affine heat coordinates on an original physical sheet -/
noncomputable section
open Set Filter MeasureTheory Real Bamler Manifold DifferentialGeometry TopologicalSpace Metric
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Metric
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)
private abbrev V := Euc 4

/-- A physical sheet needs no globally measurable extension as input. Its unscaled
coefficient form in the chosen frame and its marked ball mass give the pointed bound. -/
theorem exists_physical_affine_ball_nash_tolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Ioo (0 : ℝ) 1, ∀ R₀ : ℝ, ∃ r : ℝ, 0 < r ∧ 8 * R₀ < r ∧
      ∀ (j : ℕ) (s t : physicalWindow j) (hst : s < t),
      (s : ℝ) - 1 ∈ physicalWindow j → ((t : ℝ) - s) ≤ β → ∀ p : S.Space,
      let τ := (t : ℝ) - s
      let g := (B.originalSolution j).base.metric
      let K := B.normalizedKernel j
      let ν := conjugateKernelMeasure g K t p s
      let G := scaleMetric τ⁻¹ (inv_pos.mpr (sub_pos.mpr hst)) (g s)
      ∀ (U : Opens V) (f : V → S.Space), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f U → InjOn f U →
      ∀ (o : V) (L : V ≃L[ℝ] V),
      let A := heatChartAffine o L (sqrt τ) (sqrt_pos.mpr (sub_pos.mpr hst))
      MapsTo A (closedBall (0 : V) (2*r)) U →
      (∀ x ∈ closedBall (0 : V) (2*r), ∀ v : V,
        let w := pullbackMetricCoefficients (g s) f (A x) (L v) (L v)
        ‖v‖^2 ≤ (1+β)*w ∧ w ≤ (1+β)*‖v‖^2) →
      ∀ z ∈ closedBall (0 : V) (r/4), 1-β ≤ ν.real (riemannianBallOf G (f (A z)) R₀) →
        -ε ≤ pointedNashEntropy g K s t p := by
  classical
  obtain ⟨β,hβ,H⟩ := B.exists_physical_ball_chart_nash_tolerance hε
  refine ⟨β,hβ,fun R₀ => ?_⟩
  obtain ⟨r,hr,hR,H'⟩ := H R₀
  refine ⟨r,hr,hR,?_⟩
  intro j s t hst hwait hlag p τ g K ν G U f hf hi o L A hfit hgeom z hz hmass
  let W : Opens V := ⟨A ⁻¹' U, U.isOpen.preimage A.continuous⟩
  let f₀ : V → S.Space := f ∘ A
  have hf₀ : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f₀ W := fun y =>
    (A.isLocalDiffeomorph y.val).comp (𝓡 4) S.Space (hf ⟨A y.val,y.2⟩)
  have hi₀ : InjOn f₀ W := fun _ hy _ hx h => A.injective (hi hy hx h)
  let F := RicciFlow.Geometry.partialDiffeomorphOfInjOnOpen f₀ W.isOpen hf₀ hi₀
  let e := (W : Set V).piecewise f₀ (fun _ => p)
  have hsame : EqOn e f₀ W := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hm : Measurable e := hf₀.contMDiffOn.continuousOn.measurable_piecewise
    continuousOn_const W.isOpen.measurableSet
  have he : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ e W := fun y => ⟨F,y.2,hsame⟩
  have hei : InjOn e W := hi₀.congr (hsame.symm)
  have hzw : z ∈ W := hfit (closedBall_subset_closedBall (by linarith : r/4 ≤ 2*r) hz)
  apply H' j s t hst hwait hlag p W e he hei hm hfit ?_ z hz
  · rwa [hsame hzw]
  · intro x hx v
    have hloc : e =ᶠ[𝓝 x] f₀ := Filter.eventuallyEq_of_mem (W.isOpen.mem_nhds (hfit hx)) hsame
    have h := pullbackMetricCoefficients_eq_of_eventuallyEq G hloc
    have hh := congrArg (fun b : V →L[ℝ] V →L[ℝ] ℝ => b v v) h
    have hsc := heatChartAffine_scaled_quadratic (g s) f o L τ (sub_pos.mpr hst) x v
      ((hf ⟨A x,hfit hx⟩).mdifferentiableAt (by simp))
    have heq : pullbackMetricCoefficients G e x v v =
        pullbackMetricCoefficients (g s) f (A x) (L v) (L v) := hh.trans hsc
    change ‖v‖^2 ≤ (1+β)*pullbackMetricCoefficients G e x v v ∧
      pullbackMetricCoefficients G e x v v ≤ (1+β)*‖v‖^2
    rw [heq]
    exact hgeom x hx v
end BryantBlueprint.PhysicalSourceSlabs
