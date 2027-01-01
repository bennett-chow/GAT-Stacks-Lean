/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactChartAe
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Locality

/-! Uniqueness of actual finite-energy intrinsic weak gradients. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private theorem weak_gradient_ae_eq_on_chart
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G J : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G) (hJ : HasWeakRiemannianGradLp g u J)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hJn : MemLp (fun x => Real.sqrt (g.inner x (J x) (J x))) 2
      (riemannianVolumeMeasure I M g))
    (a : M) {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a) :
    G =ᵐ[(riemannianVolumeMeasure I M g).restrict
      ((chartAt H a).source ∩ (fun x => toEuclidean (E := E) (extChartAt I a x)) ⁻¹' Ω)] J := by
  let wG := hG.chartPushedRawWitness hu hGn a hΩ hΩc hΩT
  let wJ := hJ.chartPushedRawWitness hu hJn a hΩ hΩc hΩT
  have hw := DeGiorgi.MemW1pWitness.weakGrad_ae_eq_of_ae_eq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ (Subset.rfl) wG wJ (EventuallyEq.rfl)
  have hcomp (i : Fin (Module.finrank ℝ E)) :
      Chart.chartPushedRaw I a (fun x => g.inner x (G x) (chartBasisVecFiber a i x))
        =ᵐ[volume.restrict Ω]
      Chart.chartPushedRaw I a (fun x => g.inner x (J x) (chartBasisVecFiber a i x)) := by
    filter_upwards [hw] with y hy
    exact congrArg (fun z : V => z i) hy
  have hpull := ae_chart_of_ae_local_compact g a hΩ hΩc hΩT (ae_all_iff.mpr hcomp)
  let W := (chartAt H a).source ∩
    (fun x => toEuclidean (E := E) (extChartAt I a x)) ⁻¹' Ω
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun x => toEuclidean (E := E) (extChartAt I a x))
        (chartAt H a).source := (toEuclidean (E := E)).continuous.comp_continuousOn (by
      simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) a)
    exact hc.isOpen_inter_preimage (chartAt H a).open_source hΩ
  filter_upwards [hpull, ae_restrict_mem hW.measurableSet] with x hx hxW
  have hxS : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hxW.1
  have hxB : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxW.1
  have hpair (i : Fin (Module.finrank ℝ E)) :
      g.inner x (G x) (chartBasisVecFiber (I := I) a i x) =
        g.inner x (J x) (chartBasisVecFiber (I := I) a i x) := by
    have hi := hx i
    rw [Chart.chartPushedRaw_apply_of_mem a _ (hΩT (subset_closure hxW.2)),
      Chart.chartPushedRaw_apply_of_mem a _ (hΩT (subset_closure hxW.2)),
      ContinuousLinearEquiv.symm_apply_apply, (extChartAt I a).left_inv hxS] at hi
    exact hi
  have hlin : (g.inner x (G x)).toLinearMap = (g.inner x (J x)).toLinearMap := by
    apply (chartBasisFamily (I := I) a hxB).ext
    intro i
    simpa only [ContinuousLinearMap.coe_coe, chartBasisFamily_apply] using hpair i
  apply metricFlatLinear_injective g x
  ext v
  exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L v) hlin

/-- An L2 scalar function has at most one finite-energy intrinsic weak gradient,
up to almost-everywhere equality, on a possibly noncompact manifold. -/
theorem HasWeakRiemannianGradLp.ae_eq_noncompact
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G J : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G) (hJ : HasWeakRiemannianGradLp g u J)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hJn : MemLp (fun x => Real.sqrt (g.inner x (J x) (J x))) 2
      (riemannianVolumeMeasure I M g)) :
    G =ᵐ[riemannianVolumeMeasure I M g] J := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hlocal (x : M) : ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ G =ᵐ[μ.restrict W] J := by
    let e := toEuclidean (E := E)
    let y := e (extChartAt I x x)
    have hxS : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hyT : y ∈ Chart.chartTargetEuclid (I := I) x :=
      ⟨extChartAt I x x, (extChartAt I x).map_source hxS, rfl⟩
    obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp (Chart.chartTargetEuclid_isOpen x) y hyT
    let Ω := Metric.ball y (r / 2)
    have hΩ : IsOpen Ω := Metric.isOpen_ball
    have hΩc : IsCompact (closure Ω) := by
      rw [closure_ball y (half_pos hr).ne']
      exact isCompact_closedBall _ _
    have hΩT : closure Ω ⊆ Chart.chartTargetEuclid (I := I) x := by
      rw [closure_ball y (half_pos hr).ne']
      exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrT
    let W := (chartAt H x).source ∩ (fun z => e (extChartAt I x z)) ⁻¹' Ω
    have hW : IsOpen W := by
      have hc : ContinuousOn (fun z => e (extChartAt I x z)) (chartAt H x).source :=
        e.continuous.comp_continuousOn (by
          simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) x)
      exact hc.isOpen_inter_preimage (chartAt H x).open_source hΩ
    exact ⟨W, hW, ⟨mem_chart_source H x, Metric.mem_ball_self (half_pos hr)⟩,
      weak_gradient_ae_eq_on_chart hG hJ hu hGn hJn x hΩ hΩc hΩT⟩
  choose W hW hxW hae using hlocal
  obtain ⟨s, hs, hcover⟩ := countable_cover_nhds (fun a => (hW a).mem_nhds (hxW a))
  have hall : G =ᵐ[μ.restrict (⋃ x ∈ s, W x)] J :=
    (ae_restrict_biUnion_iff W hs _).mpr fun x _ => hae x
  rwa [hcover, Measure.restrict_univ] at hall
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
