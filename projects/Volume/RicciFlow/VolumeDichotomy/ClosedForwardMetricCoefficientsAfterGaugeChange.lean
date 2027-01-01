/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalMetricCoefficientsInOneGauge
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalPullback
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients

/-! # Transport of the physical metric jets to a common forward coordinate chart -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- The pullback coefficients only use the value and derivative of the parameterization
at the given point. The row map can therefore be any of the prescribed local diffeomorphisms. -/
theorem closedForward_metric_coefficients_comp_local_diffeomorph
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (a : M → N) (da : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ a)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : F → M) {z : F}
    (dj : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) j z) :
    pullbackMetricCoefficients (localPullMetric g a da) j z =
      pullbackMetricCoefficients g (a ∘ j) z := by
  ext v w
  rw [pullbackMetricCoefficients_apply,pullbackMetricCoefficients_apply,localPullMetric_inner,
    mfderiv_comp z (da.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) dj]
  rfl

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- The metric jets of the same physical row pass to any forward map whose coordinates
are related by the given smooth changes converging to the identity. -/
theorem closedForward_metric_coefficients_after_actual_gauge_change [SigmaCompactSpace M]
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (a : ℕ → M → N)
    (da : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (a i))
    (g : SmoothRiemannianMetric 𝓘(ℝ, V) M)
    (metric : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (a i) (da i)) g g)
    (p : M) (U : Set V) (op : IsOpen U) (inside : U ⊆ (extChartAt 𝓘(ℝ, V) p).target)
    (η : ℕ → V → V) (jets : MapCInfConvergenceOnCompacts U η id) (F : ℕ → V → N)
    (same : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (η i) U ∧ MapsTo (η i) U (extChartAt 𝓘(ℝ, V) p).target ∧
      EqOn ((a i ∘ (extChartAt 𝓘(ℝ, V) p).symm) ∘ η i) (F i) U) :
    MapCInfConvergenceOnCompacts U (fun i => pullbackMetricCoefficients (G i) (F i))
      (fun z => chartGramBilin g p ((extChartAt 𝓘(ℝ, V) p).symm z)) := by
  let c := extChartAtPartialDiffeomorph 𝓘(ℝ, V) ∞ p
  have sm i : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (a i ∘ c.symm) c.target :=
    (da i).contMDiff.comp_contMDiffOn c.contMDiffOn_invFun
  have h := closedPhysical_metric_coefficients_converge_in_carrier_coordinates G a da g metric p
  have slim : ContDiffOn ℝ ∞ (fun z => chartGramBilin g p ((extChartAt 𝓘(ℝ, V) p).symm z))
      (extChartAt 𝓘(ℝ, V) p).target := by
    rw [contDiffOn_clm_apply]
    intro v
    rw [contDiffOn_clm_apply]
    intro w
    have reg := ContDiffOn.sum (s := Finset.univ) fun i _ => ContDiffOn.sum (s := Finset.univ)
      fun j _ => (((chartGramOnE_contDiffOn g p i j).mul
        (contDiffOn_const (c := (chartModelBasis V).equivFun v i))).mul
        (contDiffOn_const (c := (chartModelBasis V).equivFun w j)))
    simpa only [chartGramBilin_apply,chartGramOnE_def] using reg
  have cv := jets.pullbackForm_comp_fderiv_locally c.open_target h
    (fun _ _ incl => ⟨U,op,incl,Subset.rfl,same.mono fun _ hi => ⟨hi.1,hi.2.1⟩⟩)
    contDiffOn_id (fun i => contDiffOn_pullback_metric_coefficients (G i) c.open_target (sm i))
    slim inside
  apply cv.congr_eventually op
  · filter_upwards [same] with i hi z hz
    ext v w
    exact (pullbackMetricCoefficients_fderiv_of_eqOn (G i) op hz
      ((hi.1.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp))
      (((sm i).contMDiffAt (c.open_target.mem_nhds (hi.2.1 hz))).mdifferentiableAt (by simp))
      hi.2.2 v w).symm
  · intro z _
    ext v w
    simp only [id_eq,fderiv_id,pullbackForm_apply,ContinuousLinearMap.id_apply]

end RicciFlow.VolumeDichotomy
