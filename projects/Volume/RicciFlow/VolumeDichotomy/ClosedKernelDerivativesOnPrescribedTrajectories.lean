/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPrescribedNativeTrajectoryVelocity
import RicciFlow.VolumeDichotomy.ClosedActualForwardKernelGermInNativeCharts
import RicciFlow.VolumeDichotomy.ClosedActualConjugateKernelGermInNativeCharts
import RicciFlow.VolumeDichotomy.ClosedHeatAlongPhysicalSolitonTrajectories

/-! # Differentiating the actual forward and terminal kernel tests along the prescribed path -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The time derivative of the original bounded transition integral along a
surviving path is computed in the prescribed chart containing its endpoint. -/
theorem forward_kernel_derivative_on_prescribed_trajectory {I : Set ℝ}
    {S : MetricFlowPair.{u} I} {ord : S.times.OrdConnected} {n : ℕ} {W : ℝ}
    {z : ℝ → S.flow.SpaceTime} {t : ℝ} (native : HasOriginalNativeCharacteristicAt S ord n W z t)
    {H : ℝ≥0} (conc : S.flow.IsHConcentrated H) (past : S.times ⊆ Iio (0 : ℝ))
    (φ : S.flow.RegularChart) (ht : t ∈ interior φ.times) (x : φ.Carrier)
    (hit : z t = φ.toSpaceTime (x, ⟨t, interior_subset ht⟩))
    (s : S.times) (prior : (s : ℝ) < t) (data : S.flow.Slice s → ℝ) (meas : Measurable data)
    (B : ℝ) (bound : ∀ x, ‖data x‖ ≤ B) (u : S.flow.SpaceTime → ℝ)
    (values : ∀ (p : S.flow.SpaceTime) (h : s < p.time),
      u p = ∫ y, data y ∂S.flow.kernel s p.time h.le p.point) :
    let v (r : ℝ) (y : φ.Carrier) := pullFun φ id u (r,y)
    let F (y : φ.Carrier) := -Real.log (pullFun φ id (nonterminalDensity ord S.conjugate) (t,y)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-t)) - W
    HasDerivAt (fun r => u (z r)) (sliceLaplacian φ.metric t (v t) x -
      (φ.metric t).inner x (gradientFun (φ.metric t) (v t) x)
      (gradientFun (φ.metric t) F x)) t := by
  intro v F
  obtain ⟨γ,point,rep⟩ := native.in_prescribed_chart conc past φ ht x hit
  obtain ⟨c,d,cd,mid,pde,_⟩ := original_bounded_kernel_germ_on_prescribed_native_chart
    S.flow φ s data meas B bound u values ht prior
  have rate := forward_heat_derivative_on_physical_soliton_trajectory φ.metric cd pde F γ mid
    rep.self_of_nhds.choose_spec.2
  rw [point] at rate
  apply rate.congr_of_eventuallyEq
  filter_upwards [rep] with r hr
  obtain ⟨live,same,_⟩ := hr
  simp only [SmoothConvergence.pullFun,dite_eq_left (interior_subset live),id_eq,same]

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- For an arbitrary terminal probability, its actual ordinary-kernel average
has the backward-age derivative on the same trajectory. The averaging law,
chart, potential and physical clock are all prescribed. -/
theorem original_terminal_kernel_age_derivative_on_prescribed_trajectory
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    let S := P.originalOpenPairs none
    let ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    ∀ (W : ℝ) (b : S.times) (m : ProbabilityMeasure (S.flow.Slice b)) (z : ℝ → S.flow.SpaceTime)
      (a : ℝ) (_ : -a < b) (_ : HasOriginalNativeCharacteristicAt S ord 4 W z (-a))
      (φ : S.flow.RegularChart) (ht : -a ∈ interior φ.times) (x : φ.Carrier)
      (_ : z (-a) = φ.toSpaceTime (x, ⟨-a, interior_subset ht⟩)),
      let avg (p : S.flow.SpaceTime) := ∫ y, S.flow.regularPartHeatKernel ⟨b,y⟩ p
        ∂(m : Measure (S.flow.Slice b))
      let v (r : ℝ) (y : φ.Carrier) := pullFun φ id avg (r,y)
      let F (y : φ.Carrier) :=
        -Real.log (pullFun φ id (nonterminalDensity ord S.conjugate) (-a,y)) -
        (4 : ℝ)/2 * Real.log (4*Real.pi*(0-(-a))) - W
      HasDerivAt (fun r => avg (z (-r)))
        (sliceLaplacian φ.metric (-a) (v (-a)) x - metricScalarAt (φ.metric (-a)) x * v (-a) x +
          (φ.metric (-a)).inner x (gradientFun (φ.metric (-a)) (v (-a)) x)
            (gradientFun (φ.metric (-a)) F x)) a := by
  intro S ord W b m z a prior native φ ht x hit avg v F
  obtain ⟨γ,point,rep⟩ := native.in_prescribed_chart
    (IsHConcentrated.restrict Q.flow conc inter_subset_right) (fun _ h => h.1) φ ht x hit
  obtain ⟨c,d,mid,pde,_⟩ := P.original_later_probability_germ_on_prescribed_native_chart
    dim full terminal conc reg vanish good b m φ (-a) ht prior
  obtain ⟨l,r,base,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
  have mid' : -a ∈ Ioo (max c l) (min d r) :=
    ⟨max_lt mid.1 base.1,lt_min mid.2 base.2⟩
  have inside : Ioo (max c l) (min d r) ⊆ φ.times :=
    (Ioo_subset_Ioo (le_max_right c l) (min_le_right d r)).trans sub
  have rate := conjugate_heat_age_derivative_on_physical_soliton_trajectory φ.metric
    φ.isRicciFlowOn inside (pde.mono (le_max_left c l) (min_le_left d r)) F γ mid'
    rep.self_of_nhds.choose_spec.2
  dsimp only at rate
  rw [point] at rate
  apply rate.congr_of_eventuallyEq
  filter_upwards [(continuous_neg.tendsto a).eventually rep] with r hr
  obtain ⟨live,same,_⟩ := hr
  simp only [SmoothConvergence.pullFun,dite_eq_left (interior_subset live),id_eq,same,avg,S]

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
