/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarGlobalOrdinaryKernelBound
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelJointMeasurability
import RicciFlow.Bamler.MetricFlow.NaturalFirstCountable

/-! # Bounded, pointwise-defined conjugate densities on the prescribed limit -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.SmoothFlow MeasureTheory
attribute [local instance] borelOf
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Averaging the original kernels against any later probability is integrable at
every earlier point. The same inverse-square heat-age bound holds for the average,
which is continuous on the earlier native regular spacetime. -/
theorem original_probability_kernel_average_on_every_earlier_point
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    let S := P.originalOpenPairs none
    ∃ C : ℝ, 0 < C ∧ ∀ (b : S.times) (m : ProbabilityMeasure (S.flow.Slice b)),
      let k (y : S.flow.SpaceTime) (p : S.flow.Slice b) := S.flow.regularPartHeatKernel ⟨b,p⟩ y
      let v (y : S.flow.SpaceTime) := ∫ p, k y p ∂(m : Measure (S.flow.Slice b))
      ∀ w : S.flow.SpaceTime, (w.time : ℝ) < b →
        Integrable (k w) (m : Measure (S.flow.Slice b)) ∧
        0 ≤ v w ∧ v w ≤ C / ((b : ℝ)-w.time)^2 ∧
        (w ∈ S.flow.regularPart → ContinuousAt v w) := by
  intro S
  have times : S.times = Iio 0 := P.originalOpenPairs_times full none
  have ord : S.times.OrdConnected := times.symm ▸ ordConnected_Iio
  have past (t : ℝ) (ht : t ∈ S.times) : ∃ r ∈ S.times, r < t :=
    ⟨t-1,times.ge ((sub_one_lt t).trans (times.le ht)),sub_one_lt t⟩
  obtain ⟨C,pos,bound⟩ := P.original_all_poles_kernel_le_inverse_square_age dim full terminal
    conc reg vanish good
  refine ⟨C,pos,?_⟩
  intro b m k v w earlier
  let law := (m : Measure (S.flow.Slice b))
  let : IsProbabilityMeasure law := m.property
  have meas (y : S.flow.SpaceTime) : Measurable (k y) := measurable_original_two_point_heat_kernel
    S.flow ord past (fun p => ⟨b,p⟩) (fun _ => y)
    (S.flow.continuous_sliceInclusion b (isLeftAccumulationTime_of_leftOpen ord past b.2))
    continuous_const
  have upper (y : S.flow.SpaceTime) (hy : (y.time : ℝ) < b) (p : S.flow.Slice b) :
      ‖k y p‖ ≤ C / ((b : ℝ)-y.time)^2 := bound ⟨b,p⟩ y hy
  have atPoint : ∀ᵐ p ∂law, ‖k w p‖ ≤ C / ((b : ℝ)-w.time)^2 :=
    .of_forall (upper w earlier)
  have nonneg (p : S.flow.Slice b) : 0 ≤ k w p := by
    by_cases hw : w ∈ S.flow.regularPart
    · exact regularPartHeatKernel_nonneg ord past hw earlier
    · exact (regularPartHeatKernel_of_not_mem (F := S.flow) (x := ⟨b,p⟩)
        (y := w) (fun hit => hw hit.1)).ge
  have avg : ‖v w‖ ≤ C / ((b : ℝ)-w.time)^2 := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const atPoint
  refine ⟨Integrable.of_bound (meas w).aestronglyMeasurable _ atPoint,
    integral_nonneg nonneg,(le_abs_self _).trans avg,?_⟩
  intro regular
  let δ := ((b : ℝ)-w.time) / 2
  have δpos : 0 < δ := half_pos (sub_pos.mpr earlier)
  have margin : (w.time : ℝ) < b - δ := by dsimp only [δ]; linarith only [earlier]
  have near := S.flow.continuous_time.continuousAt (x := w) |>.eventually (Iio_mem_nhds margin)
  refine continuousAt_of_dominated (F := k) (μ := law) (bound := fun _ => C / δ^2)
    (.of_forall fun y => (meas y).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [near] with y close
    change (y.time : ℝ) < b - δ at close
    have age : δ ≤ (b : ℝ) - y.time := by linarith only [close]
    exact .of_forall fun p => (upper y (by linarith only [close,δpos]) p).trans
      (div_le_div_of_nonneg_left pos.le (sq_pos_of_pos δpos) (pow_le_pow_left₀ δpos.le age 2))
  · refine .of_forall fun p => ?_
    have pair := continuousAt_original_two_point_heat_kernel_of_regular S.flow ord past ⟨b,p⟩ w
      regular earlier
    exact pair.comp (f := fun y : S.flow.SpaceTime => ((⟨b,p⟩ : S.flow.SpaceTime),y))
      (continuousAt_const.prodMk continuousAt_id)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
