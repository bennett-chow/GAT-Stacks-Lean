/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarAllPoleChartKernelBound
import RicciFlow.VolumeDichotomy.ClosedEveryNativeRegularPointKernelBound
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # A uniform physical two-point density bound at all strict-past pairs -/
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

/-- For a single selfsimilar closed limit, the ordinary two-point heat density
is bounded by one constant times inverse-square heat age for every earlier
spatial point and every later pole. The constant is chosen before both times. -/
theorem original_all_poles_kernel_le_inverse_square_age
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    let S := P.originalOpenPairs none
    ∃ C : ℝ, 0 < C ∧ ∀ z w : S.flow.SpaceTime, (w.time : ℝ) < z.time →
      ‖S.flow.regularPartHeatKernel z w‖ ≤ C / ((z.time : ℝ) - w.time)^2 := by
  intro S
  obtain ⟨C,pos,bound⟩ := P.original_all_poles_chart_kernel_le_inverse_square_age
    dim full (dim.symm ▸ conc) terminal vanish good
  obtain ⟨σ,mono,ι,_,K,_,_,_,_,_,mass⟩ := P.exists_original_stable_covering_atlas_of_full_mass
    dim full terminal conc reg.toUnitSplitStatic reg.toClosedPastThreeSplitUnitRegularity
  refine ⟨C,pos,?_⟩
  intro z w before
  let age := (z.time : ℝ) - w.time
  have agePos : 0 < age := sub_pos.mpr before
  let ρ : ℝ≥0 := ⟨Real.sqrt age,Real.sqrt_nonneg _⟩
  have posρ : 0 < (ρ : ℝ) := Real.sqrt_pos.mpr agePos
  have sq : (ρ : ℝ)^2 = age := Real.sq_sqrt agePos.le
  have fourth : (ρ : ℝ)^4 = age^2 := by rw [show 4 = 2 * 2 from rfl,pow_mul,sq]
  have ht : (w.time : ℝ) = z.time - (ρ : ℝ)^2 := by rw [sq]; exact (sub_sub_cancel _ _).symm
  let capValue := C / (ρ : ℝ)^4
  have capNonneg : 0 ≤ capValue := div_nonneg pos.le (by positivity)
  change ‖S.flow.regularPartHeatKernel z w‖ ≤ C / age^2
  rw [← fourth]
  by_cases wRegular : w ∈ S.flow.regularPart
  swap
  · rw [regularPartHeatKernel_of_not_mem (fun hit => wRegular hit.1),norm_zero]
    exact capNonneg
  have time : S.times = Iio 0 := P.originalOpenPairs_times full none
  have ord : S.times.OrdConnected := time.symm ▸ ordConnected_Iio
  have past (t : ℝ) (ht : t ∈ S.times) : ∃ r ∈ S.times, r < t :=
    ⟨t-1,time.ge ((sub_one_lt t).trans (time.le ht)),sub_one_lt t⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (regularPartHeatKernel_nonneg ord past wRegular before)]
  obtain ⟨φ,neigh,⟨p,s⟩,eq⟩ := wRegular
  have times : (s : ℝ) = z.time-(ρ : ℝ)^2 :=
    (congrArg (fun y : S.flow.SpaceTime => (y.time : ℝ)) eq).trans ht
  have earlier : (s : ℝ) < z.time := times.trans_lt (sub_lt_self _
    (sq_pos_of_pos posρ))
  let τ : Iio (0 : ℝ) := ⟨s,time.le (φ.times_subset s.2)⟩
  let T := {j : ι // (s : ℝ) ∈ interior (K j).lim.times}
  let a : S.times := ⟨s,φ.times_subset s.2⟩
  let U : Set (S.flow.Slice a) := ⋃ j : T,
    range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)
  let μ := S.flow.kernel a z.time earlier.le z.point
  let : IsProbabilityMeasure μ := (S.flow.kernelProbability a z.time earlier.le z.point).property
  have allMass : μ U = 1 := (mass τ).2 ⟨z.time,z.time.2.2⟩ earlier z.point
  have acc := isLeftAccumulationTime_of_leftOpen ord past a.2
  have op : IsOpen U := isOpen_iUnion fun j =>
    ((K j.val).lim.isOpenEmbedding_slice (interior_subset j.property) acc).isOpen_range
  have live : ∀ᵐ y ∂μ, y ∈ U := (mem_ae_iff_prob_eq_one op.measurableSet).mpr allMass
  have cap : ∀ᵐ y ∂μ, S.flow.regularPartHeatKernel z ⟨a,y⟩ ≤ capValue := by
    filter_upwards [live] with y hy
    obtain ⟨j,x,rfl⟩ := mem_iUnion.mp hy
    have actual := bound z ρ (NNReal.coe_pos.mp posρ) σ mono (K j.val) (times ▸ j.property) x
    let φj := (K j.val).lim
    have timeEq : (⟨(z.time : ℝ)-(ρ : ℝ)^2,interior_subset (times ▸ j.property)⟩ : φj.times) =
        ⟨(s : ℝ),interior_subset j.property⟩ := Subtype.ext times.symm
    rw [timeEq] at actual
    exact actual
  have timeAt : (s : ℝ) = w.time :=
    congrArg (fun y : S.flow.SpaceTime => (y.time : ℝ)) eq
  have nearS : φ.times ∈ 𝓝[S.times] (s : ℝ) := timeAt.symm ▸ neigh
  rw [← eq]
  exact Closing.regular_kernel_cap_of_transition_ae_cap ord past φ z
    ⟨s.2,nearS⟩ earlier capNonneg cap p

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
