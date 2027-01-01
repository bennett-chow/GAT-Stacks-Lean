/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeHeatAlongMovingModelCharts
import RicciFlow.VolumeDichotomy.ClosedActualForwardKernelGermInNativeCharts
import RicciFlow.VolumeDichotomy.ClosedActualConjugateKernelGermInNativeCharts
import RicciFlow.VolumeDichotomy.ClosedMaximalCharacteristicTangentFlow

/-! # Joint regularity of both actual kernel tests along surviving fibers -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry MeasureTheory RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The original forward transition and the average against any later probability
are jointly smooth in time and the initial fiber point throughout the surviving
flow domain. The chart containing the endpoint is selected from the same atlas. -/
theorem original_kernel_tests_jointly_smooth_on_surviving_fibers
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (n : ℕ) (s : ℝ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    let S := P.originalOpenPairs none
    let charts := range fun i => (K i).lim
    let X := CoveredRegularSpacetime S.flow charts n
    let J := coveredSpacetimeModel n
    let c := IsHConcentrated.restrict Q.flow conc inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let V := P.originalAtlasSliceDomain σ K s n
    ∀ (e : V → X)
      (_ : ∀ y, CoveredRegularSpacetime.nativePoint (e y) = (y.val : S.flow.regularPart))
      (Z : (x : X) → TangentSpace J x)
      (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle J X)))
      (_ : ∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1)
      (k : M → V) (x : M) (_ : ContMDiffAt (𝓡 n) (𝓡 n) ∞ k x)
      (t : ℝ) (_ : t-s ∈ maximalIntegralCurveInterval Z (e (k x))),
      let move (q : ℝ × M) := (CoveredRegularSpacetime.nativePoint
        (maximalIntegralCurve Z (e (k q.2)) (q.1-s))).val
      (∀ (b : S.times) (_ : (b : ℝ) < t) (v : S.flow.Slice b → ℝ) (_ : Measurable v)
        (B : ℝ) (_ : ∀ z, ‖v z‖ ≤ B) (u : S.flow.SpaceTime → ℝ),
        (∀ (w : S.flow.SpaceTime) (h : b < w.time), u w = ∫ y, v y ∂S.flow.kernel b w.time h.le
          w.point) → ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ (u ∘ move) (t,x)) ∧
      ∀ (b : S.times) (_ : t < b) (m : ProbabilityMeasure (S.flow.Slice b)),
        ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ (fun q : ℝ × M =>
          ∫ y, S.flow.regularPartHeatKernel ⟨b,y⟩ (move (-q.1,q.2)) ∂m.toMeasure) (-t,x) := by
  intro S charts X J c V e native Z smooth unit k x sk t alive move
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let z := maximalIntegralCurve Z (e (k x)) (t-s)
  obtain ⟨_,⟨i,rfl⟩,hn,p,hit⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  have start : CoveredSpacetime.clock (e (k x)) = s :=
    (congrArg (fun w : S.flow.regularPart => (w.val.time : ℝ)) (native (k x))).trans
      (k x).val.time_val
  have time : (p.1 : ℝ) = t := by
    rw [← (K i).lim.clock_toCoveredRegularSpacetime
      (show (K i).lim ∈ charts from mem_range_self i) hn p,hit]
    change CoveredSpacetime.clock (maximalIntegralCurve Z (e (k x)) (t-s)) = t
    rw [maximal_characteristic_physical_clock Z smooth _ (CoveredRegularSpacetime.contMDiff_clock c)
      unit _ alive,start]
    ring
  have ht : (p.1 : ℝ) ∈ interior (K i).lim.times := interior_mono (fun _ h => h.1) p.1.property
  have transport := P.original_observable_smooth_in_moving_fiber_coordinates σ K c n s e native
    Z smooth k x sk t alive i hn p hit.symm
  constructor
  · intro b prior v meas B bound u values
    obtain ⟨_,_,_,_,_,joint⟩ := original_bounded_kernel_germ_on_prescribed_native_chart
      S.flow (K i).lim b v meas B bound u values ht (time.symm ▸ prior)
    exact transport u (joint p.2)
  · intro b prior m
    obtain ⟨_,_,_,_,joint⟩ := P.original_later_probability_germ_on_prescribed_native_chart
      dim full terminal conc reg vanish good b m (K i).lim p.1 ht (time.symm ▸ prior)
    let avg (w : S.flow.SpaceTime) := ∫ y, S.flow.regularPartHeatKernel ⟨b,y⟩ w ∂m.toMeasure
    have physical := transport avg (joint p.2)
    have reverse : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
        (fun r : ℝ × M => (-r.1,r.2)) (-t,x) := contMDiffAt_fst.neg.prodMk contMDiffAt_snd
    have atAge : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ (avg ∘ move) (- -t,x) := by
      rw [neg_neg]
      change ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞
        (fun q : ℝ × M => avg (CoveredRegularSpacetime.nativePoint
          (maximalIntegralCurve Z (e (k q.2)) (q.1-s))).val) (t,x)
      exact physical
    change ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞
      ((avg ∘ move) ∘ (fun r : ℝ × M => (-r.1,r.2))) (-t,x)
    exact atAge.comp (-t,x) reverse

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
