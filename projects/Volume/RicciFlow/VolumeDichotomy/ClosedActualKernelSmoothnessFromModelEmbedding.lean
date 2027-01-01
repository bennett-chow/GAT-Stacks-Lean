/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualKernelSmoothnessAlongSurvivingFibers

/-! # Actual kernel regularity from a fixed model into the intrinsic spacetime -/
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

/-- The fixed metric model may use its literal four-dimensional model while
covered spacetime retains its intrinsic dimension index. Smoothness comes from
the actual maximal flow and the original kernel in a selected endpoint chart. -/
theorem actual_kernel_tests_smooth_from_model_embedding
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (n : ℕ)
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] :
    let S := P.originalOpenPairs none
    let charts : Set S.flow.RegularChart := range fun i => (K i).lim
    let X := CoveredRegularSpacetime S.flow charts n
    let J := coveredSpacetimeModel n
    let c := IsHConcentrated.restrict Q.flow conc inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    ∀ (e : M → X) (x : M) (_ : ContMDiffAt (𝓡 m) J ∞ e x)
      (Z : (z : X) → TangentSpace J z)
      (_ : ContMDiff J J.tangent ∞ (fun z => (⟨z,Z z⟩ : TangentBundle J X)))
      (_ : ∀ z, mvfderiv J CoveredSpacetime.clock z (Z z) = 1)
      (s : ℝ) (_ : CoveredSpacetime.clock (e x) = s)
      (t : ℝ) (_ : t-s ∈ maximalIntegralCurveInterval Z (e x)),
      let move (q : ℝ × M) := (CoveredRegularSpacetime.nativePoint
        (maximalIntegralCurve Z (e q.2) (q.1-s))).val
      (∀ (b : S.times) (_ : (b : ℝ) < t) (v : S.flow.Slice b → ℝ) (_ : Measurable v)
        (B : ℝ) (_ : ∀ z, ‖v z‖ ≤ B) (u : S.flow.SpaceTime → ℝ),
        (∀ (w : S.flow.SpaceTime) (h : b < w.time), u w = ∫ y, v y ∂S.flow.kernel b w.time h.le
          w.point) → ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ (u ∘ move) (t,x)) ∧
      ∀ (b : S.times) (_ : t < b) (law : ProbabilityMeasure (S.flow.Slice b)),
        ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ (fun q : ℝ × M =>
          ∫ y, S.flow.regularPartHeatKernel ⟨b,y⟩ (move (-q.1,q.2)) ∂law.toMeasure) (-t,x) := by
  intro S charts X J c e x se Z smooth unit s start t alive move
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let z := maximalIntegralCurve Z (e x) (t-s)
  obtain ⟨_,⟨i,rfl⟩,hn,p,hit⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  have time : (p.1 : ℝ) = t := by
    rw [← (K i).lim.clock_toCoveredRegularSpacetime
      (show (K i).lim ∈ charts from mem_range_self i) hn p,hit]
    change CoveredSpacetime.clock (maximalIntegralCurve Z (e x) (t-s)) = t
    rw [maximal_characteristic_physical_clock Z smooth _ (CoveredRegularSpacetime.contMDiff_clock c)
      unit _ alive,start]
    ring
  have ht : (p.1 : ℝ) ∈ interior (K i).lim.times := interior_mono (fun _ h => h.1) p.1.property
  let lift (q : ℝ × M) := (e q.2,q.1-s)
  have regular : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 m)) (J.prod 𝓘(ℝ)) ∞ lift (t,x) :=
    (se.comp (t,x) contMDiffAt_snd).prodMk (contMDiffAt_fst.sub contMDiffAt_const)
  have joint := TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp) smooth
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain (smooth.of_le (by simp))
  have path : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 m)) J ∞
      (fun q : ℝ × M => maximalIntegralCurve Z (e q.2) (q.1-s)) (t,x) :=
    (joint.contMDiffAt (op.mem_nhds alive)).comp (t,x) regular
  have transport (u : S.flow.SpaceTime → ℝ)
      (obs : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 (K i).lim.dim)) 𝓘(ℝ) ∞
        (pullFun (K i).lim id u) ((p.1 : ℝ),p.2)) :
      ContMDiffAt ((𝓘(ℝ)).prod (𝓡 m)) 𝓘(ℝ) ∞ (u ∘ move) (t,x) := by
    have nativeObs := covered_native_observable_contMDiffAt S.flow c u (K i).lim
      (A := charts) (mem_range_self i) hn p obs
    rw [hit] at nativeObs
    have composed := nativeObs.comp (t,x) path
    exact composed
  constructor
  · intro b prior v meas B bound u values
    obtain ⟨_,_,_,_,_,joint⟩ := original_bounded_kernel_germ_on_prescribed_native_chart
      S.flow (K i).lim b v meas B bound u values ht (time.symm ▸ prior)
    exact transport u (joint p.2)
  · intro b prior law
    obtain ⟨_,_,_,_,joint⟩ := P.original_later_probability_germ_on_prescribed_native_chart
      dim full terminal conc reg vanish good b law (K i).lim p.1 ht (time.symm ▸ prior)
    let avg (w : S.flow.SpaceTime) := ∫ y, S.flow.regularPartHeatKernel ⟨b,y⟩ w ∂law.toMeasure
    have physical := transport avg (joint p.2)
    have reverse : ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞
        (fun q : ℝ × M => (-q.1,q.2)) (-t,x) := contMDiffAt_fst.neg.prodMk contMDiffAt_snd
    have atAge : - -t = t := neg_neg t
    have composed := (atAge.symm ▸ physical).comp (-t,x) reverse
    exact composed

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
