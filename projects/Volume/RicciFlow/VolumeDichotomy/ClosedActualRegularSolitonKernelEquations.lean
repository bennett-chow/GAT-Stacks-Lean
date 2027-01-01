/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualRegularModelCoordinates
import RicciFlow.VolumeDichotomy.ClosedActualKernelSmoothnessFromModelEmbedding
import RicciFlow.VolumeDichotomy.ClosedActualSolitonKernelRatesInMetricModel

/-! # The original kernel equations on the regular fixed-metric overlap -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- Geometric regular-model coordinates supply the exact two kernel tests of
`HasRegularSolitonKernelEquations`. Joint regularity and both pointwise rates
are proved here for the original kernels and arbitrary terminal probabilities.
The sole literature input is the full closed-flow Proposition 17.1. -/
theorem actual_regular_soliton_kernel_equations_of_native_coordinates
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (bad : Set X) (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X)
    (f : C^∞⟮𝓡 4, M.M; ℝ⟯) :
    let S := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let charts := range fun i => (K i).lim
    let Y := CoveredRegularSpacetime S.flow charts n
    let J := coveredSpacetimeModel n
    let cn : Q.flow.IsHConcentrated (bamlerHn n) := by simpa only [n,dim] using conc
    let ss := P.original_strict_past_setting full cn
    let ord := ss.ordConnected_times none
    letI : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated
      (ss.hConcentrated none)
    let _pot := coveredDistinguishedPotential S ord charts n W
    ∀ (G : SmoothRiemannianMetric J Y), CoveredSpacetime.HasTimeProductMetric G →
      P.HasActualRegularModelCoordinates full cn σ K W A bad M j f G →
        HasRegularSolitonKernelEquations A bad M j f := by
  intro S n charts Y J cn ss ord pot G prod coordinates
  let : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated
    (ss.hConcentrated none)
  let Z := CoveredSpacetime.characteristic G pot
  obtain ⟨smooth,unit,field⟩ := covered_time_product_characteristic_native_data S ord
    inter_subset_left charts n (ss.hConcentrated none) W G prod
  constructor
  · intro s sband data cont bounded u t tband x regular
    obtain ⟨B0,bound⟩ := bounded
    have band : t ∈ Ioo (-2 : ℝ) (-1) := ⟨sband.1.trans tband.1,tband.2⟩
    have neg : t < 0 := band.2.trans (by norm_num)
    obtain ⟨e,B,inB,se,start,alive,orbit,φ,hd,ht,U,inU,k,hk,pull,chart,potential⟩ :=
      coordinates t band x regular
    let z (r : ℝ) := (CoveredRegularSpacetime.nativePoint
      (maximalIntegralCurve Z (e x) (r-CoveredSpacetime.clock (e x)))).val
    have orbitZ (r : ↥(Q.times ∩ Iio (0 : ℝ))) :
        z r = ⟨⟨r,r.2.2,r.2.1⟩,A.phiInv r (j x)⟩ := by
      dsimp only [z]
      rw [start]
      exact orbit r x inB
    have alive' : t-CoveredSpacetime.clock (e x) ∈ maximalIntegralCurveInterval Z (e x) := by
      simpa only [start] using alive
    have nativeN := covered_maximal_characteristic_native_germ_at_surviving_time S ord
      inter_subset_left (ss.hConcentrated none) charts n W Z smooth unit field (e x) t alive'
    change HasOriginalNativeCharacteristicAt S ord n W z t at nativeN
    have native : HasOriginalNativeCharacteristicAt S ord 4 W z t := by
      simpa only [n,dim] using nativeN
    let obs := P.originalNativeForwardObservable s data
    have actual (p : S.flow.SpaceTime) (h : (⟨s,s.2.2,s.2.1⟩ : S.times) < p.time) :
        obs p = ∫ y, data y ∂S.flow.kernel ⟨s,s.2.2,s.2.1⟩ p.time h.le p.point := by
      have before : (s : ℝ) < (p.time : ℝ) := h
      simp only [obs,originalNativeForwardObservable,dite_eq_left before]
      rfl
    have tests := P.actual_kernel_tests_smooth_from_model_embedding dim full terminal conc reg
      vanish good σ K n e x se Z smooth unit (-1) start t alive
    have joint := tests.1 ⟨s,s.2.2,s.2.1⟩ tband.1 data cont.measurable B0
      (fun y => by simpa only [Real.norm_eq_abs] using bound y) obs actual
    have nearTime : ∀ᶠ q : ℝ × M.M in 𝓝 (t,x), q.1 ∈ Ioo (s : ℝ) 0 :=
      (continuous_fst.tendsto (t,x)) (isOpen_Ioo.mem_nhds ⟨tband.1,neg⟩)
    have nearSpace : ∀ᶠ q : ℝ × M.M in 𝓝 (t,x), q.2 ∈ B :=
      (continuous_snd.tendsto (t,x)) (B.isOpen.mem_nhds inB)
    refine ⟨joint.congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [nearTime,nearSpace] with q hq hb
      let rr : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨q.1,full.ge hq.2.le,hq.2⟩
      change solitonForwardTransition A j s data q.1 q.2 = obs _
      rw [P.actual_soliton_forward_native_value A j s data rr hq.1 q.2]
      exact congrArg obs (orbit rr q.2 hb).symm
    · exact P.actual_soliton_forward_rate_on_metric_overlap full conc A M j f W s data cont
        B0 bound t neg tband.1 U ⟨x,inU⟩ z orbitZ native φ hd ht k hk pull chart potential
  · intro b bband law u a aband x regular
    have age : 0 < a := lt_trans (neg_pos.mpr (bband.2.trans (by norm_num))) aband.1
    have prior : -a < (b : ℝ) := by linarith [aband.1]
    have band : -a ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [aband.2],prior.trans bband.2⟩
    obtain ⟨e,B,inB,se,start,alive,orbit,φ,hd,ht,U,inU,k,hk,pull,chart,potential⟩ :=
      coordinates (-a) band x regular
    let z (r : ℝ) := (CoveredRegularSpacetime.nativePoint
      (maximalIntegralCurve Z (e x) (r-CoveredSpacetime.clock (e x)))).val
    have orbitZ (r : ↥(Q.times ∩ Iio (0 : ℝ))) :
        z r = ⟨⟨r,r.2.2,r.2.1⟩,A.phiInv r (j x)⟩ := by
      dsimp only [z]
      rw [start]
      exact orbit r x inB
    have alive' : -a-CoveredSpacetime.clock (e x) ∈ maximalIntegralCurveInterval Z (e x) := by
      simpa only [start] using alive
    have nativeN := covered_maximal_characteristic_native_germ_at_surviving_time S ord
      inter_subset_left (ss.hConcentrated none) charts n W Z smooth unit field (e x) (-a) alive'
    change HasOriginalNativeCharacteristicAt S ord n W z (-a) at nativeN
    have native : HasOriginalNativeCharacteristicAt S ord 4 W z (-a) := by
      simpa only [n,dim] using nativeN
    have tests := P.actual_kernel_tests_smooth_from_model_embedding dim full terminal conc reg
      vanish good σ K n e x se Z smooth unit (-1) start (-a) alive
    have joint := tests.2 ⟨b,b.2.2,b.2.1⟩ prior law
    have nearTime : ∀ᶠ q : ℝ × M.M in 𝓝 (a,x), 0 < q.1 :=
      (continuous_fst.tendsto (a,x)) (isOpen_Ioi.mem_nhds age)
    have nearSpace : ∀ᶠ q : ℝ × M.M in 𝓝 (a,x), q.2 ∈ B :=
      (continuous_snd.tendsto (a,x)) (B.isOpen.mem_nhds inB)
    rw [neg_neg] at joint
    refine ⟨joint.congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [nearTime,nearSpace] with q hq hb
      let rr : ↥(Q.times ∩ Iio (0 : ℝ)) :=
        ⟨-q.1,full.ge (neg_nonpos.mpr hq.le),neg_neg_of_pos hq⟩
      have value := P.actual_soliton_terminal_native_value full A j b rr law q.2
      change solitonTerminalAverage A j b law q.1 q.2 = _
      have endpoint := orbit rr q.2 hb
      change (CoveredRegularSpacetime.nativePoint
        (maximalIntegralCurve Z (e q.2) ((-q.1)-(-1)))).val = _ at endpoint
      rw [endpoint]
      simp only [rr,neg_neg] at value
      exact value.trans (by rfl)
    · apply P.actual_soliton_terminal_rate_on_metric_overlap dim full terminal conc reg vanish
        good A M j f W b law a age prior U ⟨x,inU⟩ z orbitZ native φ hd ht k hk
      · simpa only [neg_neg] using pull
      · exact chart
      · exact potential

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
