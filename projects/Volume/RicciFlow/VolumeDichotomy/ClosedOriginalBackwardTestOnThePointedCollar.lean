/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelKernelData
import RicciFlow.VolumeDichotomy.ClosedSmoothOriginalProbabilityAcrossModelDefect
import RicciFlow.VolumeDichotomy.ClosedModelTimeRestrictionAtActualHeatConsumers
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonHeatChartTests

/-! # The actual backward kernel test on the pointed physical collar -/

noncomputable section
open Set Filter Function Topology MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact borelOf

private local instance {Y : Type*} [TopologicalSpace Y] (U : TopologicalSpace.Opens Y) :
    MeasurableSpace U := borel U


namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- For every terminal probability the native differential equation outside the
defect gives a classical conjugate solution on the physical closed slab and
the measure identity on every slice, including both endpoints. -/
theorem original_backward_test_on_pointed_soliton_collar
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (bad : Set X) (closed : IsClosed bad) (tubes : HasCubicCoordinateTubeBound o bad)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (hj : IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    (pot : X → ℝ) (smooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (pot ∘ j))
    (sol : gradientRicciSoliton M.metric ⟨pot ∘ j,smooth⟩ 1) :
    let S := P.originalOpenPairs none
    let T := Q.times ∩ Iio (0 : ℝ)
    let F := tangentNegativeFlow Q
    let patch := LocalSoliton.pointedLocalSolitonChart M j pot smooth
    letI : SigmaCompactSpace patch.U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (isSigmaCompact_of_isOpen (𝓡 4) patch.U.isOpen)
    let K := Ioo (-2 : ℝ) (-1) ∩ Metric.ball (-1 : ℝ) patch.δ
    let time (t : K) : T := ⟨t,full.ge (mem_Iic.mpr (t.2.1.2.trans (by norm_num)).le),
      t.2.1.2.trans (by norm_num)⟩
    let g := M.metric
    (∀ t : S.times, A.phiInv ⟨t,t.2.2,t.2.1⟩ ⁻¹' (range
      (SliceManifold.toSlice (F := S.flow) (n := 4) t.2))ᶜ = bad) →
    ∀ (c d e : K), c ≤ d → ∀ de : d < e, ∀ m : ProbabilityMeasure (F.Slice (time e)),
      let B := Ioo ((-(e : ℝ)-d)/2) 2
      let raw := solitonTerminalAverage A j (time e) m
      (∀ a ∈ B, ∀ x, j x ∉ bad →
        ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (uncurry raw) (a,x) ∧
        HasDerivAt (fun r => raw r x) (a⁻¹ * (laplacian (LeviCivita g) g (raw a) x +
          g.inner x (gradientFun g (raw a) x) (gradientFun g (pot ∘ j) x) -
          metricScalarAt g x * raw a x)) a) →
      ∃ w : ℝ → patch.U → ℝ, IsConjugateHeatOn patch.metric c d w ∧
        ∀ (t : K) (ht : (t : ℝ) ∈ Icc (c : ℝ) d), (∀ y, 0 ≤ w t y) ∧
          (m.toMeasure.bind (F.kernel (time t) (time e) (ht.2.trans de.le))).comap
              (fun y : patch.U => A.phiInv (time t) (j (patch.flow t y))) =
            (riemannianVolumeMeasure (𝓡 4) patch.U (patch.metric t)).withDensity
              (fun y => ENNReal.ofReal (w t y)) := by
  intro S T F patch K time g defect c d e cd de m B raw regular
  let : SigmaCompactSpace patch.U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen (𝓡 4) patch.U.isOpen)
  let : BorelSpace M.M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  let u : S.times := ⟨e,(time e).2.2,(time e).2.1⟩
  have strict : (d : ℝ) < e := de
  have positive (a : ℝ) (ha : a ∈ B) : 0 < a := by
    have b := ha.1
    have en := (time e).2.2
    change (e : ℝ) < 0 at en
    change (-(e : ℝ)-d)/2 < a at b
    linarith
  let s (a : B) : S.times :=
    ⟨-a,(P.originalOpenPairs_times full none).ge (neg_lt_zero.mpr (positive a a.2))⟩
  let q (a : B) : T := ⟨s a,(s a).2.2,(s a).2.1⟩
  have margin (a : B) : ((e : ℝ)-d)/2 ≤ (u : ℝ)-s a := by
    change _ ≤ (e : ℝ) - -(a : ℝ)
    have h : (-(e : ℝ)-d)/2 < a := a.2.1
    linarith
  have values (a : B) (y : M.M) : raw a y = ∫ p, S.flow.regularPartHeatKernel ⟨u,p⟩
      ⟨s a,A.phiInv (q a) (j y)⟩ ∂m.toMeasure := by
    have ha : -(a : ℝ) ∈ Q.times ∩ Iio (0 : ℝ) := (q a).2
    simp only [raw,solitonTerminalAverage,dite_eq_left ha]
    apply integral_congr_ae
    exact .of_forall fun p => P.original_comparison_kernel_on_negative_model_clock full
      ⟨time e,p⟩ ⟨q a,A.phiInv (q a) (j y)⟩
  obtain ⟨v,all⟩ := P.original_smooth_terminal_density_at_all_model_ages dim full terminal conc
    reg vanish good A o bad closed tubes M j hj distances ⟨pot ∘ j,smooth⟩
    (J := B) isOpen_Ioo positive (fun a => defect (s a)) u m (((e : ℝ)-d)/2)
    (half_pos (sub_pos.mpr strict)) margin raw values regular
  have ages (t : ℝ) (ht : t ∈ Icc (c : ℝ) d) : -t ∈ B := by
    change (-(e : ℝ)-d)/2 < -t ∧ -t < 2
    constructor <;> linarith only [strict,ht.1,ht.2,c.2.1.1]
  have collar : Icc (c : ℝ) d ⊆ Metric.ball (-1 : ℝ) patch.δ := by
    intro t ht
    have hc := c.2.2
    have hd := d.2.2
    rw [Real.ball_eq_Ioo] at hc hd ⊢
    exact ⟨hc.1.trans_le ht.1,ht.2.trans_lt hd.2⟩
  refine ⟨fun t y => v (-t) (patch.flow t y),patch.backward_density_on_slab sol v B isOpen_Ioo
    (fun z hz => ((all ⟨z.1,hz.1⟩).2.1 z.2).2.1.contMDiffWithinAt)
    (fun a ha y => ((all ⟨a,ha⟩).2.1 y).2.2) c d ages collar,?_⟩
  intro t ht
  let a : B := ⟨-t,ages t ht⟩
  have st : s a < u := by
    change - -(t : ℝ) < e
    simpa only [neg_neg] using (show (t : ℝ) < e from ht.2.trans_lt strict)
  refine ⟨fun y => ((all a).2.1 (patch.flow t y)).1,?_⟩
  have emb := (soliton_age_scaled_metric_chart A (time t) M j hj distances).1
  refine patch.comap_original_slice_density (t := (t : ℝ)) t.2.2
    (m.toMeasure.bind (F.kernel (time t) (time e) (ht.2.trans de.le)))
    (j := fun y : M.M => A.phiInv (time t) (j y)) emb.measurableEmbedding
    (fun y => ENNReal.ofReal (v (-(t : ℝ)) y)) ?_
  let law (r : Iic (time e)) : Measure M.M :=
    (m.toMeasure.bind (F.kernel r.val (time e) r.property)).comap
      (fun y => A.phiInv r.val (j y))
  have before : q a ≤ time e := by
    change -(a : ℝ) ≤ (e : ℝ)
    exact st.le
  have same : (⟨q a,before⟩ : Iic (time e)) = ⟨time t,ht.2.trans de.le⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    change - -(t : ℝ) = (t : ℝ)
    exact neg_neg _
  have mass : law ⟨q a,before⟩ =
      (riemannianVolumeMeasure (𝓡 4) M.M
        (scaleMetric (a : ℝ) (positive a a.2) g)).withDensity
          (fun y => ENNReal.ofReal (v a y)) := (all a).2.2 st
  exact (congrArg law same).symm.trans mass

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
