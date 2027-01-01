/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCalibratedPhysicalSliceExhaustion
import RicciFlow.VolumeDichotomy.RetainedSourceChartCapturesMassiveBalls
import RicciFlow.VolumeDichotomy.ClosedRetainedMassAtEveryPhysicalCenter

/-! # Uniform capture on the physical source slice at each prescribed tangent scale -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
private local instance {I : Set ℝ} (A : MetricFlowPair.{u} I) (s : A.times) :
    MeasurableSpace (A.flow.Slice s) := A.flow.measurableSpace s
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

namespace ClosedNoncollapsedLimitPresentation
variable [NeZero (Module.finrank ℝ E)] {h b L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  {P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q}
  {full : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
  {budget W : ℝ} {ε : ℕ → ℝ} {poles : ℕ → N}

/-- Choose the source rows before the regular physical time and the mass threshold.
One compact chart then contains the full fixed-size neighborhoods of every massive
center. Its row sequence is an actual tail of the prescribed extraction. -/
theorem OriginalCalibratedTangentStages.capture_massive_neighborhoods_on_prescribed_rows
    (C : P.OriginalCalibratedTangentStages full hb z budget ε poles W)
    (dim : Module.finrank ℝ E = 4) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (radius : BamlerCurvatureRadiusStatement E N)
    (k : ℕ) (row : ℕ → ℕ) (hrow : StrictMono row) :
    let c := (2 : ℝ≥0)^C.exponent k
    let G := closedLimitInteriorPast Q full hb
    let R := P.subsequence (C.row k ∘ row) ((C.strict k).comp hrow).tendsto_atTop
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ s : (G.rescaledPointedPair ⟨0, by simp⟩ z c).times,
      let t := interiorRescaledPhysicalTime Q full hb z c s
      let F := closedLimitStrictPast Q full
      ∀ (good : ∀ p : F.Slice t, F.HasLocalDimension ⟨t,p⟩ 4) (intr : F.IsIntrinsicAt t),
        let D := interiorScaledSourceRealization Q full hb z c s good intr
        let old := interiorOriginalSourceRealization Q full hb z c s good intr
        let law := (closedOriginalStrictPastPair Q full).conjugate.probability t
        ∀ (x : D.model.M) (η r L : ℝ), 0 < η → 0 < r → 0 ≤ L →
          ∃ (A : RegularSliceComparison D.model.metric x (fun i => (C.stage k).metric (row i) s)
              (R.sliceKernel t) (fun B => @Measure.real _
                ((closedOriginalStrictPastPair Q full).flow.measurableSpace t) law.val
                (old.identify '' B)))
            (K : Set A.domain), IsCompact K ∧ (∃ o, A.seq = fun i => σ (i+o)) ∧
            ∀ᶠ i in atTop, ∀ y : N,
              η ≤ (R.sliceKernel t (A.seq i)).real
                (riemannianClosedBallOf ((C.stage k).metric (row (A.seq i)) s) y r) →
              riemannianClosedBallOf ((C.stage k).metric (row (A.seq i)) s) y L ⊆
                A.embed i '' K := by
  intro c G R
  obtain ⟨σ, strict, charts⟩ := C.exhaust_physical_source_on_prescribed_rows dim pole conc radius
    k row hrow
  refine ⟨σ, strict, ?_⟩
  intro s t F good intr D old law x η r L pos hr hL
  have finite (y : D.model.M) : riemannianEDistOf D.model.metric x y ≠ ⊤ := by
    rw [← D.edist_eq]
    exact edist_ne_top _ _
  have tight := exists_source_ball_with_mass_near_one law D.model.metric x old.identify
    old.identify.surjective finite pos
  exact exists_chart_capturing_all_positive_mass_neighborhoods D.model.metric x
    (D.riemannianMetricComplete.closedEBall_isCompact x) _ (R.sliceKernel t)
    (R.eventually_sliceKernel_probability_at_physical_time t t.2.le) _ tight σ
    (charts s good intr x) r L hr hL

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
