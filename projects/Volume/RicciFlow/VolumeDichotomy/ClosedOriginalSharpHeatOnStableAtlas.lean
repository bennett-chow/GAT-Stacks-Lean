/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeCompactHeatBound
import RicciFlow.VolumeDichotomy.ClosedOriginalIntrinsicTestRecovery
import RicciFlow.VolumeDichotomy.ClosedFullAtlasHeatFromCompactExcess

/-! # Sharp two-pole heat bounds for intrinsic tests on the prescribed ancient atlas -/

noncomputable section
open Set Function Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open Bamler Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- All later poles see the sharp heat inequality at the same good times.
The original closed-flow regularity inputs enter the removal of the inner
cutoff on the stable full-measure atlas. -/
theorem original_sharp_heat_on_full_atlas
    (full : Q.times = Iic h) (hdim : Module.finrank ℝ E = 4) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let F := (P.originalOpenPairs none).flow
    let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
    (∀ κ : ℕ → ℕ, StrictMono κ → P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
      P.originalSelectedSmoothLocus full conc σ) →
    (∀ z ∈ P.originalSelectedSmoothLocus full conc σ, ∃ i, ∃ w : (K i).lim.Carrier,
      ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
        (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z) →
    (∀ a : Iio h, let t : Q.times := ⟨a,full.ge (mem_Iic.mpr a.2.le)⟩
      (Q.conjugate.probability t : Measure (Q.flow.Slice t))
        (⋃ j : {i // (a : ℝ) ∈ interior (K i).lim.times},
          range ((K j.val).lim.slice ⟨a, interior_subset j.property⟩)) = 1) →
    ∀ (_p : Q.flow.Slice ⟨h,full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (T : ℝ),
      s.val < T → T < h →
      let τ : Q.times := ⟨s,full.ge (mem_Iic.mpr s.2.le)⟩
      let τo : (P.originalOpenPairs none).times := ⟨s,s.2,τ.2⟩
      let V := P.originalAtlasSliceDomain σ K s 4
      let g := (SliceManifold.metric F s 4).restrictOpen V
      let e (x : V) := SliceManifold.toSlice (F := F) τo.2 x.val
      ∃ t : ℕ → Q.times, (∀ n, s.val < (t n : ℝ) ∧ (t n : ℝ) < T) ∧
        Tendsto (fun n => (t n : ℝ)) atTop (𝓝 s.val) ∧
        ∀ [SigmaCompactSpace V] (q : V) (R : ℝ≥0) (f : V → ℝ) (l : ℝ≥0) (B : ℝ),
          ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f → 0 < l → 0 ≤ B → (∀ x, |f x| ≤ B) →
          (∀ x, R ≤ riemannianEDistOf g q x → f x = 0) →
          (∀ x, Real.sqrt (normGradSqFun g f x) ≤ l) →
          ∀ n (ht : τ < t n), LipschitzWith l
            (fun a => ∫ z, e.extend f 0 z ∂Q.flow.kernel τ (t n) ht.le a) := by
  classical
  intro F conc stable covers mass p s T hs hT τ τo V g e
  obtain ⟨t,between,cv,control⟩ :=
    P.exists_good_times_for_native_compact_heat_excess full conc hpole hdim σ hσ K τo T hs hT
  let tQ (n : ℕ) : Q.times := ⟨t n,full.ge (mem_Iic.mpr ((between n).2.trans hT).le)⟩
  refine ⟨tQ,between,cv,?_⟩
  intro _ q R f l B sf hl hB bf supp grad n ht
  obtain ⟨v,slope,pos,lim,tests,small,trace⟩ := P.original_compact_recovery_of_intrinsic_ball_test
    full hdim hpole hH h17 hthree σ hσ K stable covers p s q R f l B sf hl hB bf supp grad
  let ts : Iio h := ⟨t n,(between n).2.trans hT⟩
  let to' : (P.originalOpenPairs none).times := ⟨ts,ts.2,(tQ n).2⟩
  let U := P.originalAtlasSliceDomain σ K ts 4
  let es (z : U) := SliceManifold.toSlice (F := F) to'.2 z.val
  let W : Set (Q.flow.Slice (tQ n)) :=
    ⋃ j : {i // (ts : ℝ) ∈ interior (K i).lim.times},
      range ((K j.val).lim.slice ⟨ts, interior_subset j.property⟩)
  have openImage : IsOpen (range es) := ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
    (F := F) to'.2 (by decide : 4 ≠ 0)).comp U.isOpenEmbedding').isOpen_range
  have rangeEq : range es = W := P.original_atlas_slice_range σ K to' hdim
  have mW : MeasurableSet W := (congrArg MeasurableSet rangeEq).mp openImage.measurableSet
  let : BorelSpace (SliceManifold F s 4) :=
    RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  have emb : MeasurableEmbedding e := ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
    (F := F) τo.2 (by decide : 4 ≠ 0)).comp V.isOpenEmbedding').measurableEmbedding
  let err (i : ℕ) := ∫ z, max (Real.sqrt (normGradSqFun g (v i) z) - slope i) 0
    ∂riemannianVolumeMeasure (𝓡 4) V g
  apply closedSlice_all_pole_heat_of_compact_excess Q τ (tQ n) ht e emb f
    sf.continuous.measurable B hB bf v (fun i => (tests i).1.continuous.measurable)
    (fun i => (tests i).2.2) (trace _ ht) l slope err lim small W mW (mass ts)
  intro a ha b hb r hr
  obtain ⟨j,x,hx⟩ := mem_iUnion.mp ha
  obtain ⟨k,y,hy⟩ := mem_iUnion.mp hb
  subst a; subst b
  obtain ⟨C,_,bound⟩ := control n j.val k.val (interior_subset j.property)
    (interior_subset k.property) x y 4 hdim r hr
  exact ⟨C,.of_forall fun i => bound (v i) (tests i).1 (tests i).2.1 (slope i) (pos i) ht⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
