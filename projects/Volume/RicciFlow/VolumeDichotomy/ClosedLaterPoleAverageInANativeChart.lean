/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedEveryConjugateLawFromOrdinaryChartDensities
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelJointMeasurability
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # The actual average over later poles solves the native conjugate heat equation -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf

/-- On a native chart prior to the prescribed terminal slice, the continuous actual
kernel average is the classical conjugate density at every point and time.
The terminal probability may charge any subset of the later slice. -/
theorem continuous_later_pole_average_is_classical_in_native_chart
    {I : Set ℝ} (F : MetricFlow.{u} I) (ord : I.OrdConnected)
    (past : ∀ t ∈ I, ∃ s ∈ I, s < t) (φ : F.RegularChart) (b : I)
    (m : ProbabilityMeasure (F.Slice b)) {J : Set ℝ} (oJ : J.OrdConnected)
    (future : ∀ t ∈ J, ∃ r ∈ J, t < r) (sub : J ⊆ φ.openTimes)
    (prior : J ⊆ Iio (b : ℝ)) (v : ℝ → φ.Carrier → ℝ)
    (value : ∀ (t : J) y, v t y = ∫ p, F.regularPartHeatKernel ⟨b, p⟩
      (φ.toSpaceTime (y, ⟨t, (sub t.2).1⟩)) ∂(m : Measure (F.Slice b)))
    (cont : ∀ t : J, Continuous (v t)) :
    ∀ (c d : J), c ≤ d → IsConjugateHeatOn φ.metric c d v := by
  let inclusion : J ⊆ φ.times := fun _ ht => (sub ht).1
  let L := I ∩ Iic (b : ℝ)
  let toI : L ⊆ I := inter_subset_left
  let toL : J ⊆ L := fun t ht =>
    ⟨φ.times_subset (inclusion ht),mem_Iic.mpr (show t < b from prior ht).le⟩
  let B := F.restrict toI
  let e : L := ⟨b,b.2,mem_Iic.mpr (le_refl (b : ℝ))⟩
  let law := B.conjugateHeatFlowOfTerminal e (fun t => t.2.2) m
  let μ := law.restrict B toL
  obtain ⟨w,positive,rows,pde⟩ := φ.conjugate J inclusion oJ future μ
  intro c d cd
  apply (pde c c.2 d d.2 cd).congr
  intro q hq
  let t : J := ⟨q,oJ.out c.2 d.2 hq⟩
  let s : L := ⟨q,toL t.2⟩
  let j := φ.slice ⟨q,inclusion t.2⟩
  let ν := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric q)
  let : BorelSpace φ.Carrier := borelSpace_borelOf _
  let : SigmaFinite ν := riemannianVolumeMeasure_sigmaFinite (φ.metric q)
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (φ.metric q)
  let k (p : F.Slice b) (y : φ.Carrier) :=
    F.regularPartHeatKernel ⟨b, p⟩ (φ.toSpaceTime (y,⟨q,inclusion t.2⟩))
  have left (r : I) := isLeftAccumulationTime_of_leftOpen ord past r.2
  have joint : Measurable (uncurry k) := measurable_original_two_point_heat_kernel F ord past
    (fun z : F.Slice b × φ.Carrier => ⟨b,z.1⟩)
    (fun z => φ.toSpaceTime (z.2,⟨q,inclusion t.2⟩))
    ((F.continuous_sliceInclusion b (left b)).comp continuous_fst)
    (φ.isOpenEmbedding.continuous.comp (continuous_snd.prodMk continuous_const))
  have nonneg (p : F.Slice b) (y : φ.Carrier) : 0 ≤ k p y :=
    regularPartHeatKernel_nonneg ord past ⟨φ,(sub t.2).2,⟨(y,⟨q,inclusion t.2⟩),rfl⟩⟩ (prior t.2)
  have lt : q < b := prior t.2
  have rep := (conjugate_law_on_chart_from_ordinary_later_poles B law s e lt.le
    j (φ.measurableEmbedding_slice_of_leftAccumulation _ (left ⟨q,s.2.1⟩))
    ν k joint nonneg (fun p => comap_kernel_eq_withDensity_regularPartHeatKernel ord past
      φ ⟨b, p⟩ (sub t.2) (prior t.2))).2
  have terminal : law.probability e = m := B.conjugateHeatFlowOfTerminal_terminal e _ m
  rw [terminal] at rep
  have pos (y : φ.Carrier) : 0 ≤ v q y := by
    rw [value t y]
    exact integral_nonneg (fun p => nonneg p y)
  have fn : (fun y => ∫ p, k p y ∂(m : Measure (F.Slice b))) = v q :=
    funext fun y => (value t y).symm
  have densityEq := congrArg ν.withDensity (funext fun y =>
    congrArg ENNReal.ofReal (congrFun fn y))
  have densities := (rows q t.2).symm.trans (rep.trans densityEq)
  funext y
  have pt := ofReal_comp_eq_of_withDensity_eq (μ := ν)
    ((pde c c.2 d d.2 cd).sliceSmooth q hq).continuous (cont t) densities y
  have eq := congrArg ENNReal.toReal pt
  rwa [ENNReal.toReal_ofReal (positive q t.2 y),ENNReal.toReal_ofReal (pos y)] at eq

end RicciFlow.VolumeDichotomy
