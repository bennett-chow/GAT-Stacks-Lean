/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCommonTimeForInnerAndOuterMeasures
import RicciFlow.VolumeDichotomy.RetainedTangentSliceTransport
import RicciFlow.VolumeDichotomy.TangentReferenceKernelDistance
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow

/-! # The interior-pole kernel and original terminal law on the same closed row -/
noncomputable section
open Set Function Filter Metric MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

private theorem native_cost_le_of_common_embeddings {X Y Z : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j)
    (μ ν : ProbabilityMeasure X) (μ' ν' : ProbabilityMeasure Y) :
    wassersteinOnePrimal μ ν ≤ wassersteinOnePrimal (μ.map i) (μ'.map j) +
      wassersteinOnePrimal μ' ν' + wassersteinOnePrimal (ν.map i) (ν'.map j) := by
  let e := CommonEmbedding.ofIsometries hi hj
  have a := wassersteinOnePrimal_triangle (μ.map e.left) (μ'.map e.right) (ν.map e.left)
  have b := wassersteinOnePrimal_triangle (μ'.map e.right) (ν'.map e.right) (ν.map e.left)
  have bound := a.trans (add_le_add le_rfl b)
  rw [wassersteinOnePrimal_map_eq _ _ e.isometry_left,
    wassersteinOnePrimal_map_eq _ _ e.isometry_right,
    wassersteinOnePrimal_comm (ν'.map e.right) (ν.map e.left)] at bound
  rw [← retained_slice_ambient_cost hi hj μ μ', ← retained_slice_ambient_cost hi hj ν ν', add_assoc]
  exact bound

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The bound is chosen at the original pole time, before the earlier time and its
retained extraction. It controls the actual native transport between the backward
kernel from each prescribed interior pole and that row's original distinguished law. -/
theorem exists_uniform_transport_bound_for_interior_pole_on_retained_rows
    (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h) {H : ℝ≥0}
    (conc : Q.flow.IsHConcentrated H) (b : ℝ) (times : ∀ o, b ∈ (P.poleRows o).times)
    (xs : ∀ o, (P.poleRows o).flow.Slice ⟨b, times o⟩)
    (points : P.comparison.PointConvergesWithin (fun o => ⟨b, times o⟩) xs ∅) :
    ∃ D : ℝ≥0, ∀ t < b, ∀ B : RetainedSliceProbabilityRows P.poleRows P.comparison t,
      ∀ᶠ n in atTop,
        let o := some (B.row n)
        let s := (⟨t, P.comparison.subset_domain o (B.live (some n))⟩ : (P.poleRows o).times)
        ∀ ht : t ≤ b, wassersteinOnePrimal
          ((P.poleRows o).flow.kernelProbability s ⟨b, times o⟩ ht (xs o))
          ((P.poleRows o).conjugate.probability s) ≤ (D : ℝ≥0∞) := by
  classical
  let top : Q.times := ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
  let p := Classical.choice (Q.nonempty_slice top)
  let : Subsingleton (Q.flow.Slice top) := pole.choose_spec
  let base : Q.times := ⟨b, times none⟩
  have last : base ≤ top := full.le (times none)
  let cost := wassersteinOnePrimal (Measure.dirac (xs none)).toProbabilityMeasure
    (Q.flow.kernelProbability base top last p)
  have finite : cost < ⊤ :=
    (Q.flow.wassersteinOnePrimal_dirac_kernelProbability_ne_top conc base top last p
      (xs none)).lt_top
  obtain ⟨d,above,_⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp finite
  refine ⟨1 + d + 1, ?_⟩
  intro t tb B
  let S (o : Option ℕ) := P.poleRows (o.map B.row)
  let C := P.comparison.reindex (Option.map B.row)
  let time (o : Option ℕ) : (S o).times := ⟨b,times (o.map B.row)⟩
  let z (o : Option ℕ) : (S o).flow.Slice (time o) := xs (o.map B.row)
  let start (o : Option ℕ) : (S o).times := ⟨t,C.subset_domain o (B.live o)⟩
  let kernel o := (S o).flow.kernelProbability (start o) (time o) tb.le (z o)
  let mass o := (S o).conjugate.probability (start o)
  let emb o := C.embedding o ⟨t,B.live o⟩
  have image o : Isometry (emb o) := C.isometry_embedding o ⟨t,B.live o⟩
  have pts : C.PointConvergesWithin time z ∅ := points.comp_strictMono B.strict
  obtain ⟨_,conv⟩ := (Correspondence.pointConvergesWithin_iff C time z ∅).mp pts
  obtain ⟨mid,tm,mb⟩ := exists_between tb
  have window : Icc t mid ⊆ (S none).times ∩ Iio (time none : ℝ) :=
    fun x hx => ⟨full.ge ((hx.2.trans mb.le).trans last),hx.2.trans_lt mb⟩
  have transfer := B.convergence.eventually_wassersteinOnePrimal_le_of_onCompacts
    ordConnected_Iic (S := fun o => (S o).times ∩ Iio (time o : ℝ)) (fun _ => inter_subset_left)
    (fun _ _ hs _ ht hst => ⟨hs,hst.trans_lt ht.2⟩) conv (mem_singleton t)
    (window (left_mem_Icc.mpr tm.le)) tm window (fun a ha _ _ => by
      obtain ⟨y⟩ := (Q.flow.kernelProbability ⟨a,ha.1⟩ base ha.2.le (xs none)).nonempty
      exact ⟨y,Q.flow.wassersteinOnePrimal_kernel_dirac_ne_top conc _ _ ha.2.le _ y⟩)
  have ref : Q.flow.kernelProbability (start none) top (tb.le.trans last) p = mass none :=
    Subtype.ext (Q.conjugate.probability_eq_kernel_of_subsingleton top p _ (tb.le.trans last)).symm
  have center : wassersteinOnePrimal (kernel none) (mass none) ≤ (d : ℝ≥0∞) := by
    rw [← ref]
    exact (wassersteinOnePrimal_two_terminal_kernels_le Q.flow (start none) base top tb.le last
      (xs none) p).trans above.le
  have old : Tendsto (fun n => wassersteinOnePrimal ((mass (some n)).map (emb (some n)))
      ((mass none).map (emb none))) atTop (𝓝 0) := B.probability
  filter_upwards [transfer.2 1 zero_lt_one, old.eventually_lt_const zero_lt_one] with n new prior
  dsimp only
  intro _
  have bound := native_cost_le_of_common_embeddings (image (some n)) (image none)
    (kernel (some n)) (mass (some n)) (kernel none) (mass none)
  have close : wassersteinOnePrimal ((kernel (some n)).map (emb (some n)))
      ((kernel none).map (emb none)) ≤ 1 :=
    new ⟨(start (some n)).2,tb⟩ ⟨B.live (some n),B.live none⟩
  change wassersteinOnePrimal (kernel (some n)) (mass (some n)) ≤ ((1 + d + 1 : ℝ≥0) : ℝ≥0∞)
  simpa only [ENNReal.coe_add, ENNReal.coe_one] using
    bound.trans (add_le_add (add_le_add close center) prior.le)

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
