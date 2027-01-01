import Continuation.SpinCCompatibility.Donor.SectionCoordinates
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Continuity of completed sections from a dense image and uniform original-fiber bounds. -/
noncomputable section
open Bundle Filter Set
open scoped Topology
namespace IndexTheory.Index.DenseEvaluationContinuity
open HermitianSectionL2

variable {M S G F : Type*} [TopologicalSpace M]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [UnitaryAtlas F V]

/-- Uniformly bounded fiber evaluations preserve section continuity under completion
of a dense image. The original unitary bundle charts and topology are retained. -/
theorem continuous_of_dense_evaluation
    (lift : S → G) (hd : DenseRange lift) (ev : ∀ x, G →L[ℂ] V x)
    (A : ℝ) (hev : ∀ x w, ‖ev x w‖ ≤ A * ‖w‖)
    (hlift : ∀ s, Continuous (fun x => TotalSpace.mk' F x (ev x (lift s))))
    (w : G) : Continuous (fun x => TotalSpace.mk' F x (ev x w)) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd w)
  choose s hs using hu
  have herror : Tendsto (fun n => A * ‖w - u n‖) atTop (𝓝 (A * ‖w - w‖)) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub ht).norm
  have hzero : Tendsto (fun n => A * ‖w - u n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using herror
  rw [continuous_iff_continuousAt]
  intro x₀
  apply (FiberBundle.continuousAt_section F x₀).mpr
  let e := trivializationAt F V x₀
  let fn (n : ℕ) (x : M) : F := (e ⟨x, ev x (u n)⟩).2
  let f (x : M) : F := (e ⟨x, ev x w⟩).2
  have hfn (n : ℕ) : ContinuousOn (fn n) e.baseSet := by
    have hc : Continuous (fun x => TotalSpace.mk' F x (ev x (u n))) := by
      rw [← hs n]
      exact hlift (s n)
    exact (e.continuousOn.comp hc.continuousOn (fun x hx => e.mem_source.mpr hx)).snd
  have hdifference (n : ℕ) (x : M) (hx : x ∈ e.baseSet) :
      dist (f x) (fn n x) ≤ A * ‖w - u n‖ := by
    let T := e.continuousLinearEquivAt ℂ x hx
    have he : f x - fn n x = T (ev x (w - u n)) := by
      rw [map_sub, map_sub]
      rfl
    rw [dist_eq_norm, he]
    have hn : ‖T (ev x (w - u n))‖ = ‖ev x (w - u n)‖ :=
      HermitianSectionLocalL2.norm_trivializationAt x₀ x hx _
    exact hn.le.trans (hev x _)
  have huniform : TendstoUniformlyOn fn f atTop e.baseSet := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn x hx
    exact (hdifference n x hx).trans_lt hn
  have hc : ContinuousOn f e.baseSet :=
    huniform.continuousOn (Eventually.of_forall hfn).frequently
  exact hc.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀))

end IndexTheory.Index.DenseEvaluationContinuity
