import SpinCIndex.evidence.ProDenseEvaluationContinuityConsumer
import IndexTheory.Index.HermitianSectionLocalL2

/-! Continuous sections from dense smooth representatives and uniformly
bounded evaluations, in the original unitary bundle topology. -/

noncomputable section
open Bundle Set
open IndexTheory.Index HermitianSectionL2
open scoped Topology
namespace IndexTheory.SpinCIndex.ProUnitaryEvaluationContinuityConsumer

/-- Original unitary chart norms turn the uniform evaluation bound into
continuity of every completed section in the original total-space topology. -/
theorem continuous_section_of_dense_evaluation
    {M S W F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℂ F V] [UnitaryAtlas F V]
    (lift : S → W) (hd : DenseRange lift) (ev : ∀ x, W →L[ℂ] V x)
    (A : ℝ) (hev : ∀ x, ‖ev x‖ ≤ A)
    (hs : ∀ s, Continuous (fun x => TotalSpace.mk' F x (ev x (lift s))))
    (w : W) : Continuous (fun x => TotalSpace.mk' F x (ev x w)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  apply (FiberBundle.continuousAt_section F x₀).mpr
  let e := trivializationAt F V x₀
  have heq (v : W) (x : M) (hx : x ∈ e.baseSet) :
      e.linearMapAt ℂ x (ev x v) = (e ⟨x, ev x v⟩).2 := by
    rw [Trivialization.linearMapAt_apply, ite_eq_left hx]
  have hc : ContinuousOn (fun x => e.linearMapAt ℂ x (ev x w)) e.baseSet := by
    apply ProDenseEvaluationContinuityConsumer.continuousOn_of_dense_evaluation
      lift hd (fun v x => e.linearMapAt ℂ x (ev x v)) e.baseSet A
    · intro u v x hx
      rw [← map_sub, ← map_sub, Trivialization.linearMapAt_apply, ite_eq_left hx]
      rw [HermitianSectionLocalL2.norm_trivializationAt x₀ x hx]
      exact (ev x).le_of_opNorm_le (hev x) (u - v)
    · intro s
      have h := (e.continuousOn.comp (hs s).continuousOn
        (fun x hx => e.mem_source.mpr hx)).snd
      apply h.congr
      intro x hx
      exact heq (lift s) x hx
  have hn := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀)
  apply (hc.continuousAt hn).congr_of_eventuallyEq
  filter_upwards [hn] with x hx
  exact (heq w x hx).symm

#check @continuous_section_of_dense_evaluation
#print axioms continuous_section_of_dense_evaluation

end IndexTheory.SpinCIndex.ProUnitaryEvaluationContinuityConsumer
