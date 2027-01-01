import Continuation.SpinCCompatibility.CoframeSmooth

/-! Joint regularity and exact metric norms of the original moving coframe coordinates. -/
noncomputable section
open Bundle Set Filter IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The actual inverse coframe is smooth jointly in basepoint and model vector. -/
theorem contMDiffOn_metricCoframe_symm_joint (a : M) :
    ContMDiffOn (I.prod 𝓘(ℝ, E4)) I.tangent ∞
      (fun p : M × E4 => (⟨p.1,
        ((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2⟩ :
        TangentBundle I M)) ((c.cover a : Set M) ×ˢ Set.univ) := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_fst, ?_⟩
  let e := trivializationAt E4 (TangentSpace I) p.1
  have hi (i : Fin 4) : ContMDiffAt I 𝓘(ℝ, E4) ∞
      (fun x => (e ⟨x, c.frameColumn a i x⟩).2) p.1 :=
    (contMDiffAt_section p.1).mp
      ((c.contMDiffOn_frameColumn a i).contMDiffAt ((c.cover a).isOpen.mem_nhds hp.1))
  have hc (i : Fin 4) : ContMDiffAt (I.prod 𝓘(ℝ, E4)) 𝓘(ℝ, ℝ) ∞
      (fun q : M × E4 => q.2 i) p := by
    have h : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ (fun u : E4 => u i) :=
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) (𝕜 := ℝ) i).contMDiff
    exact h.contMDiffAt.comp p contMDiffAt_snd
  have hsum : ContMDiffAt (I.prod 𝓘(ℝ, E4)) 𝓘(ℝ, E4) ∞
      (fun q : M × E4 => ∑ i, q.2 i • (e ⟨q.1, c.frameColumn a i q.1⟩).2) p :=
    ContMDiffAt.sum fun i _ => (hc i).smul ((hi i).comp p contMDiffAt_fst)
  apply hsum.congr_of_eventuallyEq
  have he : ∀ᶠ q : M × E4 in 𝓝 p, q.1 ∈ e.baseSet :=
    continuous_fst.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E4 (TangentSpace I) p.1))
  have ha : ∀ᶠ q : M × E4 in 𝓝 p, q.1 ∈ c.cover a :=
    continuous_fst.continuousAt.preimage_mem_nhds ((c.cover a).isOpen.mem_nhds hp.1)
  filter_upwards [he, ha] with q hq hqa
  change (e ⟨q.1, ((metricCoframe c a q.1).toContinuousLinearEquiv s.metric).symm q.2⟩).2 = _
  rw [metricCoframe_symm_sum c a q.1 hqa]
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, e.continuousLinearMapAt_apply_of_mem ℝ hq]

/-- The actual moving coframe is smooth jointly on the original tangent bundle chart. -/
theorem contMDiffOn_metricCoframe_joint (a : M) :
    ContMDiffOn I.tangent 𝓘(ℝ, E4) ∞
      (fun p : TangentBundle I M => metricCoframe c a p.proj p.2)
      {p | p.proj ∈ c.cover a} := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  have hi (i : Fin 4) : ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞
      (fun p : TangentBundle I M => s.metric.inner p.proj (c.frameColumn a i p.proj) p.2)
      {p | p.proj ∈ c.cover a} := by
    have hf := (c.contMDiffOn_frameColumn a i).comp
      (contMDiff_proj (F := E4) (TangentSpace I)).contMDiffOn (fun _ h => h)
    exact hf.inner_bundle contMDiffOn_id
  have hpi : ContMDiffOn I.tangent 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun p : TangentBundle I M => fun i =>
        s.metric.inner p.proj (c.frameColumn a i p.proj) p.2)
      {p | p.proj ∈ c.cover a} := contMDiffOn_pi_module_iff.mpr hi
  have hto : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, E4) ∞ (WithLp.toLp 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.contMDiff
  apply (hto.comp_contMDiffOn hpi).congr
  intro p hp
  ext i
  exact metricCoframe_coordinate c a p.proj hp p.2 i

/-- The original coframe inverse preserves exactly the norm of the original metric. -/
theorem norm_metricCoframe_symm (a x : M) (v : E4) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ‖((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v‖ = ‖v‖ := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  exact (metricCoframe c a x).symm.norm_map v

end Smoothability.SpinSpinCCompatibility
