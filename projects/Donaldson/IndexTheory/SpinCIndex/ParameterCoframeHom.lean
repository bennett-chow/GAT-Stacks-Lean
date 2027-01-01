import IndexTheory.SpinCIndex.CoframeHomSection

/-! # Hom sections of the same parameter-dependent coframe

The parameter is kept separate from the output base point. Joint evaluation
regularity gives the exact hom-section regularity consumed by the existing
parameter-dependent heat recursion; no pointwise-to-joint inference is used.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℝ (V y)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} {D : Set (P × M)}

/-- Joint inverse-frame evaluation gives the SAME inverse as a hom section
over the output projection, on the exact parameter/output domain. -/
theorem contMDiffOn_parameterInverseCoframe_hom_of_map
    (q : P → ∀ y, V y ≃L[ℝ] F)
    (hq : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) n
      (fun z : P × (M × F) => (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace F V))
      {z | (z.1, z.2.1) ∈ D}) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun z : P × M => (⟨z.2, (q z.1 z.2).symm.toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun y => F →L[ℝ] V y))) D := by
  intro z hz
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  apply contMDiffWithinAt_clm_of_pointwise
  intro v
  have hcol : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun w : P × M => (⟨w.2, (q w.1 w.2).symm v⟩ : TotalSpace F V)) D :=
    hq.comp (contMDiffOn_fst.prodMk (contMDiffOn_snd.prodMk contMDiffOn_const))
      (fun _ hw => hw)
  have h := (contMDiffWithinAt_totalSpace.mp (hcol z hz)).2
  let e := trivializationAt F V z.2
  have he : z.2 ∈ e.baseSet := mem_baseSet_trivializationAt F V z.2
  have hEq (w : P × M) (hw : w.2 ∈ e.baseSet) :
      ContinuousLinearMap.inCoordinates F (Trivial M F) F V z.2 w.2 z.2 w.2
        (q w.1 w.2).symm.toContinuousLinearMap v =
      (e (⟨w.2, (q w.1 w.2).symm v⟩ : TotalSpace F V)).2 := by
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    change (e.continuousLinearMapAt ℝ w.2)
      ((q w.1 w.2).symm ((Bundle.Trivial.trivialization M F).symmL ℝ w.2 v)) = _
    rw [Bundle.Trivial.symmL_trivialization, ContinuousLinearMap.id_apply]
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hw _
  apply h.congr_of_eventuallyEq _ (hEq z he)
  have hbase : ∀ᶠ w in 𝓝[D] z, w.2 ∈ e.baseSet :=
    continuous_snd.continuousWithinAt (e.open_baseSet.mem_nhds he)
  filter_upwards [hbase] with w hw
  exact hEq w hw

/-- Joint forward-frame evaluation gives the SAME forward hom section.
The parameter and output point are both retained in its actual domain. -/
theorem contMDiffOn_parameterCoframe_hom_of_map
    (q : P → ∀ y, V y ≃L[ℝ] F)
    (hq : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) n
      (fun z : P × TotalSpace F V => (z.2.proj, q z.1 z.2.proj z.2.snd))
      {z | (z.1, z.2.proj) ∈ D}) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun z : P × M => (⟨z.2, (q z.1 z.2).toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] F))) D := by
  intro z hz
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  apply contMDiffWithinAt_clm_of_pointwise
  intro v
  let e := trivializationAt F V z.2
  have he : z.2 ∈ e.baseSet := mem_baseSet_trivializationAt F V z.2
  let σ (y : M) := e.symmL ℝ y v
  have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) n (T% σ) z.2 := by
    rw [contMDiffAt_section]
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy]
    exact e.continuousLinearMapAt_symmL hy v
  have hσp : ContMDiffWithinAt (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun w : P × M => (⟨w.2, σ w.2⟩ : TotalSpace F V)) D z :=
    hσ.comp_contMDiffWithinAt z contMDiffWithinAt_snd
  have hpair : ContMDiffWithinAt (IP.prod I) (IP.prod (I.prod 𝓘(ℝ, F))) n
      (fun w : P × M => (w.1, (⟨w.2, σ w.2⟩ : TotalSpace F V))) D z :=
    contMDiffWithinAt_fst.prodMk hσp
  have h := (hq (z.1, (⟨z.2, σ z.2⟩ : TotalSpace F V)) hz).comp z hpair
    (fun _ hw => hw)
  change ContMDiffWithinAt (IP.prod I) 𝓘(ℝ, F) n
    (fun w : P × M => (Bundle.Trivial.trivialization M F).continuousLinearMapAt ℝ w.2
      (q w.1 w.2 (e.symmL ℝ w.2 v))) D z
  simpa only [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply,
    Function.comp_def, σ] using h.snd

end IndexTheory.SpinCIndex
