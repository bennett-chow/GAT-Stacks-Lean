import IndexTheory.SpinCIndex.Applications.DeterminantAngularSmooth4

/-! The entire original open unitary bundle chart, its actual smooth inverse trivialization, fiber norm and cutoff, and constant-one unit section. No chart is replaced by an abstract equivalence or a single fiber. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantLocalChart4
open IndexTheory.Index.Spin4 DeterminantTotalSpaceGeometry4 DeterminantGlobalAngular4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i,rfl⟩⟩

/-- The entire original open chart base, with no smaller parameter domain chosen. -/
def chartBase (i : ι) : TopologicalSpace.Opens M := ⟨C.baseSet i,C.isOpen_baseSet i⟩

/-- The actual inverse original bundle trivialization on the whole product chart. -/
def chartEmbedding (i : ι) (p : chartBase C i × ℂ) : C.determinantCore.TotalSpace :=
  (C.determinantCore.localTriv i).toOpenPartialHomeomorph.symm (p.1.val,p.2)

theorem chartEmbedding_proj (i : ι) (p : chartBase C i × ℂ) :
    (chartEmbedding C i p).proj = p.1.val :=
  (C.determinantCore.localTriv i).proj_symm_apply (by rw [Trivialization.mem_target]; exact p.1.property)

theorem chartEmbedding_localTriv (i : ι) (p : chartBase C i × ℂ) :
    C.determinantCore.localTriv i (chartEmbedding C i p) = (p.1.val,p.2) :=
  (C.determinantCore.localTriv i).right_inv (by rw [Trivialization.mem_target]; exact p.1.property)

theorem chartEmbedding_contMDiff (i : ι) :
    ContMDiff (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞ (chartEmbedding C i) := by
  intro p
  have h : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun q : chartBase C i × ℂ => (q.1.val,q.2)) p :=
    (contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd
  exact ((C.determinantCore.localTriv i).contMDiffOn_symm.contMDiffAt
    ((C.determinantCore.localTriv i).open_target.mem_nhds (by rw [Trivialization.mem_target]; exact p.1.property))).comp p h

theorem chartEmbedding_norm (i : ι) (p : chartBase C i × ℂ) :
    ‖(chartEmbedding C i p).snd‖ = ‖p.2‖ := by
  have h := localTriv_norm_sq C i (chartEmbedding C i p)
  rw [chartEmbedding_localTriv] at h
  change ‖p.2‖ ^ 2 = ‖(chartEmbedding C i p).snd‖ ^ 2 at h
  nlinarith [norm_nonneg p.2,norm_nonneg (chartEmbedding C i p).snd]

theorem chartEmbedding_cutoff (i : ι) (p : chartBase C i × ℂ) :
    fiberCutoff C (chartEmbedding C i p) = normSquareCutoff (‖p.2‖ ^ 2) := by
  change normSquareCutoff (‖(chartEmbedding C i p).snd‖ ^ 2) = _
  rw [chartEmbedding_norm]

/-- The constant-one section in the actual original unitary trivialization. -/
def unitSection (i : ι) (x : chartBase C i) : puncturedTotalSpace C :=
  ⟨chartEmbedding C i (x,1), by
    change (chartEmbedding C i (x,1)).snd ≠ 0
    apply norm_pos_iff.mp
    rw [chartEmbedding_norm]
    norm_num⟩

theorem unitSection_contMDiff (i : ι) :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (unitSection C i) := by
  intro x
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  exact ((chartEmbedding_contMDiff C i).comp
    (contMDiff_id.prodMk contMDiff_const)).contMDiffAt

end IndexTheory.SpinCIndex.DeterminantLocalChart4
