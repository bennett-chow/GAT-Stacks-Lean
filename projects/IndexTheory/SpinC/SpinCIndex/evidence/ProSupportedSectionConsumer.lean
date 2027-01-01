import SpinCIndex.evidence.FamilyEngineProbe

/-! Smooth extension controlled by the same actual cutoff. -/

noncomputable section
namespace IndexTheory.SpinCIndex.ProSupportedSectionConsumer
open Bundle Filter Set
open scoped Manifold ContDiff Topology
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℝ (V y)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} {D : Set (P × M)}

/-- Local smoothness extends globally if an actual cutoff controls the
section's zero set and its topological support lies in the smooth domain.
The scalar multiplier of the section itself need only be smooth locally. -/
theorem contMDiff_parameter_section_of_cutoff_control
    (χ : P × M → ℝ) (σ : ∀ z : P × M, V z.2)
    (hD : IsOpen D)
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun w : P × M => (⟨w.2, σ w⟩ : TotalSpace F V)) D)
    (hsupport : tsupport χ ⊆ D)
    (hzero : ∀ w, χ w = 0 → σ w = 0) :
    ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun w : P × M => (⟨w.2, σ w⟩ : TotalSpace F V)) := by
  apply contMDiff_of_contMDiffOn_union_of_isOpen hσ ?_ ?_ hD
    (isOpen_compl_iff.mpr (isClosed_tsupport χ))
  · have hz : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, F)) n
        (fun w : P × M => (⟨w.2, (0 : V w.2)⟩ : TotalSpace F V)) :=
      (contMDiff_zeroSection ℝ V).comp contMDiff_snd
    apply hz.contMDiffOn.congr
    intro w hw
    simp only [hzero w (image_eq_zero_of_notMem_tsupport hw)]
  · exact Set.compl_subset_iff_union.mp (Set.compl_subset_compl.mpr hsupport)

#check @contMDiff_parameter_section_of_cutoff_control
#print axioms contMDiff_parameter_section_of_cutoff_control

end IndexTheory.SpinCIndex.ProSupportedSectionConsumer
