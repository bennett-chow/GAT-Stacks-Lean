import Continuation.DeterminantCurvature.Reference.PartitionForms
import Continuation.DeterminantCurvature.Reference.CotangentCalculus

/-! Selected original donor slice. Fixed provenance and serial order: provenance.json.
No compiler acceptance is claimed by this extraction. -/

namespace IndexTheory.Index.Spin4.DeterminantConnection4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

variable [IsManifold I ∞ M]

theorem contMDiffAt_logForm_apply (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => logForm C i j y (X y)) x := by
  have hδ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => (determinantTransition C i j y : ℂ)) x :=
    (C.contMDiffOn_determinant i j).contMDiffAt
      (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hc : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => star (determinantTransition C i j y : ℂ)) x :=
    hL.contMDiff.contMDiffAt.comp x hδ
  have hmul : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
    contDiff_fst.mul contDiff_snd
  simpa only [Function.comp_def, logForm_apply, Helpers.circle_star_eq_inv] using
    hmul.contMDiff.contMDiffAt.comp x
      (hc.prodMk_space (Helpers.contMDiffAt_mvfderiv_apply hδ hX))

/-- Only the frame germ on the current chart is used: transitions outside
the overlap are annihilated by the subordinate partition. -/
theorem contMDiffAt_partitionForm_apply (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => partitionForm C ρ i y (X y)) x := by
  simp_rw [partitionForm_apply_finsum]
  exact ρ.contMDiffAt_finsum fun k hk => contMDiffAt_logForm_apply C i k ⟨hx, hρ k hk⟩ hX

theorem contMDiffOn_partitionForm_apply (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i : ι) {U : Set M}
    (hU : IsOpen U) (hUi : U ⊆ C.baseSet i)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) U) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => partitionForm C ρ i y (X y)) U := by
  intro x hx
  exact (contMDiffAt_partitionForm_apply C ρ hρ i (hUi hx)
    (hX.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- The logarithmic derivative is smooth in the actual cotangent Hom bundle. -/
theorem contMDiffAt_logForm (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, logForm C i j y⟩ : TotalSpace (E →L[ℝ] ℂ)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x := by
  have hδ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => (determinantTransition C i j y : ℂ)) x :=
    (C.contMDiffOn_determinant i j).contMDiffAt
      (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ L := L.contDiff
  have hc : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => star (determinantTransition C i j y : ℂ)) x :=
    hL.contMDiff.contMDiffAt.comp x hδ
  simpa only [Helpers.circle_star_eq_inv, logForm] using
    Helpers.contMDiffAt_complex_smul_cotangent hc (Helpers.contMDiffAt_mvfderiv_hom hδ)

/-- Local finiteness glues the constructed one-forms with genuine Hom-bundle regularity. -/
theorem contMDiffAt_partitionForm (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, partitionForm C ρ i y⟩ : TotalSpace (E →L[ℝ] ℂ)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x := by
  simp_rw [partitionForm_eq_finsum]
  apply ContMDiffAt.finsum_section_of_locallyFinite
  · apply ρ.locallyFinite.subset
    intro k y hy
    change ρ k y ≠ 0
    intro hk
    apply hy
    rw [hk]
    exact zero_smul ℝ (logForm C i k y)
  · intro k
    by_cases hk : x ∈ tsupport (ρ k)
    · exact (ρ k).contMDiff.contMDiffAt.smul_section
        (contMDiffAt_logForm C i k ⟨hx, hρ k hk⟩)
    · apply (contMDiff_zeroSection (IB := I) ℝ
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y)).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (ρ k)).isOpen_compl.mem_nhds hk] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy, zeroSection]
      congr 1
      exact zero_smul ℝ (logForm C i k y)

end
end IndexTheory.Index.Spin4.DeterminantConnection4
