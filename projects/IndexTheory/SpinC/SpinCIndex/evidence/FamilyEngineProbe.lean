import DifferentialGeometry.Geometry.Comparison.Volume.ExponentialDensity
import DifferentialGeometry.Geometry.Exponential.BranchTrivialization
import DifferentialGeometry.Analysis.Integration.Measure.ParamDensityComposition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Exact pinned APIs, compact-fiber support and joint cutoff-section lemmas
for NEXT_CENTER_FAMILIES.txt. These prove the support and smooth-extension
engines under displayed local inputs, not the original geometric family or
its actual cutoff. Preserve the common domain and both inverse equations;
the piecewise theorem's assumptions do not follow from an if-expression. -/

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure

#check @DiagonalInverseBranch.exists_ball_trivialization_domain
#print axioms DiagonalInverseBranch.exists_ball_trivialization_domain
#check @DiagonalInverseBranch.exists_starConvex_fixed_source_domain
#print axioms DiagonalInverseBranch.exists_starConvex_fixed_source_domain
#check @DiagonalInverseBranch.right_inv
#print axioms DiagonalInverseBranch.right_inv
#check @DiagonalInverseBranch.left_inv
#print axioms DiagonalInverseBranch.left_inv
#check @DiagonalInverseBranch.proj_eq
#print axioms DiagonalInverseBranch.proj_eq
#check @DiagonalInverseBranch.exists_contMDiffOn_paramDensity_ratio_fixed
#print axioms DiagonalInverseBranch.exists_contMDiffOn_paramDensity_ratio_fixed
#check @DiagonalInverseBranch.exists_contMDiffOn_paramDensity_ratio_fixed_inv_sqrt
#print axioms DiagonalInverseBranch.exists_contMDiffOn_paramDensity_ratio_fixed_inv_sqrt
#check @paramDensity_ratio_comp_continuousLinearEquiv
#print axioms paramDensity_ratio_comp_continuousLinearEquiv
#check @exists_open_between_and_isCompact_closure
#print axioms exists_open_between_and_isCompact_closure
#check @isClosedMap_fst_of_compactSpace
#print axioms isClosedMap_fst_of_compactSpace
#check @Continuous.isClosed_graph
#print axioms Continuous.isClosed_graph
#check @ContDiffBump.contDiff
#print axioms ContDiffBump.contDiff
#check @ContDiffBump.one_of_mem_closedBall
#print axioms ContDiffBump.one_of_mem_closedBall
#check @ContDiffBump.support_eq
#print axioms ContDiffBump.support_eq
#check @ContDiffBump.tsupport_eq
#print axioms ContDiffBump.tsupport_eq
#check @ContMDiff.piecewise
#print axioms ContMDiff.piecewise

#check @ContMDiffOn.smul_section_of_tsupport
#print axioms ContMDiffOn.smul_section_of_tsupport
#check @contMDiff_of_contMDiffOn_union_of_isOpen
#print axioms contMDiff_of_contMDiffOn_union_of_isOpen

namespace IndexTheory.SpinCIndex.FamilySupportProbe
open Set
variable {P K Y B : Type*} [TopologicalSpace P] [TopologicalSpace K]
  [TopologicalSpace Y] [CompactSpace K] [T2Space Y]

/-- A compact coordinate fiber gives a closed image while retaining the center.
Use the OPEN center chart as `P`; no compactness of that parameter is required. -/
theorem isClosed_joint_image (f : P × K → Y) (hf : Continuous f) :
    IsClosed {z : P × Y | ∃ k : K, z.2 = f (z.1, k)} := by
  let s : Set ((P × Y) × K) := {z | z.1.2 = f (z.1.1, z.2)}
  have hs : IsClosed s := isClosed_eq (continuous_snd.comp continuous_fst)
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have himage : Prod.fst '' s = {z : P × Y | ∃ k : K, z.2 = f (z.1, k)} := by
    ext z
    constructor
    · rintro ⟨⟨w, k⟩, hw, rfl⟩
      exact ⟨k, hw⟩
    · rintro ⟨k, hk⟩
      exact ⟨(z, k), hk, rfl⟩
  rw [← himage]
  exact isClosedMap_fst_of_compactSpace s hs

/-- Pointwise support inside that image implies the same topological-support
inclusion. Actual containment in the geometric domain must still be proved. -/
theorem tsupport_subset_joint_image [Zero B] (f : P × K → Y) (hf : Continuous f)
    (g : P × Y → B)
    (hg : Function.support g ⊆ {z : P × Y | ∃ k : K, z.2 = f (z.1, k)}) :
    tsupport g ⊆ {z : P × Y | ∃ k : K, z.2 = f (z.1, k)} := by
  exact closure_minimal hg (isClosed_joint_image f hf)

#check @isClosed_joint_image
#print axioms isClosed_joint_image
#check @tsupport_subset_joint_image
#print axioms tsupport_subset_joint_image
end IndexTheory.SpinCIndex.FamilySupportProbe

namespace IndexTheory.SpinCIndex.FamilyCutoffProbe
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

/-- Joint scalar multiplication stays in the ORIGINAL fiber over the OUTPUT
point. No pullback bundle or global smoothness of the uncut section is needed. -/
theorem contMDiffWithinAt_parameter_smul_section
    (χ : P × M → ℝ) (σ : ∀ z : P × M, V z.2) {z : P × M}
    (hχ : ContMDiffWithinAt (IP.prod I) 𝓘(ℝ, ℝ) n χ D z)
    (hσ : ContMDiffWithinAt (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun w : P × M => (⟨w.2, σ w⟩ : TotalSpace F V)) D z) :
    ContMDiffWithinAt (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun w : P × M => (⟨w.2, χ w • σ w⟩ : TotalSpace F V)) D z := by
  rw [contMDiffWithinAt_totalSpace] at hσ ⊢
  refine ⟨hσ.1, ?_⟩
  let e := trivializationAt F V z.2
  have he : z.2 ∈ e.baseSet := mem_baseSet_trivializationAt F V z.2
  refine (hχ.smul hσ.2).congr_of_eventuallyEq ?_ ?_
  · have hb : ∀ᶠ w in 𝓝[D] z, w.2 ∈ e.baseSet :=
      continuous_snd.continuousWithinAt (e.open_baseSet.mem_nhds he)
    filter_upwards [hb] with w hw
    exact (e.linear ℝ hw).2 (χ w) (σ w)
  · exact (e.linear ℝ he).2 (χ z) (σ z)

/-- Local JOINT section/cutoff regularity and actual topological-support
containment give the global zero extension over the OUTPUT projection.
The center parameter need not be compact. This supplies no geometric cutoff. -/
theorem contMDiff_parameter_cutoff_section
    (χ : P × M → ℝ) (σ : ∀ z : P × M, V z.2)
    (hD : IsOpen D) (hχ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) n χ D)
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun w : P × M => (⟨w.2, σ w⟩ : TotalSpace F V)) D)
    (hsupport : tsupport χ ⊆ D) :
    ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun w : P × M => (⟨w.2, χ w • σ w⟩ : TotalSpace F V)) := by
  have hlocal : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) n
      (fun w : P × M => (⟨w.2, χ w • σ w⟩ : TotalSpace F V)) D :=
    fun z hz => contMDiffWithinAt_parameter_smul_section χ σ (hχ z hz) (hσ z hz)
  apply contMDiff_of_contMDiffOn_union_of_isOpen hlocal ?_ ?_ hD
    (isOpen_compl_iff.mpr (isClosed_tsupport χ))
  · have hzero : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, F)) n
        (fun w : P × M => (⟨w.2, (0 : V w.2)⟩ : TotalSpace F V)) :=
      (contMDiff_zeroSection ℝ V).comp contMDiff_snd
    apply hzero.contMDiffOn.congr
    intro w hw
    simp only [image_eq_zero_of_notMem_tsupport hw, zero_smul]
  · exact Set.compl_subset_iff_union.mp (Set.compl_subset_compl.mpr hsupport)

#check @contMDiffWithinAt_parameter_smul_section
#print axioms contMDiffWithinAt_parameter_smul_section
#check @contMDiff_parameter_cutoff_section
#print axioms contMDiff_parameter_cutoff_section
end IndexTheory.SpinCIndex.FamilyCutoffProbe
