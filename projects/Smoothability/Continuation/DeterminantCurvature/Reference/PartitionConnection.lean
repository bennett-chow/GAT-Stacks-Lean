import Continuation.DeterminantCurvature.Reference.PartitionForms
import Continuation.SpinCCompatibility.Donor.NativeConnectionLocalFormula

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

/-- Scalar multiplication by the constructed determinant one-form. -/
def partitionOperatorForm (ρ : SmoothPartitionOfUnity ι I M univ) (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.lsmul ℝ ℂ).comp (partitionForm C ρ i x)

omit [IsManifold I ∞ M] in
set_option backward.isDefEq.respectTransparency false in
theorem partitionOperatorForm_overlap (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    mvfderiv I (C.determinantRealCore.coordChange i j) x X +
      (partitionOperatorForm C ρ j x X).comp (C.determinantRealCore.coordChange i j x) =
      (C.determinantRealCore.coordChange i j x).comp (partitionOperatorForm C ρ i x X) := by
  have hδ := ((C.contMDiffOn_determinant i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
  have htr : C.determinantRealCore.coordChange i j = fun y =>
      ContinuousLinearMap.lsmul ℝ ℂ (spinCDeterminant (C.transition i j y) : ℂ) := by
    funext y
    rfl
  rw [htr, Helpers.mvfderiv_clm_comp_apply _ hδ X]
  apply ContinuousLinearMap.ext
  intro z
  change mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X * z +
    partitionForm C ρ j x X * ((spinCDeterminant (C.transition i j x) : ℂ) * z) =
      (spinCDeterminant (C.transition i j x) : ℂ) * (partitionForm C ρ i x X * z)
  have hα := congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L X)
    (partitionForm_overlap C ρ hρ i j hx)
  change partitionForm C ρ j x X = partitionForm C ρ i x X -
    (spinCDeterminant (C.transition i j x) : ℂ)⁻¹ *
      mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X at hα
  rw [hα]
  have hn : (spinCDeterminant (C.transition i j x) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  field_simp
  ring

private instance determinantRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)

private instance determinantRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

private instance determinantFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)

private instance determinantFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- The actual connection on the determinant line of the original cocycle.
Its affine chart laws are proved from the partition construction. -/
def partitionConnection (ρ : SmoothPartitionOfUnity ι I M univ) :
    CovariantDerivative I ℂ C.determinantCore.Fiber :=
  coreChartCovariantDerivative C.determinantRealCore (partitionOperatorForm C ρ)

omit [IsManifold I ∞ M] in
/-- Every original determinant chart gives the constructed `d + α` expression. -/
theorem partitionConnection_localFormula (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet)
    {s : ∀ x, C.determinantCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    (C.determinantCore.localTriv i ⟨x, partitionConnection C ρ s x X⟩).2 =
      mvfderiv I (coreChartCoordinates C.determinantRealCore i s) x X +
        partitionForm C ρ i x X * coreChartCoordinates C.determinantRealCore i s x :=
  coreChartCovariantDerivative_localFormula C.determinantRealCore (partitionOperatorForm C ρ)
    (partitionOperatorForm_overlap C ρ hρ) hs i hx X

end
end IndexTheory.Index.Spin4.DeterminantConnection4
