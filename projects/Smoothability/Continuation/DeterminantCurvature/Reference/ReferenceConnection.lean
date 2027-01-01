import Continuation.DeterminantCurvature.Reference.PartitionConnectionRegularity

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

/-- The original cocycle cover admits a subordinate smooth partition with
the same index type. Compactness of the original target supplies sigma compactness. -/
theorem exists_subordinate_partition [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] :
    ∃ ρ : SmoothPartitionOfUnity ι I M univ, ρ.IsSubordinate C.baseSet :=
  SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    C.baseSet C.isOpen_baseSet
    (fun x _ => mem_iUnion.mpr ⟨C.indexAt x, C.mem_baseSet_at x⟩)

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- A subordinate partition on the original cocycle cover, whose existence
is supplied by the smooth partition theorem. -/
def chosenPartition : SmoothPartitionOfUnity ι I M univ :=
  Classical.choose (exists_subordinate_partition C)

theorem chosenPartition_subordinate : (chosenPartition C).IsSubordinate C.baseSet :=
  Classical.choose_spec (exists_subordinate_partition C)

/-- Constructed determinant coefficients; no compatible one-forms are input. -/
def determinantForm (i : ι) (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  partitionForm C (chosenPartition C) i x

theorem determinantForm_imaginary (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    (X : TangentSpace I x) :
    star (determinantForm C i x X) = -determinantForm C i x X :=
  partitionForm_imaginary C (chosenPartition C) (chosenPartition_subordinate C) i hx X

/-- Exactly the determinant affine law required by `SpinCConnectionForms4`,
with the full determinant character and no spurious factor one half. -/
theorem determinantForm_overlap (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    determinantForm C j x X = determinantForm C i x X -
      (spinCDeterminant (C.transition i j x) : ℂ)⁻¹ *
        mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X :=
  congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L X)
    (partitionForm_overlap C (chosenPartition C) (chosenPartition_subordinate C) i j hx)

theorem contMDiffAt_determinantForm (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, determinantForm C i y⟩ : TotalSpace (E →L[ℝ] ℂ)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x :=
  contMDiffAt_partitionForm C (chosenPartition C) (chosenPartition_subordinate C) i hx

theorem contMDiffOn_determinantForm_apply (i : ι)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) (C.baseSet i)) :
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => determinantForm C i y (X y)) (C.baseSet i) :=
  contMDiffOn_partitionForm_apply C (chosenPartition C) (chosenPartition_subordinate C)
    i (C.isOpen_baseSet i) (fun _ h => h) hX

/-- A smooth unitary determinant connection on the same actual cocycle line. -/
def determinantConnection : CovariantDerivative I ℂ C.determinantCore.Fiber :=
  partitionConnection C (chosenPartition C)

instance determinantConnection_contMDiff :
    (determinantConnection C).ContMDiffCovariantDerivative ∞ :=
  partitionConnection_contMDiff C (chosenPartition C) (chosenPartition_subordinate C)

theorem determinantConnection_localFormula
    {s : ∀ x, C.determinantCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y => (⟨y, s y⟩ : TotalSpace ℂ C.determinantCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    (C.determinantCore.localTriv i ⟨x, determinantConnection C s x X⟩).2 =
      mvfderiv I (coreChartCoordinates C.determinantRealCore i s) x X +
        determinantForm C i x X * coreChartCoordinates C.determinantRealCore i s x :=
  partitionConnection_localFormula C (chosenPartition C) (chosenPartition_subordinate C)
    hs i hx X

end
end IndexTheory.Index.Spin4.DeterminantConnection4
