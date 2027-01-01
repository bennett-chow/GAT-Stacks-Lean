import Continuation.DeterminantCurvature.Reference.CircleCalculus
import Continuation.SpinCCompatibility.Donor.SpinCBundleCore4
import Mathlib.Geometry.Manifold.PartitionOfUnity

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

/-- The actual determinant transition, in the original `i → j` convention. -/
def determinantTransition (i j : ι) (x : M) : Circle :=
  spinCDeterminant (C.transition i j x)

/-- The logarithmic derivative of the actual determinant character.
No logarithm or square root is chosen. -/
def logForm (i j : ι) (x : M) : TangentSpace I x →L[ℝ] ℂ :=
  (determinantTransition C i j x : ℂ)⁻¹ •
    mvfderiv I (fun y => (determinantTransition C i j y : ℂ)) x

@[simp] theorem logForm_apply (i j : ι) (x : M) (X : TangentSpace I x) :
    logForm C i j x X = (determinantTransition C i j x : ℂ)⁻¹ *
      mvfderiv I (fun y => (determinantTransition C i j y : ℂ)) x X := rfl

/-- The affine average of chart-flat determinant connections, on the same
cover and original determinant line. -/
def partitionForm (ρ : SmoothPartitionOfUnity ι I M univ) (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] ℂ :=
  ∑ k ∈ ρ.finsupport x, ρ k x • logForm C i k x

theorem partitionForm_apply_finsum (ρ : SmoothPartitionOfUnity ι I M univ)
    (i : ι) (X : ∀ y : M, TangentSpace I y) (x : M) :
    partitionForm C ρ i x (X x) = ∑ᶠ k, ρ k x • logForm C i k x (X x) := by
  simpa only [partitionForm, sum_apply, smul_apply] using
    ρ.sum_finsupport_smul_eq_finsum x (fun k y => logForm C i k y (X y))

theorem partitionForm_eq_finsum (ρ : SmoothPartitionOfUnity ι I M univ)
    (i : ι) (x : M) :
    partitionForm C ρ i x = ∑ᶠ k, ρ k x • logForm C i k x :=
  ρ.sum_finsupport_smul_eq_finsum x (fun k _ => logForm C i k x)

theorem logForm_imaginary (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    star (logForm C i j x X) = -logForm C i j x X := by
  have hδ : MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun y => (determinantTransition C i j y : ℂ)) x :=
    ((C.contMDiffOn_determinant i j).contMDiffAt
      (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt
        (by simp)
  exact Helpers.circleLogDerivative_imaginary hδ X

/-- Differentiation of the actual determinant cocycle on the open triple overlap. -/
theorem logForm_comp (i j k : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j ∩ C.baseSet k) :
    logForm C i k x = logForm C i j x + logForm C j k x := by
  have hδij := ((C.contMDiffOn_determinant i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx.1)).mdifferentiableAt
      (by simp)
  have hδjk := ((C.contMDiffOn_determinant j k).contMDiffAt
    (((C.isOpen_baseSet j).inter (C.isOpen_baseSet k)).mem_nhds ⟨hx.1.2, hx.2⟩)).mdifferentiableAt
      (by simp)
  have heq : (fun y => (determinantTransition C i k y : ℂ)) =ᶠ[𝓝 x]
      (fun y => (determinantTransition C j k y * determinantTransition C i j y : Circle)) := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx.1.1,
      (C.isOpen_baseSet j).mem_nhds hx.1.2, (C.isOpen_baseSet k).mem_nhds hx.2]
      with y hyi hyj hyk
    change (spinCDeterminant (C.transition i k y) : ℂ) =
      (spinCDeterminant (C.transition j k y) * spinCDeterminant (C.transition i j y) : Circle)
    rw [← map_mul, C.transition_comp i j k y ⟨⟨hyi, hyj⟩, hyk⟩]
  have hd : mvfderiv I (fun y => (determinantTransition C i k y : ℂ)) x =
      mvfderiv I (fun y =>
        ((determinantTransition C j k y * determinantTransition C i j y : Circle) : ℂ)) x := by
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    rfl
  have hl : logForm C i k x = Helpers.circleLogDerivative (I := I)
      (fun y => determinantTransition C j k y * determinantTransition C i j y) x := by
    exact congrArg₂ (fun (z : ℂ) (L : TangentSpace I x →L[ℝ] ℂ) => z⁻¹ • L)
      heq.self_of_nhds hd
  calc
    _ = _ := hl
    _ = Helpers.circleLogDerivative (I := I) (determinantTransition C j k) x +
        Helpers.circleLogDerivative (I := I) (determinantTransition C i j) x :=
      Helpers.circleLogDerivative_mul (f := determinantTransition C j k)
        (g := determinantTransition C i j) hδjk hδij
    _ = _ := add_comm _ _

theorem mem_baseSet_of_mem_finsupport (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) {k : ι} {x : M} (hk : k ∈ ρ.finsupport x) :
    x ∈ C.baseSet k := by
  exact hρ k (subset_closure ((ρ.mem_finsupport x).mp hk))

/-- Averaging unitary chart-flat forms preserves the genuine imaginary condition. -/
theorem partitionForm_imaginary (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    (X : TangentSpace I x) :
    star (partitionForm C ρ i x X) = -partitionForm C ρ i x X := by
  simp only [partitionForm, sum_apply, smul_apply, star_sum, star_smul, star_trivial]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [logForm_imaginary C i k ⟨hx, mem_baseSet_of_mem_finsupport C ρ hρ hk⟩,
    smul_neg]

/-- The affine law has the original determinant character and original sign. -/
theorem partitionForm_overlap (ρ : SmoothPartitionOfUnity ι I M univ)
    (hρ : ρ.IsSubordinate C.baseSet) (i j : ι) {x : M}
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) :
    partitionForm C ρ j x = partitionForm C ρ i x - logForm C i j x := by
  have hsum : partitionForm C ρ i x = logForm C i j x + partitionForm C ρ j x := by
    unfold partitionForm
    calc
      _ = ∑ k ∈ ρ.finsupport x, ρ k x • (logForm C i j x + logForm C j k x) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [logForm_comp C i j k ⟨hx, mem_baseSet_of_mem_finsupport C ρ hρ hk⟩]
      _ = _ := by
        simp_rw [smul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_smul,
          ρ.sum_finsupport x (mem_univ x), one_smul]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hsum.symm)

end
end IndexTheory.Index.Spin4.DeterminantConnection4
