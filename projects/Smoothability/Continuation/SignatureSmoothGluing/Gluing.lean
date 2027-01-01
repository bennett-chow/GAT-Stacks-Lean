import Continuation.SignatureL2Observation.Pairing
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Gluing local representatives in the original tensor L² completion by smooth partitions. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

variable (g : SmoothRiemannianMetric I M) {k : ℕ}
local notation "Field[" k "]" => Tensor0SField ∞ k (I := I) (M := M)
/-- The original linear embedding of smooth covariant fields into native L² tensors. -/
def smoothCovariantFieldToL2 (k : ℕ) : Field[k] →ₗ[ℝ] TensorL2 0 k g :=
  (SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap.comp
    (smoothCovariantFieldToTensor g k)

private theorem smooth_tensor_image_inner (A B : Field[k]) :
    inner ℝ (smoothCovariantFieldToL2 g k A) (smoothCovariantFieldToL2 g k B) =
      ∫ x, inner0S g x k (A x) (B x) ∂riemannianVolumeMeasure I M g := by
  let S := smoothCovariantFieldToTensor g k A
  let T := smoothCovariantFieldToTensor g k B
  change inner ℝ (SmoothCcTensor.toL2 S) (SmoothCcTensor.toL2 T) = _
  rw [SmoothCcTensor.toL2_apply, SmoothCcTensor.toL2_apply, UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def, tensorL2Inner]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hA : MixedSection.toMultilinearSection ∞ S.toSection = A :=
    MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
  have hB : MixedSection.toMultilinearSection ∞ T.toSection = B :=
    MixedSection.toMultilinearSection_fromMultilinearSection ∞ _
  exact (tensorInnerPointwise_zero_upper_eq_inner0S g k x (S.toSection x) (T.toSection x)).trans
    (by
      change inner0S g x k (MixedSection.toMultilinearSection ∞ S.toSection x)
        (MixedSection.toMultilinearSection ∞ T.toSection x) = _
      rw [hA, hB]
      rfl)

private theorem smooth_tensor_image_move_scalar (A B : Field[k])
    (ψ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    inner ℝ (smoothCovariantFieldToL2 g k (tensor0SFieldSmulByFun ∞ ψ ψ.contMDiff A))
      (smoothCovariantFieldToL2 g k B) =
      inner ℝ (smoothCovariantFieldToL2 g k A)
        (smoothCovariantFieldToL2 g k (tensor0SFieldSmulByFun ∞ ψ ψ.contMDiff B)) := by
  simp only [smooth_tensor_image_inner, tensor0SField_smulByFun_apply]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change (tensor0SMetricData g x k).flat (ψ x • A x) (B x) =
      (tensor0SMetricData g x k).flat (A x) (ψ x • B x)
    rw [map_smul, map_smul]
    rfl

/-- A completed tensor with a local smooth representative around every point has a global
smooth representative in the original completion. Local agreement is tested against all
smooth covariant fields multiplied by scalars supported in the supplied open neighborhood. -/
theorem exists_smoothTensor_of_local_pairing (u : TensorL2 0 k g)
    (h : ∀ a : M, ∃ U : Opens M, a ∈ U ∧ ∃ A : Field[k],
      ∀ (B : Field[k]) (ψ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯), tsupport (ψ : M → ℝ) ⊆ U →
        inner ℝ u (smoothCovariantFieldToL2 g k (tensor0SFieldSmulByFun ∞ ψ ψ.contMDiff B)) =
        inner ℝ (smoothCovariantFieldToL2 g k A)
        (smoothCovariantFieldToL2 g k (tensor0SFieldSmulByFun ∞ ψ ψ.contMDiff B))) :
    ∃ A : Field[k], smoothCovariantFieldToL2 g k A = u := by
  classical
  choose U hU A hA using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a => (U a : Set M))
    (fun a => (U a).isOpen) (fun x _ => mem_iUnion_of_mem x (hU x))
  have hcover : (univ : Set M) ⊆ ⋃ a : t, (U a.val : Set M) := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion_of_mem ⟨a, hat⟩ hxa
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun a : t => (U a.val : Set M)) (fun a => (U a.val).isOpen) hcover
  let P := fun (a : t) (T : Field[k]) => tensor0SFieldSmulByFun ∞ (ρ a) (ρ a).contMDiff T
  have hsum (B : Field[k]) : ∑ a : t, P a B = B := by
    apply ContMDiffSection.ext
    intro x
    have hρx : ∑ a : t, ρ a x = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
    change (∑ a : t, P a B) x = B x
    have hpoint (l : Finset t) : (∑ a ∈ l, P a B) x = ∑ a ∈ l, ρ a x • B x := by
      induction l using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, P, ih, tensor0SField_smulByFun_apply]
    rw [hpoint, ← Finset.sum_smul, hρx, one_smul]
  let T := ∑ a : t, P a (A a.val)
  have htest (B : Field[k]) :
      inner ℝ (smoothCovariantFieldToL2 g k T) (smoothCovariantFieldToL2 g k B) =
      inner ℝ u (smoothCovariantFieldToL2 g k B) := by
    calc
      _ = ∑ a : t, inner ℝ (smoothCovariantFieldToL2 g k (P a (A a.val)))
          (smoothCovariantFieldToL2 g k B) := by
        simp only [T, _root_.map_sum, sum_inner]
      _ = ∑ a : t, inner ℝ u (smoothCovariantFieldToL2 g k (P a B)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact (smooth_tensor_image_move_scalar g (A a.val) B (ρ a)).trans
          (hA a.val B (ρ a) (hρ a)).symm
      _ = _ := by rw [← inner_sum, ← _root_.map_sum, hsum]
  refine ⟨T, ?_⟩
  apply ext_inner_right ℝ
  intro v
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  | ih S =>
    let B := MixedSection.toMultilinearSection ∞ S.toSection
    have hS : smoothCovariantFieldToTensor g k B = S := by
      apply SmoothCcTensor.ext
      exact MixedSection.fromMultilinearSection_toMultilinearSection ∞ _
    have he : smoothCovariantFieldToL2 g k B = (S : TensorL2 0 k g) := by
      change SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k B) = _
      rw [hS, SmoothCcTensor.toL2_apply]
    simpa only [he] using htest B

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
