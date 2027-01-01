import Continuation.SignatureAlternatingL2.SlotMetric
import Continuation.SignatureAlternatingL2.MixedRetraction
import Continuation.SignatureAlternatingL2.UnitModel
import Continuation.SignatureAlternatingL2.ContractiveProjection
import Continuation.SignatureTensorL2.SmoothForms
import Continuation.SignatureTensorL2.DenseEmbedding
import Continuation.SignatureTensorFields.Permutation

/-! Original signed-average alternating projection on the actual tensor L2 completion. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
namespace IndexTheory.Analysis
private theorem norm_normalized_sum_le {ι V : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (f : ι → V) (C : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, f i‖ ≤ C := by
  classical
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
  calc
    (Fintype.card ι : ℝ)⁻¹ * ‖∑ i, f i‖ ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖f i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hf i) (inv_nonneg.mpr hn.le)
    _ = C := by simp [Finset.sum_const, nsmul_eq_mul]

section Completion
open UniformSpace
variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

private theorem completion_idem (f : V →L[ℝ] V) (hf : ∀ x, f (f x) = f x)
    (u : Completion V) : f.completion (f.completion u) = f.completion u := by
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_eq (f.completion.continuous.comp f.completion.continuous)
      f.completion.continuous
  | ih S => simp only [ContinuousLinearMap.completion_apply_coe, hf]

private theorem completion_range (f : V →L[ℝ] V) (hf : ∀ x, f (f x) = f x) :
    Set.range f.completion = closure (Set.range fun s : V => (f s : Completion V)) := by
  have hclosed : IsClosed (Set.range f.completion) := by
    have heq : Set.range f.completion = {u | f.completion u = u} := by
      ext u
      constructor
      · rintro ⟨v, rfl⟩
        exact completion_idem f hf v
      · intro hu
        exact ⟨u, hu⟩
    rw [heq]
    exact isClosed_eq f.completion.continuous continuous_id
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    induction u using Completion.induction_on with
    | hp => exact isClosed_closure.preimage f.completion.continuous
    | ih S =>
      rw [ContinuousLinearMap.completion_apply_coe]
      exact subset_closure ⟨S, rfl⟩
  · apply closure_minimal _ hclosed
    rintro _ ⟨S, rfl⟩
    exact ⟨(S : Completion V), ContinuousLinearMap.completion_apply_coe f S⟩

end Completion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
section SmoothForms
variable (g : SmoothRiemannianMetric I M) {k : ℕ}
def smoothTensorAlternatingForm : SmoothCcTensor g 0 k →ₗ[ℝ] DifferentialForm I M k where
  toFun S := (MixedSection.toMultilinearSection ∞ S.toSection).alternatization
  map_add' S T := by
    apply ContMDiffSection.ext
    intro x
    change ContinuousMultilinearMap.normalizedAlternatizationCLM
        ((S.toSection x) (ContinuousMultilinearMap.constOfIsEmpty ℝ _ 1) +
          (T.toSection x) (ContinuousMultilinearMap.constOfIsEmpty ℝ _ 1)) = _
    exact map_add _ _ _
  map_smul' c S := by
    apply ContMDiffSection.ext
    intro x
    change ContinuousMultilinearMap.normalizedAlternatizationCLM
        (c • (S.toSection x) (ContinuousMultilinearMap.constOfIsEmpty ℝ _ 1)) = _
    exact map_smul _ _ _

omit [T2Space M] in
@[simp] theorem smoothTensorAlternatingForm_smoothFormToTensor
    (α : DifferentialForm I M k) :
    smoothTensorAlternatingForm g (smoothFormToTensor g α) = α := by
  change MultilinearSection.alternatization
    ((MixedSection.fromMultilinearSection ∞
      (AlternatingSection.toMultilinearSection α)).toMultilinearSection ∞) = α
  rw [MixedSection.toMultilinearSection_fromMultilinearSection,
    MultilinearSection.alternatization_toMultilinearSection]

end SmoothForms
variable (g : SmoothRiemannianMetric I M) (k : ℕ)
private def permute (σ : Equiv.Perm (Fin k)) (S : SmoothCcTensor g 0 k) :
    SmoothCcTensor g 0 k where
  toSection := MixedSection.fromMultilinearSection ∞
    (MultilinearSection.domDomCongr ∞ σ (MixedSection.toMultilinearSection ∞ S.toSection))
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [T2Space M] in
private theorem permute_unitModel (σ : Equiv.Perm (Fin k))
    (S : SmoothCcTensor g 0 k) (x : M) :
    unitModel g k (permute g k σ S) x =
      ContinuousMultilinearMap.domDomCongr σ (unitModel g k S x) := by
  ext v
  change ((MixedSection.eval₀ (F := E) (E := TangentSpace I) x).smulRight
      (ContinuousMultilinearMap.domDomCongr σ
        ((MixedSection.toMultilinearSection ∞ S.toSection) x))
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) 1)) v = _
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [T2Space M] [CompactSpace M] in
private theorem inner_cast (x : M) {a b : ℕ} (h : a = b)
    (A B : ContinuousMultilinearMap ℝ (fun _ : Fin b => E) ℝ) :
    covariantTensorInnerPointwise a g x
        (A.domDomCongr (finCongr h.symm)) (B.domDomCongr (finCongr h.symm)) =
      covariantTensorInnerPointwise b g x A B := by
  subst a
  simpa only [finCongr_refl] using
    tensorInnerPointwise_0s_domDomCongr g x b (Equiv.refl (Fin b)) A B

omit [T2Space M] [CompactSpace M] in
omit [FiniteDimensional ℝ E] in
private theorem separable_zero (x : M) (w : Fin 0 → E) :
    separableFormAt g x 0 w =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ) := by
  ext v
  rw [separableFormAt_apply]
  simp

omit [T2Space M] [CompactSpace M] in
private theorem lower_unit (x : M) (A : TensorRSSpace 0 k I x) :
    lowerAllUpperIndices g 0 k x (TensorRSSpace.toModel A) =
      (Tensor0SSpace.toModel (A (unitTensor (I := I) x))).domDomCongr
        (finCongr (Nat.zero_add k).symm) := by
  ext u
  rw [lowerAllUpperIndices_apply, separable_zero, unitTensor,
    ← TensorRSSpace.toModel_apply_toModel, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext j
  congr 1
  exact (Fin.ext (by simp)).symm

omit [T2Space M] [CompactSpace M] in
private theorem inner_unit (x : M) (A B : TensorRSSpace 0 k I x) :
    tensorInnerPointwise g 0 k x (TensorRSSpace.toModel A) (TensorRSSpace.toModel B) =
      covariantTensorInnerPointwise k g x
        (Tensor0SSpace.toModel (A (unitTensor (I := I) x)))
        (Tensor0SSpace.toModel (B (unitTensor (I := I) x))) := by
  rw [tensorInnerPointwise, lower_unit, lower_unit]
  exact inner_cast g x (Nat.zero_add k) _ _

omit [T2Space M] [CompactSpace M] in
private theorem inner_unit_permutation (x : M) (σ : Equiv.Perm (Fin k))
    (A B A' B' : TensorRSSpace 0 k I x)
    (hA : A' (unitTensor (I := I) x) =
      ContinuousMultilinearMap.domDomCongr σ (A (unitTensor (I := I) x)))
    (hB : B' (unitTensor (I := I) x) =
      ContinuousMultilinearMap.domDomCongr σ (B (unitTensor (I := I) x))) :
    tensorInnerPointwise g 0 k x (TensorRSSpace.toModel A') (TensorRSSpace.toModel B') =
      tensorInnerPointwise g 0 k x (TensorRSSpace.toModel A) (TensorRSSpace.toModel B) := by
  rw [inner_unit, inner_unit, hA, hB]
  change covariantTensorInnerPointwise k g x
      (ContinuousMultilinearMap.domDomCongr σ
        (Tensor0SSpace.toModel (A (unitTensor (I := I) x))))
      (ContinuousMultilinearMap.domDomCongr σ
        (Tensor0SSpace.toModel (B (unitTensor (I := I) x)))) = _
  exact tensorInnerPointwise_0s_domDomCongr g x k σ _ _

omit [T2Space M] [CompactSpace M] in
private theorem tensor_ext_unitModel {S T : SmoothCcTensor g 0 k}
    (h : ∀ x, unitModel g k S x = unitModel g k T x) : S = T := by
  apply SmoothCcTensor.ext
  have heq : MixedSection.toMultilinearSection ∞ S.toSection =
      MixedSection.toMultilinearSection ∞ T.toSection := by
    apply ContMDiffSection.ext
    intro x
    ext v
    exact congrArg (fun F : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ => F v) (h x)
  rw [← MixedSection.fromMultilinearSection_toMultilinearSection ∞ S.toSection,
    ← MixedSection.fromMultilinearSection_toMultilinearSection ∞ T.toSection, heq]

omit [T2Space M] in
private theorem inner_permute (σ : Equiv.Perm (Fin k))
    (S T : SmoothCcTensor g 0 k) (x : M) :
    tensorInnerPointwise g 0 k x
        (TensorRSSpace.toModel ((permute g k σ S).toSection x))
        (TensorRSSpace.toModel ((permute g k σ T).toSection x)) =
      tensorInnerPointwise g 0 k x (TensorRSSpace.toModel (S.toSection x))
        (TensorRSSpace.toModel (T.toSection x)) := by
  apply inner_unit_permutation g k x σ
  · apply Tensor0SSpace.toModel_injective
    exact permute_unitModel g k σ S x
  · apply Tensor0SSpace.toModel_injective
    exact permute_unitModel g k σ T x

private def slotPermutationLinear (σ : Equiv.Perm (Fin k)) :
    SmoothCcTensor g 0 k →ₗ[ℝ] SmoothCcTensor g 0 k where
  toFun := permute g k σ
  map_add' S T := by
    apply tensor_ext_unitModel g k
    intro x
    simp only [permute_unitModel, unitModel_add]
    ext v
    rfl
  map_smul' c S := by
    apply tensor_ext_unitModel g k
    intro x
    simp only [permute_unitModel, unitModel_smul, RingHom.id_apply]
    ext v
    rfl

private theorem norm_slotPermutation (σ : Equiv.Perm (Fin k))
    (S : SmoothCcTensor g 0 k) : ‖slotPermutationLinear g k σ S‖ = ‖S‖ := by
  have hsq : ‖permute g k σ S‖ ^ 2 = ‖S‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
    unfold tensorL2Inner
    apply integral_congr_ae
    filter_upwards [] with x
    exact inner_permute g k σ S S x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def alternatingSmoothLinear : SmoothCcTensor g 0 k →ₗ[ℝ] SmoothCcTensor g 0 k :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) • slotPermutationLinear g k σ

private theorem norm_alternatingSmoothLinear_le (S : SmoothCcTensor g 0 k) :
    ‖alternatingSmoothLinear g k S‖ ≤ ‖S‖ := by
  change ‖(Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ •
    (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) • slotPermutationLinear g k σ) S‖ ≤ _
  rw [LinearMap.sum_apply]
  apply norm_normalized_sum_le
  intro σ
  change ‖((Equiv.Perm.sign σ : ℤ) : ℝ) • slotPermutationLinear g k σ S‖ ≤ ‖S‖
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    simp [hσ, norm_slotPermutation]

def smoothAlternatingProjection : SmoothCcTensor g 0 k →L[ℝ] SmoothCcTensor g 0 k :=
  (alternatingSmoothLinear g k).mkContinuous 1 fun S => by
    simpa only [one_mul] using norm_alternatingSmoothLinear_le g k S

private def unitModelLinear (x : M) :
    SmoothCcTensor g 0 k →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ where
  toFun S := unitModel g k S x
  map_add' S T := unitModel_add g k S T x
  map_smul' c S := unitModel_smul g k c S x

theorem smoothAlternatingProjection_unitModel (S : SmoothCcTensor g 0 k) (x : M) :
    unitModel g k (smoothAlternatingProjection g k S) x =
      (ContinuousMultilinearMap.normalizedAlternatizationCLM
        (unitModel g k S x)).toContinuousMultilinearMap := by
  change unitModelLinear g k x (alternatingSmoothLinear g k S) = _
  ext v
  simp only [alternatingSmoothLinear, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, _root_.sum_apply, _root_.smul_apply]
  change (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ •
    (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
      unitModel g k (permute g k σ S) x v) = _
  simp only [permute_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  change _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ •
    ContinuousMultilinearMap.alternatization (unitModel g k S x) v
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ, Function.comp_def]

@[simp] theorem smoothAlternatingProjection_idem (S : SmoothCcTensor g 0 k) :
    smoothAlternatingProjection g k (smoothAlternatingProjection g k S) =
      smoothAlternatingProjection g k S := by
  apply tensor_ext_unitModel g k
  intro x
  rw [smoothAlternatingProjection_unitModel, smoothAlternatingProjection_unitModel,
    ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap]

def tensorL2AlternatingProjection : TensorL2 0 k g →L[ℝ] TensorL2 0 k g :=
  (smoothAlternatingProjection g k).completion

@[simp] theorem tensorL2AlternatingProjection_coe (S : SmoothCcTensor g 0 k) :
    tensorL2AlternatingProjection g k (S : TensorL2 0 k g) =
      (smoothAlternatingProjection g k S : TensorL2 0 k g) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem tensorL2AlternatingProjection_norm_le (u : TensorL2 0 k g) :
    ‖tensorL2AlternatingProjection g k u‖ ≤ ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (tensorL2AlternatingProjection g k).continuous.norm continuous_norm
  | ih S =>
    rw [tensorL2AlternatingProjection_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    change ‖alternatingSmoothLinear g k S‖ ≤ ‖S‖
    exact norm_alternatingSmoothLinear_le g k S

@[simp] theorem tensorL2AlternatingProjection_idem (u : TensorL2 0 k g) :
    tensorL2AlternatingProjection g k (tensorL2AlternatingProjection g k u) =
      tensorL2AlternatingProjection g k u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((tensorL2AlternatingProjection g k).continuous.comp
        (tensorL2AlternatingProjection g k).continuous)
      (tensorL2AlternatingProjection g k).continuous
  | ih S => simp only [tensorL2AlternatingProjection_coe, smoothAlternatingProjection_idem]

theorem tensorL2AlternatingProjection_opNorm_le_one :
    ‖tensorL2AlternatingProjection g k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using tensorL2AlternatingProjection_norm_le g k u

theorem tensorL2AlternatingProjection_isStarProjection :
    IsStarProjection (tensorL2AlternatingProjection g k) := by
  apply ContinuousLinearMap.isStarProjection_of_isIdempotentElem_of_norm_le
  · ext u
    exact tensorL2AlternatingProjection_idem g k u
  · exact tensorL2AlternatingProjection_opNorm_le_one g k

omit [T2Space M] in
private theorem smoothFormToTensor_unitModel (α : DifferentialForm I M k) (x : M) :
    unitModel g k (smoothFormToTensor g α) x =
      Tensor0SSpace.toModel (α x).toContinuousMultilinearMap := by
  rw [unitModel]
  change Tensor0SSpace.toModel
      ((MixedSection.eval₀ (F := E) (E := TangentSpace I) x).smulRight
        (α x).toContinuousMultilinearMap
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) 1)) = _
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]

@[simp] theorem smoothFormToTensor_smoothTensorAlternatingForm (S : SmoothCcTensor g 0 k) :
    smoothFormToTensor g (smoothTensorAlternatingForm g S) =
      smoothAlternatingProjection g k S := by
  apply tensor_ext_unitModel g k
  intro x
  rw [smoothFormToTensor_unitModel, smoothAlternatingProjection_unitModel]
  ext v
  change (ContinuousMultilinearMap.normalizedAlternatizationCLM
      ((MixedSection.toMultilinearSection ∞ S.toSection) x)) v =
    (ContinuousMultilinearMap.normalizedAlternatizationCLM (unitModel g k S x)) v
  have h : (MixedSection.toMultilinearSection ∞ S.toSection) x = unitModel g k S x := by
    ext w
    rfl
  exact congrArg (fun F : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ =>
    (ContinuousMultilinearMap.normalizedAlternatizationCLM F) v) h

@[simp] theorem smoothAlternatingProjection_smoothFormToTensor (α : DifferentialForm I M k) :
    smoothAlternatingProjection g k (smoothFormToTensor g α) = smoothFormToTensor g α := by
  rw [← smoothFormToTensor_smoothTensorAlternatingForm,
    smoothTensorAlternatingForm_smoothFormToTensor]

theorem tensorL2AlternatingProjection_range :
    Set.range (tensorL2AlternatingProjection g k) =
      closure (Set.range fun α : DifferentialForm I M k =>
        (smoothFormToTensor g α : TensorL2 0 k g)) := by
  rw [tensorL2AlternatingProjection,
    completion_range _ (smoothAlternatingProjection_idem g k)]
  congr 1
  ext u
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨smoothTensorAlternatingForm g S,
      congrArg (fun T : SmoothCcTensor g 0 k => (T : TensorL2 0 k g))
        (smoothFormToTensor_smoothTensorAlternatingForm g k S)⟩
  · rintro ⟨α, rfl⟩
    exact ⟨smoothFormToTensor g α,
      congrArg (fun T : SmoothCcTensor g 0 k => (T : TensorL2 0 k g))
        (smoothAlternatingProjection_smoothFormToTensor g k α)⟩

end IndexTheory.Analysis
