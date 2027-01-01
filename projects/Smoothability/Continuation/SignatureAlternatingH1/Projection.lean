import Continuation.SignatureAlternatingH1.Connection
import Continuation.SignatureTensorH1.CompletionAPI
import Continuation.SignatureAlternatingL2.Projection

/-! Original normalized antisymmetrization on the actual tensor H1 completion. -/
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace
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
private local instance (k : ℕ) (x : M) : Module ℝ (Tensor0SSpace k I x) :=
  tensor0SSpaceModule k x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ :=
  ⟨metricCov_smooth g isOpen_univ⟩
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

omit [CompactSpace M] in
private theorem multilinear_permute (σ : Equiv.Perm (Fin k))
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) k)
    (x : M) (X : TangentSpace I x) :
    (LeviCivita g).multilinear k (fun y => Tensor0SField.domDomCongr ∞ σ A y) x X =
      ContinuousMultilinearMap.domDomCongr σ ((LeviCivita g).multilinear k A x X) :=
  CovariantDerivative.multilinear_domDomCongr (LeviCivita g) σ A x X

omit [CompactSpace M] in
private theorem covDeriv_unit (S : SmoothCcTensor g 0 k) (x : M) (v : E) :
    (tensorCovDerivAt g 0 k S x v) (unitTensor (I := I) x) =
      (LeviCivita g).multilinear k (MixedSection.toMultilinearSection ∞ S.toSection) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) :=
  tensorRSCovariantDerivative_apply_unitZero (LeviCivita g) k S.toSection x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)

private theorem covDeriv_permute_unit (σ : Equiv.Perm (Fin k))
    (S : SmoothCcTensor g 0 k) (x : M) (v : E) :
    (tensorCovDerivAt g 0 k (permute g k σ S) x v) (unitTensor (I := I) x) =
      ContinuousMultilinearMap.domDomCongr σ
        ((tensorCovDerivAt g 0 k S x v) (unitTensor (I := I) x)) := by
  rw [covDeriv_unit, covDeriv_unit]
  change (LeviCivita (I := I) g).multilinear k
      (fun y => MixedSection.toMultilinearSection ∞
        (MixedSection.fromMultilinearSection ∞
          (MultilinearSection.domDomCongr ∞ σ
            (MixedSection.toMultilinearSection ∞ S.toSection))) y) x _ = _
  rw [MixedSection.toMultilinearSection_fromMultilinearSection]
  exact multilinear_permute g k σ _ x _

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

private theorem covDeriv_inner_permute (σ : Equiv.Perm (Fin k))
    (S T : SmoothCcTensor g 0 k) (x : M) :
    tensorCovDerivPointwiseInner g 0 k (permute g k σ S) (permute g k σ T) x =
      tensorCovDerivPointwiseInner g 0 k S T x := by
  rw [tensorCovDerivPointwiseInner_def, tensorCovDerivPointwiseInner_def]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact inner_unit_permutation g k x σ _ _ _ _
    (covDeriv_permute_unit g k σ S x _) (covDeriv_permute_unit g k σ T x _)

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
    rw [SmoothCcTensor.norm_sq_eq_inner_self, SmoothCcTensor.norm_sq_eq_inner_self]
    unfold tensorL2Inner
    apply integral_congr_ae
    filter_upwards [] with x
    exact inner_permute g k σ S S x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def slotPermutationH1Linear (σ : Equiv.Perm (Fin k)) :
    SmoothCcTensorH1 g 0 k →ₗ[ℝ] SmoothCcTensorH1 g 0 k where
  toFun S := ⟨slotPermutationLinear g k σ S.toCcTensor⟩
  map_add' S T := by
    apply SmoothCcTensorH1.ext
    exact (slotPermutationLinear g k σ).map_add _ _
  map_smul' c S := by
    apply SmoothCcTensorH1.ext
    exact (slotPermutationLinear g k σ).map_smul c _

private theorem norm_slotPermutationH1 (σ : Equiv.Perm (Fin k))
    (S : SmoothCcTensorH1 g 0 k) : ‖slotPermutationH1Linear g k σ S‖ = ‖S‖ := by
  have hsq : ‖slotPermutationH1Linear g k σ S‖ ^ 2 = ‖S‖ ^ 2 := by
    rw [SmoothCcTensorH1.norm_sq_eq_inner_self, SmoothCcTensorH1.norm_sq_eq_inner_self,
      tensorH1Inner_def, tensorH1Inner_def]
    congr 1
    · rw [← SmoothCcTensor.norm_sq_eq_inner_self, ← SmoothCcTensor.norm_sq_eq_inner_self]
      exact congrArg (fun t : ℝ => t ^ 2) (norm_slotPermutation g k σ S.toCcTensor)
    · apply integral_congr_ae
      filter_upwards [] with x
      exact covDeriv_inner_permute g k σ S.toCcTensor S.toCcTensor x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def alternatingSmoothLinear : SmoothCcTensor g 0 k →ₗ[ℝ] SmoothCcTensor g 0 k :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) • slotPermutationLinear g k σ

private def alternatingSmoothH1Linear :
    SmoothCcTensorH1 g 0 k →ₗ[ℝ] SmoothCcTensorH1 g 0 k :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) • slotPermutationH1Linear g k σ

private theorem norm_alternatingSmoothH1Linear_le (S : SmoothCcTensorH1 g 0 k) :
    ‖alternatingSmoothH1Linear g k S‖ ≤ ‖S‖ := by
  change ‖(Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ •
    (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) • slotPermutationH1Linear g k σ) S‖ ≤ _
  rw [LinearMap.sum_apply]
  apply norm_normalized_sum_le
  intro σ
  change ‖((Equiv.Perm.sign σ : ℤ) : ℝ) • slotPermutationH1Linear g k σ S‖ ≤ ‖S‖
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    simp [hσ, norm_slotPermutationH1]

def smoothAlternatingH1Projection :
    SmoothCcTensorH1 g 0 k →L[ℝ] SmoothCcTensorH1 g 0 k :=
  (alternatingSmoothH1Linear g k).mkContinuous 1 fun S => by
    simpa only [one_mul] using norm_alternatingSmoothH1Linear_le g k S

private def forgetH1Linear : SmoothCcTensorH1 g 0 k →ₗ[ℝ] SmoothCcTensor g 0 k where
  toFun S := S.toCcTensor
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem smoothAlternatingH1Projection_toCcTensor (S : SmoothCcTensorH1 g 0 k) :
    (smoothAlternatingH1Projection g k S).toCcTensor =
      smoothAlternatingProjection g k S.toCcTensor := by
  change forgetH1Linear g k (alternatingSmoothH1Linear g k S) =
    alternatingSmoothLinear g k S.toCcTensor
  simp only [alternatingSmoothH1Linear, alternatingSmoothLinear,
    LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rfl

@[simp] theorem smoothAlternatingH1Projection_idem (S : SmoothCcTensorH1 g 0 k) :
    smoothAlternatingH1Projection g k (smoothAlternatingH1Projection g k S) =
      smoothAlternatingH1Projection g k S := by
  apply SmoothCcTensorH1.ext
  simp only [smoothAlternatingH1Projection_toCcTensor, smoothAlternatingProjection_idem]

def tensorH1AlternatingProjection : TensorH1Compl g 0 k →L[ℝ] TensorH1Compl g 0 k :=
  (smoothAlternatingH1Projection g k).completion

@[simp] theorem tensorH1AlternatingProjection_coe (S : SmoothCcTensorH1 g 0 k) :
    tensorH1AlternatingProjection g k (S : TensorH1Compl g 0 k) =
      (smoothAlternatingH1Projection g k S : TensorH1Compl g 0 k) :=
  ContinuousLinearMap.completion_apply_coe _ _

theorem tensorH1AlternatingProjection_norm_le (u : TensorH1Compl g 0 k) :
    ‖tensorH1AlternatingProjection g k u‖ ≤ ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (tensorH1AlternatingProjection g k).continuous.norm continuous_norm
  | ih S =>
    rw [tensorH1AlternatingProjection_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    change ‖alternatingSmoothH1Linear g k S‖ ≤ ‖S‖
    exact norm_alternatingSmoothH1Linear_le g k S

@[simp] theorem tensorH1AlternatingProjection_idem (u : TensorH1Compl g 0 k) :
    tensorH1AlternatingProjection g k (tensorH1AlternatingProjection g k u) =
      tensorH1AlternatingProjection g k u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((tensorH1AlternatingProjection g k).continuous.comp
        (tensorH1AlternatingProjection g k).continuous)
      (tensorH1AlternatingProjection g k).continuous
  | ih S => simp only [tensorH1AlternatingProjection_coe, smoothAlternatingH1Projection_idem]

theorem tensorAlternatingProjection_inclusion :
    (TensorH1ComplToTensorL2 g 0 k).comp (tensorH1AlternatingProjection g k) =
      (tensorL2AlternatingProjection g k).comp (TensorH1ComplToTensorL2 g 0 k) := by
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((TensorH1ComplToTensorL2 g 0 k).continuous.comp
        (tensorH1AlternatingProjection g k).continuous)
      ((tensorL2AlternatingProjection g k).continuous.comp
        (TensorH1ComplToTensorL2 g 0 k).continuous)
  | ih S =>
    change TensorH1ComplToTensorL2 g 0 k
        (tensorH1AlternatingProjection g k (S : TensorH1Compl g 0 k)) =
      tensorL2AlternatingProjection g k
        (TensorH1ComplToTensorL2 g 0 k (S : TensorH1Compl g 0 k))
    rw [tensorH1AlternatingProjection_coe]
    change TensorH1ComplToTensorL2 g 0 k
        (smoothToTensorH1Compl g 0 k (smoothAlternatingH1Projection g k S)) =
      tensorL2AlternatingProjection g k
        (TensorH1ComplToTensorL2 g 0 k (smoothToTensorH1Compl g 0 k S))
    rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
      tensorL2AlternatingProjection_coe, smoothAlternatingH1Projection_toCcTensor]

theorem tensorH1AlternatingProjection_opNorm_le_one :
    ‖tensorH1AlternatingProjection g k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using tensorH1AlternatingProjection_norm_le g k u

theorem tensorH1AlternatingProjection_isStarProjection :
    IsStarProjection (tensorH1AlternatingProjection g k) := by
  apply ContinuousLinearMap.isStarProjection_of_isIdempotentElem_of_norm_le
  · ext u
    exact tensorH1AlternatingProjection_idem g k u
  · exact tensorH1AlternatingProjection_opNorm_le_one g k

theorem tensorH1AlternatingProjection_range :
    Set.range (tensorH1AlternatingProjection g k) =
      closure (Set.range fun α : DifferentialForm I M k =>
        ((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 k) : TensorH1Compl g 0 k)) := by
  rw [tensorH1AlternatingProjection,
    completion_range _ (smoothAlternatingH1Projection_idem g k)]
  congr 1
  ext u
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨smoothTensorAlternatingForm g S.toCcTensor, ?_⟩
    apply congrArg (fun T : SmoothCcTensorH1 g 0 k => (T : TensorH1Compl g 0 k))
    apply SmoothCcTensorH1.ext
    rw [smoothAlternatingH1Projection_toCcTensor]
    exact smoothFormToTensor_smoothTensorAlternatingForm g k S.toCcTensor
  · rintro ⟨α, rfl⟩
    refine ⟨⟨smoothFormToTensor g α⟩, ?_⟩
    apply congrArg (fun T : SmoothCcTensorH1 g 0 k => (T : TensorH1Compl g 0 k))
    apply SmoothCcTensorH1.ext
    rw [smoothAlternatingH1Projection_toCcTensor]
    exact smoothAlternatingProjection_smoothFormToTensor g k α

end IndexTheory.Analysis
