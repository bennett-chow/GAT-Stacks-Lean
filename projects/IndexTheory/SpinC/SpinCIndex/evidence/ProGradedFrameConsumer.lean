import SpinCIndex.evidence.ProChiralTraceConsumer
import IndexTheory.Index.SpinorFibers4

/-! Pointwise combination of the actual chiral coframes in the original
four-spinor model. The original eigenspaces, projections and chirality are
retained. This algebraic adapter does not assert a global trivialization or
smoothness of any pointwise choice of frame. -/

noncomputable section
open IndexTheory.Index.Spin4
namespace IndexTheory.SpinCIndex.ProGradedFrameConsumer

/-- The original four-spinor decomposition into its actual chirality eigenspaces. -/
def originalChiralSplit : SpinorFiber ≃ₗ[ℂ] positiveSpinors × negativeSpinors where
  toFun ψ := (positiveSpinorEquiv (positiveProjection ψ), negativeSpinorEquiv (negativeProjection ψ))
  invFun ψ := (ψ.1 : SpinorFiber) + (ψ.2 : SpinorFiber)
  left_inv := chirality_decomposition
  right_inv := by
    rintro ⟨u, v⟩
    obtain ⟨hu1, hu2⟩ := (mem_positiveSpinors u).mp u.property
    obtain ⟨hv0, hv3⟩ := (mem_negativeSpinors v).mp v.property
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i <;>
      simp [positiveSpinorEquiv, negativeSpinorEquiv, positiveEmbedding_apply,
        negativeEmbedding_apply, positiveProjection_apply, negativeProjection_apply,
        hu1, hu2, hv0, hv3]
  map_add' := by intro u v; simp only [map_add, Prod.mk_add_mk]
  map_smul' := by intro c v; simp only [map_smul, RingHom.id_apply, Prod.smul_mk]

/-- The same original chirality has signs + and - on exactly the original two blocks. -/
theorem originalChiralSplit_chirality (ψ : SpinorFiber) :
    originalChiralSplit (fiberChirality ψ) =
      ((originalChiralSplit ψ).1, -(originalChiralSplit ψ).2) := by
  apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i <;>
    simp [originalChiralSplit, positiveSpinorEquiv, negativeSpinorEquiv,
      positiveEmbedding_apply, negativeEmbedding_apply, positiveProjection_apply,
      negativeProjection_apply, fiberChirality_apply]

/-- Combine the actual positive and negative frame maps through the original split. -/
def originalChiralBlockEquiv (qp : positiveSpinors ≃ₗ[ℂ] positiveSpinors)
    (qm : negativeSpinors ≃ₗ[ℂ] negativeSpinors) : SpinorFiber ≃ₗ[ℂ] SpinorFiber :=
  (originalChiralSplit.trans (qp.prodCongr qm)).trans originalChiralSplit.symm

theorem originalChiralBlockEquiv_apply (qp : positiveSpinors ≃ₗ[ℂ] positiveSpinors)
    (qm : negativeSpinors ≃ₗ[ℂ] negativeSpinors) (ψ : SpinorFiber) :
    originalChiralBlockEquiv qp qm ψ =
      (qp (originalChiralSplit ψ).1 : SpinorFiber) +
        (qm (originalChiralSplit ψ).2 : SpinorFiber) := rfl

/-- The combined map preserves the SAME original chirality, with no sign change. -/
theorem originalChiralBlockEquiv_chirality
    (qp : positiveSpinors ≃ₗ[ℂ] positiveSpinors)
    (qm : negativeSpinors ≃ₗ[ℂ] negativeSpinors) (ψ : SpinorFiber) :
    originalChiralBlockEquiv qp qm (fiberChirality ψ) =
      fiberChirality (originalChiralBlockEquiv qp qm ψ) := by
  apply originalChiralSplit.injective
  simp only [originalChiralBlockEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, originalChiralSplit_chirality,
    LinearEquiv.prodCongr_apply, map_neg]

private theorem inner_negative_positive (u : negativeSpinors) (v : positiveSpinors) :
    inner ℂ (u : SpinorFiber) (v : SpinorFiber) = 0 := by
  rw [← inner_conj_symm, inner_positive_negative, map_zero]

private theorem inner_chiral_sum (u u' : positiveSpinors) (v v' : negativeSpinors) :
    inner ℂ ((u : SpinorFiber) + v) ((u' : SpinorFiber) + v') =
      inner ℂ u u' + inner ℂ v v' := by
  simp only [inner_add_left, inner_add_right, inner_positive_negative,
    inner_negative_positive, add_zero, zero_add]
  rfl

private theorem inner_positive_frame (q : positiveSpinors ≃ₗᵢ[ℂ] positiveSpinors)
    (x y : positiveSpinors) : inner ℂ (q x) (q y) = inner ℂ x y := by
  exact LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (E := positiveSpinors) (E' := positiveSpinors) q x y

private theorem inner_negative_frame (q : negativeSpinors ≃ₗᵢ[ℂ] negativeSpinors)
    (x y : negativeSpinors) : inner ℂ (q x) (q y) = inner ℂ x y := by
  exact LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (E := negativeSpinors) (E' := negativeSpinors) q x y

/-- Combining the two genuine unitary coframes preserves the original full
Hermitian inner product, rather than a product maximum norm. -/
theorem originalChiralBlockEquiv_inner
    (qp : positiveSpinors ≃ₗᵢ[ℂ] positiveSpinors)
    (qm : negativeSpinors ≃ₗᵢ[ℂ] negativeSpinors) (ψ φ : SpinorFiber) :
    inner ℂ (originalChiralBlockEquiv qp.toLinearEquiv qm.toLinearEquiv ψ)
      (originalChiralBlockEquiv qp.toLinearEquiv qm.toLinearEquiv φ) = inner ℂ ψ φ := by
  rw [originalChiralBlockEquiv_apply, originalChiralBlockEquiv_apply, inner_chiral_sum]
  change inner ℂ (qp (originalChiralSplit ψ).1) (qp (originalChiralSplit φ).1) +
    inner ℂ (qm (originalChiralSplit ψ).2) (qm (originalChiralSplit φ).2) = inner ℂ ψ φ
  have hp : inner ℂ (qp (originalChiralSplit ψ).1) (qp (originalChiralSplit φ).1) =
      inner ℂ (originalChiralSplit ψ).1 (originalChiralSplit φ).1 :=
    inner_positive_frame qp _ _
  have hm : inner ℂ (qm (originalChiralSplit ψ).2) (qm (originalChiralSplit φ).2) =
      inner ℂ (originalChiralSplit ψ).2 (originalChiralSplit φ).2 :=
    inner_negative_frame qm _ _
  rw [hp, hm]
  have h := inner_chiral_sum (originalChiralSplit ψ).1 (originalChiralSplit φ).1
    (originalChiralSplit ψ).2 (originalChiralSplit φ).2
  have hψ : ((originalChiralSplit ψ).1 : SpinorFiber) + (originalChiralSplit ψ).2 = ψ :=
    originalChiralSplit.symm_apply_apply ψ
  have hφ : ((originalChiralSplit φ).1 : SpinorFiber) + (originalChiralSplit φ).2 = φ :=
    originalChiralSplit.symm_apply_apply φ
  rw [hψ, hφ] at h
  exact h.symm

/-- Unitary packaging keeps the actual block map and its actual inverse. -/
def originalChiralBlockUnitary
    (qp : positiveSpinors ≃ₗᵢ[ℂ] positiveSpinors)
    (qm : negativeSpinors ≃ₗᵢ[ℂ] negativeSpinors) : SpinorFiber ≃ₗᵢ[ℂ] SpinorFiber where
  toLinearEquiv := originalChiralBlockEquiv qp.toLinearEquiv qm.toLinearEquiv
  norm_map' := by
    intro ψ
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      originalChiralBlockEquiv_inner]

theorem originalChiralBlockUnitary_conj_chirality
    (qp : positiveSpinors ≃ₗᵢ[ℂ] positiveSpinors)
    (qm : negativeSpinors ≃ₗᵢ[ℂ] negativeSpinors) :
    (originalChiralBlockUnitary qp qm).toLinearEquiv.conj fiberChirality = fiberChirality := by
  apply LinearMap.ext
  intro ψ
  rw [LinearEquiv.conj_apply]
  change originalChiralBlockEquiv qp.toLinearEquiv qm.toLinearEquiv
    (fiberChirality ((originalChiralBlockEquiv qp.toLinearEquiv qm.toLinearEquiv).symm ψ)) = _
  rw [originalChiralBlockEquiv_chirality, LinearEquiv.apply_symm_apply]

/-- The actual complex supertrace is unchanged under the combined chiral frame. -/
theorem originalChiralBlockUnitary_supertrace_conj
    (qp : positiveSpinors ≃ₗᵢ[ℂ] positiveSpinors)
    (qm : negativeSpinors ≃ₗᵢ[ℂ] negativeSpinors) (T : Module.End ℂ SpinorFiber) :
    fiberSupertrace ((originalChiralBlockUnitary qp qm).toLinearEquiv.conj T) = fiberSupertrace T := by
  have h := trace_chirality_conj (originalChiralBlockUnitary qp qm).toLinearEquiv fiberChirality T
  rw [originalChiralBlockUnitary_conj_chirality] at h
  exact h

section OriginalBundleCoframes
open scoped Manifold ContDiff
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

/-- Pointwise original-model expression of two actual chiral bundle coframes.
This does not change their bundle charts or claim a global trivialization. -/
def originalBundleCoframeBlock
    (qp : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
    (qm : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors) (y : M) :
    SpinorFiber ≃ₗᵢ[ℂ] SpinorFiber := originalChiralBlockUnitary (qp y) (qm y)

theorem originalBundleCoframeBlock_chirality
    (qp : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
    (qm : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors) (y : M) :
    (originalBundleCoframeBlock qp qm y).toLinearEquiv.conj fiberChirality = fiberChirality :=
  originalChiralBlockUnitary_conj_chirality (qp y) (qm y)

theorem originalBundleCoframeBlock_supertrace
    (qp : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
    (qm : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors) (y : M)
    (T : Module.End ℂ SpinorFiber) :
    fiberSupertrace ((originalBundleCoframeBlock qp qm y).toLinearEquiv.conj T) = fiberSupertrace T :=
  originalChiralBlockUnitary_supertrace_conj (qp y) (qm y) T

end OriginalBundleCoframes

#check @originalChiralSplit
#print axioms originalChiralSplit
#check @originalChiralSplit_chirality
#print axioms originalChiralSplit_chirality
#check @originalChiralBlockEquiv
#print axioms originalChiralBlockEquiv
#check @originalChiralBlockEquiv_apply
#print axioms originalChiralBlockEquiv_apply
#check @originalChiralBlockEquiv_chirality
#print axioms originalChiralBlockEquiv_chirality
#check @originalChiralBlockEquiv_inner
#print axioms originalChiralBlockEquiv_inner
#check @originalChiralBlockUnitary
#print axioms originalChiralBlockUnitary
#check @originalChiralBlockUnitary_conj_chirality
#print axioms originalChiralBlockUnitary_conj_chirality
#check @originalChiralBlockUnitary_supertrace_conj
#print axioms originalChiralBlockUnitary_supertrace_conj

#check @originalBundleCoframeBlock
#print axioms originalBundleCoframeBlock
#check @originalBundleCoframeBlock_chirality
#print axioms originalBundleCoframeBlock_chirality
#check @originalBundleCoframeBlock_supertrace
#print axioms originalBundleCoframeBlock_supertrace

end IndexTheory.SpinCIndex.ProGradedFrameConsumer
