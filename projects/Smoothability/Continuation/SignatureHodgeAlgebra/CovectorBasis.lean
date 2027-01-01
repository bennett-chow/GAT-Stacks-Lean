/-
Authors: Jack McCarthy
-/
import Continuation.SignatureTwoFormCoordinates.ElementaryCovector
import Continuation.SignatureTwoFormCoordinates.ContinuousDualBasis
import Continuation.SignatureHodgeAlgebra.DeterminantCoordinates

/-! The original elementary-covector basis, its spanning proof and dimension formula. -/

noncomputable section

open scoped BigOperators

namespace ContinuousAlternatingMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n k : ℕ}

theorem elementaryCovector_basis_eval
    (B : Module.Basis (Fin n) 𝕜 E)
    (b : Module.Basis (Fin n) 𝕜 (E →L[𝕜] 𝕜))
    (dual : ∀ i j, b i (B j) = if i = j then 1 else 0)
    (I J : Fin k → Fin n) :
    elementaryCovector b I (B ∘ J) = Fin.multiKroneckerDelta I J := by
  unfold Fin.multiKroneckerDelta
  rw [elementaryCovector_apply]
  congr 1
  ext i j
  exact dual (I i) (J j)

theorem elementaryCovector_basis_eval_comp_perm
    (B : Module.Basis (Fin n) 𝕜 E)
    (b : Module.Basis (Fin n) 𝕜 (E →L[𝕜] 𝕜))
    (dual : ∀ i j, b i (B j) = if i = j then 1 else 0)
    {J : Fin k → Fin n} (hJ : Function.Injective J)
    (σ : Equiv.Perm (Fin k)) :
    elementaryCovector b (J ∘ ⇑σ) (B ∘ J) = (Equiv.Perm.sign σ : 𝕜) := by
  rw [elementaryCovector_basis_eval B b dual,
    Fin.multiKroneckerDelta_comp_perm hJ]

theorem elementaryCovector_basis_eval_eq_zero
    (B : Module.Basis (Fin n) 𝕜 E)
    (b : Module.Basis (Fin n) 𝕜 (E →L[𝕜] 𝕜))
    (dual : ∀ i j, b i (B j) = if i = j then 1 else 0)
    {I J : Fin k → Fin n}
    (h : ∀ σ : Equiv.Perm (Fin k), I ≠ J ∘ ⇑σ) :
    elementaryCovector b I (B ∘ J) = 0 := by
  rw [elementaryCovector_basis_eval B b dual,
    Fin.multiKroneckerDelta_eq_zero h]

theorem elementaryCovector_basis_eval_eq_zero_of_not_injective_left
    (B : Module.Basis (Fin n) 𝕜 E)
    (b : Module.Basis (Fin n) 𝕜 (E →L[𝕜] 𝕜))
    (dual : ∀ i j, b i (B j) = if i = j then 1 else 0)
    {I : Fin k → Fin n} (hI : ¬Function.Injective I)
    (J : Fin k → Fin n) :
    elementaryCovector b I (B ∘ J) = 0 := by
  rw [elementaryCovector_basis_eval B b dual,
    Fin.multiKroneckerDelta_eq_zero_of_not_injective_left hI]

theorem elementaryCovector_basis_eval_eq_zero_of_not_injective_right
    (B : Module.Basis (Fin n) 𝕜 E)
    (b : Module.Basis (Fin n) 𝕜 (E →L[𝕜] 𝕜))
    (dual : ∀ i j, b i (B j) = if i = j then 1 else 0)
    {J : Fin k → Fin n} (hJ : ¬Function.Injective J)
    (I : Fin k → Fin n) :
    elementaryCovector b I (B ∘ J) = 0 := by
  rw [elementaryCovector_basis_eval B b dual,
    Fin.multiKroneckerDelta_eq_zero_of_not_injective_right hJ]

section ElementaryCovectorBasis

variable
  [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
theorem elementaryCovector_linearIndependent
    (B : Module.Basis (Fin n) 𝕜 E)
    (b : Module.Basis (Fin n) 𝕜 (E →L[𝕜] 𝕜))
    (dual : ∀ i j, b i (B j) = if i = j then 1 else 0) :
    LinearIndependent 𝕜
      (fun ι : Fin k ↪o Fin n =>
        elementaryCovector b ι) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc J
  classical
  have heval : (∑ ι : Fin k ↪o Fin n,
      c ι • elementaryCovector b ι) (B ∘ J) = 0 := by
    rw [hc]; rfl
  simp only [ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,
    elementaryCovector_basis_eval B b dual] at heval
  have hkron : ∀ ι : Fin k ↪o Fin n,
      Fin.multiKroneckerDelta (⇑ι) (⇑J) =
        if ι = J then (1 : 𝕜) else 0 := fun ι => by
    split_ifs with h
    · rw [h]
      have := Fin.multiKroneckerDelta_comp_perm (R := 𝕜)
        (RelEmbedding.injective J) (Equiv.refl (Fin k))
      simpa using this
    · exact Fin.multiKroneckerDelta_eq_zero
        (Equiv.Perm.orderEmb_ne_comp_perm h)
  simp only [hkron, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at heval
  rwa [smul_eq_mul, mul_one] at heval

omit [CompleteSpace 𝕜] in
theorem elementaryCovector_span
    (B : Module.Basis (Fin n) 𝕜 E)
    (b : Module.Basis (Fin n) 𝕜 (E →L[𝕜] 𝕜))
    (dual : ∀ i j, b i (B j) = if i = j then 1 else 0)
    (F : E [⋀^Fin k]→L[𝕜] 𝕜) :
    F ∈ Submodule.span 𝕜
      (Set.range (fun ι : Fin k ↪o Fin n =>
        elementaryCovector b ι)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ι => F (B ∘ ι), ?_⟩
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply B.ext_alternating
  intro v hv
  have key : ∀ g : E [⋀^Fin k]→L[𝕜] 𝕜,
      g.toAlternatingMap (fun i => B (v i)) =
        g (B ∘ v) := fun _ => rfl
  simp only [key, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    elementaryCovector_basis_eval B b dual]
  set s := Finset.image v Finset.univ
  have hs_card : s.card = k := by
    rw [Finset.card_image_of_injective _ hv,
      Finset.card_fin]
  set ι₀ := s.orderEmbOfFin hs_card
  have hv_mem : ∀ i, v i ∈ s := fun i =>
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let f : Fin k → Fin k := fun i =>
    (s.orderIsoOfFin hs_card).symm ⟨v i, hv_mem i⟩
  have hf_inj : Function.Injective f := fun a b h => by
    have := congr_arg Subtype.val
      ((s.orderIsoOfFin hs_card).symm.injective h)
    exact hv this
  have hf_bij :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, rfl⟩
  set σ := Equiv.ofBijective f hf_bij
  have hσ : v = ⇑ι₀ ∘ ⇑σ := funext fun i => by
    change v i = s.orderEmbOfFin hs_card
      ((s.orderIsoOfFin hs_card).symm ⟨v i, _⟩)
    have : s.orderEmbOfFin hs_card =
        Subtype.val ∘ (s.orderIsoOfFin hs_card) := by
      ext j; rfl
    rw [this, Function.comp_apply,
      OrderIso.apply_symm_apply]
  have hvanish : ∀ ι : Fin k ↪o Fin n, ι ≠ ι₀ →
      Fin.multiKroneckerDelta (R := 𝕜) (⇑ι) v = 0 := by
    intro ι hne
    rw [hσ, Fin.multiKroneckerDelta_symm (R := 𝕜),
      Fin.multiKroneckerDelta_eq_zero]
    intro τ h; apply hne; apply Equiv.Perm.orderEmb_eq_of_range_eq
    have := congr_arg Set.range h
    simp [Set.range_comp] at this
    exact this.symm
  have hι₀_term :
      Fin.multiKroneckerDelta (R := 𝕜) (⇑ι₀) v =
        (Equiv.Perm.sign σ : 𝕜) := by
    rw [hσ, Fin.multiKroneckerDelta_symm (R := 𝕜),
      Fin.multiKroneckerDelta_comp_perm ι₀.injective]
  have hF_perm : F (B ∘ v) =
      (Equiv.Perm.sign σ : 𝕜) * F (B ∘ ι₀) := by
    conv_lhs => rw [hσ]
    change F ((B ∘ ⇑ι₀) ∘ ⇑σ) = _
    have := F.toAlternatingMap.map_perm (B ∘ ⇑ι₀) σ
    simp only [
      ContinuousAlternatingMap.coe_toAlternatingMap]
      at this
    rw [this, Units.smul_def, zsmul_eq_mul]
  symm; rw [hF_perm, Finset.sum_eq_single ι₀]
  · rw [hι₀_term, mul_comm]
  · intro ι _ hne; rw [hvanish ι hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ ι₀) h

noncomputable def elementaryCovectorBasis
    (B : Module.Basis (Fin n) 𝕜 E) :
    Module.Basis (Fin k ↪o Fin n) 𝕜
      (E [⋀^Fin k]→L[𝕜] 𝕜) :=
  Module.Basis.mk
    (elementaryCovector_linearIndependent B B.cDualBasis B.cDualBasis_apply_self)
    (fun F _ => elementaryCovector_span B B.cDualBasis B.cDualBasis_apply_self F)

@[simp]
theorem elementaryCovectorBasis_apply
    (B : Module.Basis (Fin n) 𝕜 E) (I : Fin k ↪o Fin n) :
    (elementaryCovectorBasis B : Module.Basis (Fin k ↪o Fin n) 𝕜 _) I =
      elementaryCovector B.cDualBasis ↑I := by
  rw [elementaryCovectorBasis, Module.Basis.mk_apply]

theorem finrank_continuousAlternatingMap [FiniteDimensional 𝕜 E] :
    Module.finrank 𝕜 (E [⋀^Fin k]→L[𝕜] 𝕜) =
      (Module.finrank 𝕜 E).choose k := by
  set d := Module.finrank 𝕜 E
  let B : Module.Basis (Fin d) 𝕜 E := Module.finBasis 𝕜 E
  rw [Module.finrank_eq_card_basis
      (elementaryCovectorBasis (k := k) B)]
  rw [Fintype.card_congr
    (Set.powersetCard.ofFinEmbEquiv
      (I := Fin d) (n := k))]
  have h := Set.powersetCard.card
    (α := Fin d) (n := k)
  rw [Nat.card_eq_fintype_card] at h
  simp only [Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  exact h

end ElementaryCovectorBasis

end ContinuousAlternatingMap

end
