import TauCeti.Analysis.Normed.Module.Alternating.Alternatization

/-! The original permutation-average projection, distinguished from the pinned permutation sum. -/

noncomputable section
open scoped BigOperators
variable {𝕜 ι F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

private theorem norm_original_alternatization_le
    (f : ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) :
    ‖ContinuousMultilinearMap.alternatization f‖ ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) * ‖f‖ := by
  simpa only [Fintype.card_perm] using ContinuousMultilinearMap.norm_alternatization_le f

noncomputable def ContinuousMultilinearMap.normalizedAlternatizationCLM :
    (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) →L[𝕜]
    (F₁ [⋀^ι]→L[𝕜] F₂) :=
  LinearMap.mkContinuous
    { toFun := fun f => (↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹ •
        ContinuousMultilinearMap.alternatization f
      map_add' := by
        intro f g
        ext v
        rw [show ContinuousMultilinearMap.alternatization (f + g) =
            ContinuousMultilinearMap.alternatization f +
              ContinuousMultilinearMap.alternatization g from
          (ContinuousMultilinearMap.alternatization.map_add f g)]
        rw [smul_add]
      map_smul' := by
        intro c f
        have hlin : ContinuousMultilinearMap.alternatization (c • f) =
            c • ContinuousMultilinearMap.alternatization f := by
          ext v
          rw [ContinuousMultilinearMap.alternatization_apply_apply]
          simp only [_root_.smul_apply]
          rw [ContinuousAlternatingMap.smul_apply,
            ContinuousMultilinearMap.alternatization_apply_apply,
            Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
        ext v
        simp only [ContinuousAlternatingMap.smul_apply, hlin]
        exact smul_comm ((↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹) c
          (ContinuousMultilinearMap.alternatization f v) }
    (‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹‖ * Fintype.card (Equiv.Perm ι))
    (by
      intro f
      calc
        ‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹ • ContinuousMultilinearMap.alternatization f‖
            ≤ ‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹‖ *
                ‖ContinuousMultilinearMap.alternatization f‖ :=
              norm_smul_le (r := (↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹)
                (x := ContinuousMultilinearMap.alternatization f)
        _ ≤ ‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹‖ *
                ((Fintype.card (Equiv.Perm ι) : ℝ) * ‖f‖) := by
          exact mul_le_mul_of_nonneg_left (norm_original_alternatization_le f) (norm_nonneg _)
        _ = (‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹‖ * Fintype.card (Equiv.Perm ι)) * ‖f‖ := by
          ring)

theorem ContinuousMultilinearMap.normalizedAlternatizationCLM_eq_inv_factorial_smul :
    (normalizedAlternatizationCLM :
      ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂ →L[𝕜] F₁ [⋀^ι]→L[𝕜] F₂) =
      ((Fintype.card ι).factorial : 𝕜)⁻¹ • alternatizationCLM := by
  ext f v
  simp only [normalizedAlternatizationCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.card_perm, _root_.smul_apply,
    alternatizationCLM_apply]

theorem ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap
    [NeZero ((Fintype.card ι).factorial : 𝕜)] (L : F₁ [⋀^ι]→L[𝕜] F₂) :
    normalizedAlternatizationCLM L.toContinuousMultilinearMap = L := by
  rw [normalizedAlternatizationCLM_eq_inv_factorial_smul, _root_.smul_apply]
  exact L.inv_factorial_smul_alternatizationCLM

theorem ContinuousMultilinearMap.normalizedAlternatizationCLM_compContinuousLinearMap
    {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁']
    (f : ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) (A : F₁' →L[𝕜] F₁) :
    normalizedAlternatizationCLM (f.compContinuousLinearMap (fun _ => A)) =
      (normalizedAlternatizationCLM f).compContinuousLinearMap A := by
  ext v
  simp only [normalizedAlternatizationCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp only [ContinuousAlternatingMap.smul_apply]
  rw [ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
