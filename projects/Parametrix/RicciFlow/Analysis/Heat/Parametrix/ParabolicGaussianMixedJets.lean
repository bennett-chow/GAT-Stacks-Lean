/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.ParabolicGaussianTensor
import RicciFlow.Analysis.Calculus.ParabolicJetDirections

/-! # Sharp actual mixed spatial and time Gaussian derivative estimates -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
open RicciFlow.Analysis.Calculus
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every actual mixed tensor derivative has half-power spatial losses and
full-power temporal losses. Both time directions may vary independently.
The same bound covers every choice of spatial and temporal direction vectors. -/
theorem exists_gaussian_mixed_jet_bound (a M : ℝ) (hM : 0 ≤ M) (k l : ℕ) :
    ∃ C > 0, ∀ (U : Set ((E × ℝ) × ℝ)), IsOpen U →
      ∀ (S A : ((E × ℝ) × ℝ) → ℝ),
      ContDiffOn ℝ (k + l) S U → ContDiffOn ℝ (k + l) A U →
      (∀ z ∈ U, 0 < z.2) → ∀ x ∈ U, x.2 ≤ 1 → 0 ≤ S x →
      ‖iteratedFDeriv ℝ 1 S x‖ ≤ M * Real.sqrt (S x) →
      (∀ i, 2 ≤ i → i ≤ k + l → ‖iteratedFDeriv ℝ i S x‖ ≤ M) →
      (∀ i, i ≤ k + l → ‖iteratedFDeriv ℝ i A x‖ ≤ M) →
      ∀ (v : Fin k → E) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l)
        (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) x)
        ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)‖ ≤
        C * x.2 ^ (a - (k : ℝ) / 2 - l) * Real.exp (-S x / (2 * x.2)) *
          (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  obtain ⟨C, hC, hb⟩ := exists_parabolic_gaussian_tensor_bound (E := E) a M hM (k + l)
  refine ⟨C, hC, ?_⟩
  intro U hU S A hS hA htime x hx hx1 hS0 hfirst hSj hAj v w σ
  let h := x.2
  have hh : 0 < h := htime x hx
  let T := parabolicDilation (E := E) h
  let y := parabolicUndilation h x
  let F := fun z : (E × ℝ) × ℝ => z.2 ^ a * Real.exp (-S z / z.2) * A z
  let u := (Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ
  have hf : ContDiffOn ℝ (k + l) F U :=
    ((contDiffOn_snd.rpow_const_of_ne (fun z hz => (htime z hz).ne')).mul
      ((hS.neg.div contDiffOn_snd (fun z hz => (htime z hz).ne')).exp)).mul hA
  have hTy : T y = x := parabolicDilation_undilation hh x
  have hmem : T y ∈ U := hTy.symm ▸ hx
  have he : (iteratedFDeriv ℝ (k + l) F x) u =
      (iteratedFDeriv ℝ (k + l) (F ∘ T) y) (fun i => parabolicUndilation h (u i)) := by
    rw [iteratedFDeriv_comp_clm_on T hU hf hmem le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hTy]
    congr 1
    funext i
    exact (parabolicDilation_undilation hh (u i)).symm
  change ‖(iteratedFDeriv ℝ (k + l) F x) u‖ ≤ _
  rw [he]
  have heval := (iteratedFDeriv ℝ (k + l) (F ∘ T) y).le_opNorm
    (fun i => parabolicUndilation h (u i))
  apply heval.trans
  have hbound := hb U hU S A hS hA htime x hx hx1 hS0 hfirst hSj hAj
  have hp := mul_le_mul_of_nonneg_right hbound
    (show 0 ≤ ∏ i, ‖parabolicUndilation h (u i)‖ from Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hprod : (∏ i, ‖parabolicUndilation h (u i)‖) =
      (Real.sqrt h)⁻¹ ^ k * h⁻¹ ^ l * (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
    dsimp only [u, Function.comp_apply]
    rw [Equiv.prod_comp σ (fun i => ‖parabolicUndilation h
      (Fin.append (fun j => ((v j, 0), 0))
        (fun j => (((0 : E), (w j).1), (w j).2)) i)‖)]
    exact prod_norm_parabolicUndilation_append hh k l v w
  apply hp.trans_eq
  rw [hprod]
  change C * h ^ a * Real.exp (-S x / (2 * h)) *
      ((Real.sqrt h)⁻¹ ^ k * h⁻¹ ^ l * (∏ i, ‖v i‖) * (∏ i, ‖w i‖)) =
    C * h ^ (a - (k : ℝ) / 2 - l) * Real.exp (-S x / (2 * h)) *
      (∏ i, ‖v i‖) * (∏ i, ‖w i‖)
  rw [← parabolic_weight_identity hh a k l]
  ring

end HeatParametrix
