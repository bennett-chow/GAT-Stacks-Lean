/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscNormalizedLevi
import OriginalDiscChartFactorsSources

/-! # Projective positivity from a local inverse -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

/-- Quantitative Levi positivity of the actual standard
resolution lift. A differentiable left inverse is needed only
as a germ in the ambient coordinate space. -/
def nativeDiscPatchPositivityContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (U : Set E) (b : β), IsOpen U →
      (∀ x ∈ U, nativeDiscRegularPatch 𝒜 i v hv m ε x b) →
      let W := fun x j => nativeDiscPatchEval 𝒜 i m ε (v b)
        (Away.isLocalizationElem (hv b) (hv j)) x
      ∀ x ∈ U, ∀ F : (β → ℂ) → E, DifferentiableAt ℂ F (W x) →
        F ∘ W =ᶠ[𝓝 x] id →
        ∀ u : E, u ≠ 0 →
          let S := fun y => ∑ l, ‖W y l‖ ^ 2
          let L := nativeDiscLevi (Real.log ∘ S) x u
          0 < L ∧ 2 * (∑ l, ‖fderiv ℂ W x u l‖ ^ 2) ≤ (S x) ^ 2 * L

/-- The constant normalized slot contributes the quantitative
gap. An inverse germ rules out exactly the zero image directions. -/
theorem native_disc_patch_positivity : nativeDiscPatchPositivityContract 𝒜 := by
  intro M i β _ v hv E _ _ m ε _ U b hu hr W x hx F hf he u hne S L
  obtain ⟨hw, hb, _⟩ := native_disc_regular_lifts 𝒜 i v hv m ε U b hu hr
  have hW : AnalyticAt ℂ W x := hw x hx
  let d := fderiv ℂ W x u
  have hd : d ≠ 0 := by
    intro h
    apply hne
    have hi := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp x hf hW.differentiableAt, fderiv_id] at hi
    have ht : fderiv ℂ F (W x) d = u := DFunLike.congr_fun hi u
    rw [h, map_zero] at ht
    exact ht.symm
  let P : (β → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj b
  have hc : P ∘ W =ᶠ[𝓝 x] Function.const E (1 : ℂ) :=
    (hu.eventually_mem hx).mono fun y hy => hb y hy
  have hd₀ : d b = 0 := by
    have ht := hc.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp x P.differentiableAt hW.differentiableAt, P.fderiv, fderiv_const] at ht
    exact DFunLike.congr_fun ht u
  let N := fun y : β → ℂ => ∑ l, ‖y l‖ ^ 2
  have hpos (z : β → ℂ) (hz : z ≠ 0) : 0 < N z := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨l, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hl) 2⟩
  have hx' : W x ≠ 0 := by
    intro h
    have h₁ : W x b = 1 := hb x hx
    simp [h] at h₁
  have hlog : ContDiffAt ℝ 2 (Real.log ∘ N) (W x) :=
    (native_disc_log_sum (fun j (y : β → ℂ) => y j) (W x)
      (fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) j).contDiff.contDiffAt)
      ⟨b, by rw [show W x b = 1 from hb x hx]; exact one_ne_zero⟩).1
  have hL : L = nativeDiscLevi (Real.log ∘ N) (W x) d :=
    (native_disc_pullback W (Real.log ∘ N) x hW.contDiffAt hlog).2 u
  have hbound : 2 * N d ≤ (S x) ^ 2 * L := by
    rw [hL]
    exact (native_disc_normalized_levi (W x) d (hpos _ hx')).2 b (hb x hx) hd₀
  exact ⟨pos_of_mul_pos_right ((mul_pos (by norm_num) (hpos d hd)).trans_le hbound)
    (sq_nonneg _), hbound⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_patch_positivity))

end DifferentialGeometry.PDE.RicciFlow
end
