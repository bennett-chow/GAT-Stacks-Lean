/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPoleCharts
import OriginalDiscInverseWeightSources

/-! # Smoothness of the actual normalized row formula -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- The normalized formula gives smoothness even at common
zeros. Only the logarithm requires a positive center value. -/
def nativeDiscSmoothWeightContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β L ι : Type*}
    [Fintype β] [Fintype L] [Fintype ι] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {N : ℕ} (g : L → ι → A) (hg : ∀ r j, g r j ∈ 𝒜 N)
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β) (q : E → ℝ) (C : ℝ), 0 < C →
      nativeDiscRegularPatch 𝒜 i v hv m ε x b →
      (∀ y (hy : i (m y) ∈ Proj.basicOpen 𝒜 (v b)),
        let F := fun r j => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv b) hy (hg r j)
        let z := fun k => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv b) hy (hv k)
        q y = (∑ r, ∑ j, ‖F r j‖ ^ 2) / (C * (∑ k, ‖z k‖ ^ 2) ^ N)) →
      ContDiffAt ℝ ∞ q x ∧ (0 < q x → ∀ κ : ℝ, ContDiffAt ℝ ∞ (fun y => κ * Real.log (q y)) x)

/-- The selected base coordinate keeps the denominator
nonzero. No positivity of the numerator is used for q. -/
theorem native_disc_smooth_weight : nativeDiscSmoothWeightContract 𝒜 := by
  intro M i β L ι _ _ _ v hv ha N g hg E _ _ m ε _ x b q C hC h hq
  let T := nativeDiscPatchEval 𝒜 i m ε (v b)
  let F := fun r j => T (Away.isLocalizationElem (hv b) (hg r j))
  let z := fun k => T (Away.isLocalizationElem (hv b) (hv k))
  let s := fun y => ∑ r, ∑ j, ‖F r j y‖ ^ 2
  let t := fun y => ∑ k, ‖z k y‖ ^ 2
  have hs : ContDiffAt ℝ ∞ s x := by
    refine ContDiffAt.sum fun r _ => ContDiffAt.sum fun j _ => ?_
    have hF : ContDiffAt ℂ ∞ (F r j) x := native_disc_pole_charts 𝒜 i v hv ha m ε x b h _
    exact (hF.restrict_scalars ℝ).norm_sq ℂ
  have ht : ContDiffAt ℝ ∞ t x :=
    ContDiffAt.sum fun k _ => ((h.2.2 k).restrict_scalars ℝ).norm_sq ℂ
  have hx := h.1.self_of_nhds
  have hz : z b x ≠ 0 := by
    simp only [z, T, nativeDiscPatchEval, dite_eq_left hx]
    exact (native_disc_row_value 𝒜 i (m x) (ε x) (hv b) hx (hv b) Nat.one_pos).1.mpr hx
  have hp : 0 < t x :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨b, Finset.mem_univ _, by positivity⟩
  have hd : ContDiffAt ℝ ∞ q x := by
    have hd' := hs.div (contDiffAt_const.mul (ht.pow N)) (mul_pos hC (pow_pos hp N)).ne'
    apply hd'.congr_of_eventuallyEq
    filter_upwards [h.1] with y hy
    change q y = s y / (C * t y ^ N)
    simp only [s, t, F, z, T, nativeDiscPatchEval, dite_eq_left hy]
    exact hq y hy
  exact ⟨hd, fun hpos _ => contDiffAt_const.mul (hd.log hpos.ne')⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_smooth_weight))

end DifferentialGeometry.PDE.RicciFlow
end
