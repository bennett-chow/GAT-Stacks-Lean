import IndexTheory.DeRham.SSetCohomologyMap

/-! # Degree-two commutativity of real simplicial cup products -/

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u
variable {X Y : SSet.{u}}

def ssetCupCommCochainTwo (f g : SSetCochain X 2) : SSetCochain X 3 := fun σ =>
  f (X.δ 2 σ) * g (X.δ 0 σ) - f (X.δ 1 σ) * g (X.δ 3 σ)

theorem ssetCupCommCochainTwo_pullback (φ : X ⟶ Y) (f g : SSetCochain Y 2) :
    ssetCupCommCochainTwo (ssetCochainPullback φ 2 f) (ssetCochainPullback φ 2 g) =
      ssetCochainPullback φ 3 (ssetCupCommCochainTwo f g) := by
  funext σ
  have h (i : Fin 4) : φ.app _ (X.δ i σ) = Y.δ i (φ.app _ σ) :=
    congrArg (fun F => F σ) (φ.naturality (SimplexCategory.δ i).op)
  simp only [ssetCupCommCochainTwo, ssetCochainPullback_apply, h]

theorem ssetCupCommCochainTwo_pullback_eq_zero_left (φ : X ⟶ Y) (f g : SSetCochain Y 2)
    (hf : ssetCochainPullback φ 2 f = 0) :
    ssetCochainPullback φ 3 (ssetCupCommCochainTwo f g) = 0 := by
  rw [← ssetCupCommCochainTwo_pullback, hf]
  funext σ
  simp [ssetCupCommCochainTwo]

theorem ssetCupCommCochainTwo_pullback_eq_zero_right (φ : X ⟶ Y) (f g : SSetCochain Y 2)
    (hg : ssetCochainPullback φ 2 g = 0) :
    ssetCochainPullback φ 3 (ssetCupCommCochainTwo f g) = 0 := by
  rw [← ssetCupCommCochainTwo_pullback, hg]
  funext σ
  simp [ssetCupCommCochainTwo]

theorem ssetCupCommCochainTwo_coboundary (f g : SSetCochain X 2)
    (hf : ssetCoboundary X 2 f = 0) (hg : ssetCoboundary X 2 g = 0) :
    ssetCoboundary X 3 (ssetCupCommCochainTwo f g) =
      ssetCupTo 4 rfl f g - ssetCupTo 4 rfl g f := by
  funext σ
  have hf1 := congrFun hf (X.δ 1 σ)
  have hf2 := congrFun hf (X.δ 2 σ)
  have hf3 := congrFun hf (X.δ 3 σ)
  have hg0 := congrFun hg (X.δ 0 σ)
  have hg4 := congrFun hg (X.δ 4 σ)
  have h00 := SSet.δ_comp_δ_apply (S := X) (i := (0 : Fin 4)) (j := 0) (by decide) σ
  have h01 := SSet.δ_comp_δ_apply (S := X) (i := (0 : Fin 4)) (j := 1) (by decide) σ
  have h02 := SSet.δ_comp_δ_apply (S := X) (i := (0 : Fin 4)) (j := 2) (by decide) σ
  have h03 := SSet.δ_comp_δ_apply (S := X) (i := (0 : Fin 4)) (j := 3) (by decide) σ
  have h11 := SSet.δ_comp_δ_apply (S := X) (i := (1 : Fin 4)) (j := 1) (by decide) σ
  have h12 := SSet.δ_comp_δ_apply (S := X) (i := (1 : Fin 4)) (j := 2) (by decide) σ
  have h13 := SSet.δ_comp_δ_apply (S := X) (i := (1 : Fin 4)) (j := 3) (by decide) σ
  have h22 := SSet.δ_comp_δ_apply (S := X) (i := (2 : Fin 4)) (j := 2) (by decide) σ
  have h23 := SSet.δ_comp_δ_apply (S := X) (i := (2 : Fin 4)) (j := 3) (by decide) σ
  have h33 := SSet.δ_comp_δ_apply (S := X) (i := (3 : Fin 4)) (j := 3) (by decide) σ
  have front : ssetSub σ 0 2 (by decide) = X.δ 3 (X.δ 4 σ) := by
    have h4 := δ_last_ssetSub σ 0 3 (by decide)
    have h3 := δ_last_ssetSub σ 0 2 (by decide)
    rw [ssetSub_zero_self] at h4
    rw [← h4] at h3
    exact h3.symm
  have back : ssetSub σ 2 2 (by decide) = X.δ 0 (X.δ 0 σ) := by
    have h0 := δ_zero_ssetSub σ 0 3 (by decide)
    have h1 := δ_zero_ssetSub σ 1 2 (by decide)
    rw [ssetSub_zero_self] at h0
    rw [← h0] at h1
    exact h1.symm
  norm_num [ssetCoboundary_apply, Fin.sum_univ_succ, ssetCupCommCochainTwo,
    ssetCupTo_apply, front, back, Pi.sub_apply] at hf1 hf2 hf3 hg0 hg4 ⊢
  norm_num at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  simp only [h00, h01, h02, h03, h11, h12, h13, h22, h23, h33]
    at hf1 hf2 hf3 hg0 hg4 ⊢
  linear_combination
    -g (X.δ 3 (X.δ 0 σ)) * hf2 + g (X.δ 3 (X.δ 3 σ)) * hf1 +
    g (X.δ 0 (X.δ 0 σ)) * hf3 - f (X.δ 1 (X.δ 1 σ)) * hg4 -
    f (X.δ 2 (X.δ 2 σ)) * hg0


/-- Cup products of degree-two real cohomology classes commute. -/
theorem ssetCohomologyCup_comm_two (x y : ssetCohomology X 2) :
    ssetCohomologyCup X 2 2 4 rfl x y = ssetCohomologyCup X 2 2 4 rfl y x := by
  obtain ⟨f, rfl⟩ := ssetCocycleClass_surjective 2 x
  obtain ⟨g, rfl⟩ := ssetCocycleClass_surjective 2 y
  rw [ssetCohomologyCup_ssetCocycleClass, ssetCohomologyCup_ssetCocycleClass]
  apply (ssetCocycleClass_eq_iff 3 _ _).mpr
  refine ⟨ssetCupCommCochainTwo f.val g.val, ?_⟩
  exact (ssetCupCommCochainTwo_coboundary f.val g.val f.property g.property).symm

end IndexTheory.DeRham
