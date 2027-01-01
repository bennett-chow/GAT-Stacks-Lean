/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Observation

/-! Similarities on Euclidean orbit spaces and on marked metric correspondences. -/
noncomputable section
open Set Metric
namespace Metric.BallCorrespondence

/-- Transport a pointed correspondence by two similarities with the same positive factor. -/
def mapSimilarities {X Y A B : Type*} [MetricSpace X] [MetricSpace Y]
    [MetricSpace A] [MetricSpace B]
    {x : X} {y : Y} {a : A} {b : B} {R δ c : ℝ} (H : BallCorrespondence x y R δ)
    (f : X ≃ A) (j : Y ≃ B) (hc : 0 < c) (hf : ∀ u v, dist (f u) (f v) = c * dist u v)
    (hj : ∀ u v, dist (j u) (j v) = c * dist u v) (hx : f x = a) (hy : j y = b) :
    BallCorrespondence a b (c*R) (c*δ) where
  rel u v := H.rel (f.symm u) (j.symm v)
  center := by simpa only [← hx,← hy,Equiv.symm_apply_apply] using H.center
  distortion := by
    intro u v w z hp hq
    have h := H.distortion hp hq
    have he := hf (f.symm u) (f.symm w)
    have hd := hj (j.symm v) (j.symm z)
    simp only [Equiv.apply_symm_apply] at he hd
    rw [he,hd,← mul_sub,abs_mul,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left h hc.le
  cover_left := by
    intro u hu
    have h := hf (f.symm u) x
    rw [Equiv.apply_symm_apply,hx] at h
    have hdist : c * dist (f.symm u) x ≤ c*R := h ▸ hu
    obtain ⟨w,hw⟩ := H.cover_left _ (le_of_mul_le_mul_left hdist hc)
    exact ⟨j w,by simpa only [Equiv.symm_apply_apply] using hw⟩
  cover_right := by
    intro v hv
    have h := hj (j.symm v) y
    rw [Equiv.apply_symm_apply,hy] at h
    have hdist : c * dist (j.symm v) y ≤ c*R := h ▸ hv
    obtain ⟨w,hw⟩ := H.cover_right _ (le_of_mul_le_mul_left hdist hc)
    exact ⟨f w,by simpa only [Equiv.symm_apply_apply] using hw⟩
end Metric.BallCorrespondence

namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) [Fintype Γ]

/-- The homothety about the vertex acts on finite orbits by scaling any representative. -/
def orbitDilation (c : ℝ) (x : euclideanOrbitSpace Γ) : euclideanOrbitSpace Γ :=
  orbitProjection Γ (c • (orbitProjection_surjective Γ x).choose)

theorem orbitDilation_proj (c : ℝ) (x : E) :
    orbitDilation Γ c (orbitProjection Γ x) = orbitProjection Γ (c • x) := by
  let w := (orbitProjection_surjective Γ (orbitProjection Γ x)).choose
  have hw : orbitProjection Γ w = orbitProjection Γ x :=
    (orbitProjection_surjective Γ (orbitProjection Γ x)).choose_spec
  obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Γ w x
  rw [hw,dist_self] at hA
  change orbitProjection Γ (c • w) = _
  rw [dist_eq_zero.mp hA.symm,← map_smul,orbitProjection_map]

theorem dist_orbitDilation_le (c : ℝ) (x y : euclideanOrbitSpace Γ) :
    dist (orbitDilation Γ c x) (orbitDilation Γ c y) ≤ |c| * dist x y := by
  obtain ⟨x,rfl⟩ := orbitProjection_surjective Γ x
  obtain ⟨y,rfl⟩ := orbitProjection_surjective Γ y
  obtain ⟨A,h⟩ := exists_dist_orbitProjection_eq Γ x y
  rw [orbitDilation_proj,orbitDilation_proj,h,← orbitProjection_map Γ A (c • y),map_smul]
  simpa only [dist_smul₀,Real.norm_eq_abs] using dist_orbitProjection_le Γ (c • x) (c • A.val y)

def orbitDilationEquiv (c : ℝ) (hc : 0 < c) : euclideanOrbitSpace Γ ≃ euclideanOrbitSpace Γ where
  toFun := orbitDilation Γ c
  invFun := orbitDilation Γ c⁻¹
  left_inv := by
    intro x; obtain ⟨w,rfl⟩ := orbitProjection_surjective Γ x
    simp only [orbitDilation_proj,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  right_inv := by
    intro x; obtain ⟨w,rfl⟩ := orbitProjection_surjective Γ x
    simp only [orbitDilation_proj,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]

theorem dist_orbitDilationEquiv (c : ℝ) (hc : 0 < c) (x y : euclideanOrbitSpace Γ) :
    dist (orbitDilationEquiv Γ c hc x) (orbitDilationEquiv Γ c hc y) = c * dist x y := by
  let e := orbitDilationEquiv Γ c hc
  apply le_antisymm
  · change dist (orbitDilation Γ c x) (orbitDilation Γ c y) ≤ _
    simpa only [abs_of_pos hc] using dist_orbitDilation_le Γ c x y
  have h := dist_orbitDilation_le Γ c⁻¹ (e x) (e y)
  change dist (e.symm (e x)) (e.symm (e y)) ≤ _ at h
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,abs_of_pos (inv_pos.mpr hc),
    ← div_eq_inv_mul] at h
  simpa only [mul_comm (dist x y)] using (le_div_iff₀ hc).mp h

@[simp] theorem orbitDilationEquiv_origin (c : ℝ) (hc : 0 < c) :
    orbitDilationEquiv Γ c hc (orbitProjection Γ 0) = orbitProjection Γ 0 := by
  change orbitDilation Γ c (orbitProjection Γ 0) = _
  rw [orbitDilation_proj,smul_zero]
end DifferentialGeometry.FourManifold
