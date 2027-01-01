/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectedValues

/-! # Semipositive forms through a possibly singular differential -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

/-- A nonnegative symmetric form factors through a given
differential precisely when its diagonal kills the kernel.
The form on the ambient space can be chosen nonnegative
and symmetric even when the rank drops. -/
def nativeDiscNullDescentContract : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] ℝ),
    (∀ u v, B u v = B v u) → (∀ u, 0 ≤ B u u) →
    ((∀ u, D u = 0 → B u u = 0) ↔
      ∃ H : F →L[ℝ] F →L[ℝ] ℝ, (∀ x y, H x y = H y x) ∧ (∀ x, 0 ≤ H x x) ∧
        ∀ u v, B u v = H (D u) (D v))

private lemma vertical_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u) (hp : ∀ u, 0 ≤ B u u)
    (u : E) (hu : B u u = 0) (v : E) : B u v = 0 := by
  have h (t : ℝ) : 0 ≤ B v v + t * (2 * B u v) := by
    have h' := hp (v + t • u)
    rw [map_add B, map_smul B] at h'
    change 0 ≤ B v (v + t • u) + t * B u (v + t • u) at h'
    simp only [map_add, map_smul, smul_eq_mul, hu, hs v u] at h'
    linarith only [h']
  by_contra hn
  have he := h (-(B v v + 1) / (2 * B u v))
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)] at he
  linarith

private lemma lift_differential {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (D : E →L[ℝ] F) :
    ∃ L : F →L[ℝ] E, ∀ u, D (L (D u)) = D u := by
  let f := D.toLinearMap
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g.toContinuousLinearMap, fun u => ?_⟩
  have h : g (f u) = s (f.rangeRestrict u) := LinearMap.congr_fun hg (f.rangeRestrict u)
  change f (g (f u)) = f u
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict u))

/-- The lift need only split the differential on its image.
Vertical differences vanish in each slot separately. -/
theorem native_disc_null_descent : nativeDiscNullDescentContract := by
  intro E F _ _ _ _ _ D B hs hp
  constructor
  · intro h
    obtain ⟨L, hL⟩ := lift_differential D
    have hb (u v : E) : B u v = B (L (D u)) v := by
      have hu : D (u - L (D u)) = 0 := by rw [map_sub, hL, sub_self]
      have he := vertical_pair B hs hp _ (h _ hu) v
      rw [map_sub] at he
      exact sub_eq_zero.mp he
    refine ⟨B.bilinearComp L L, fun x y => hs (L x) (L y), fun x => hp (L x), ?_⟩
    intro u v
    exact (hb u v).trans ((hs _ v).trans ((hb v _).trans (hs _ _)))
  rintro ⟨H, _, _, he⟩ u hu
  rw [he, hu, map_zero]

end DifferentialGeometry.PDE.RicciFlow
end
