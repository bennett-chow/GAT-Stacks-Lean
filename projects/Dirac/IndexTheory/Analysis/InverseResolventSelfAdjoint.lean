import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic

/-! # Self-adjoint inverses of bounded injective self-adjoint operators -/
noncomputable section
open scoped RealInnerProductSpace

namespace IndexTheory.Analysis
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem inverse_domain (R : V →L[ℝ] V) :
    (R.toLinearMap.toPMap ⊤).inverse.domain = R.range := by
  rw [LinearPMap.inverse_domain]
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩

omit [CompleteSpace V] in
private theorem inverse_apply (R : V →L[ℝ] V) (hi : Function.Injective R)
    (x : V) (hx : R x ∈ (R.toLinearMap.toPMap ⊤).inverse.domain) :
    (R.toLinearMap.toPMap ⊤).inverse ⟨R x, hx⟩ = x := by
  have hker : (R.toLinearMap.toPMap ⊤).ker = ⊥ := by
    rw [LinearMap.toPMap_ker, LinearMap.ker_eq_bot.mpr hi, inf_bot_eq]
  exact LinearPMap.inverse_apply_eq hker (x := ⟨x, Submodule.mem_top⟩) rfl

/-- Subtracting a real scalar from the inverse of a bounded injective
self-adjoint operator gives a self-adjoint partial linear operator. -/
theorem isSelfAdjoint_vadd_inverse (R : V →L[ℝ] V)
    (hs : IsSelfAdjoint R) (hi : Function.Injective R) (c : ℝ) :
    IsSelfAdjoint (((-c) • (LinearMap.id : V →ₗ[ℝ] V)) +ᵥ
      (R.toLinearMap.toPMap ⊤).inverse) := by
  let A := ((-c) • (LinearMap.id : V →ₗ[ℝ] V)) +ᵥ
    (R.toLinearMap.toPMap ⊤).inverse
  have hsym (u v : V) : ⟪R u, v⟫ = ⟪u, R v⟫ := hs.isSymmetric u v
  have hdom : A.domain = R.range := inverse_domain R
  have hdense : Dense (A.domain : Set V) := by
    rw [hdom, Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, hs.isSymmetric.orthogonal_range]
    exact LinearMap.ker_eq_bot.mpr hi
  have happly (x : V) (hx : R x ∈ A.domain) :
      A ⟨R x, hx⟩ = (-c) • R x + x := by
    change (-c) • R x + (R.toLinearMap.toPMap ⊤).inverse ⟨R x, hx⟩ = _
    rw [inverse_apply R hi]
  have hformal : A.IsFormalAdjoint A := by
    intro x y
    obtain ⟨u, hu⟩ := (show (x : V) ∈ R.range by rw [← hdom]; exact x.property)
    obtain ⟨v, hv⟩ := (show (y : V) ∈ R.range by rw [← hdom]; exact y.property)
    have hx : x = ⟨R u, hu ▸ x.property⟩ := Subtype.ext hu.symm
    have hy : y = ⟨R v, hv ▸ y.property⟩ := Subtype.ext hv.symm
    rw [hx, hy, happly, happly]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [hsym u v]
  have hle : A ≤ A.adjoint := hformal.le_adjoint hdense
  have hreverse : A.adjoint.domain ≤ A.domain := by
    intro y hy
    let z := A.adjoint ⟨y, hy⟩
    have heq : R (z + c • y) = y := by
      apply ext_inner_right ℝ
      intro x
      have hx : R x ∈ A.domain := by rw [hdom]; exact ⟨x, rfl⟩
      have htest := (LinearPMap.adjoint_isFormalAdjoint hdense) ⟨y, hy⟩ ⟨R x, hx⟩
      rw [happly] at htest
      change ⟪z, R x⟫ = _ at htest
      rw [hsym (z + c • y) x]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right] at htest ⊢
      linarith
    rw [hdom]
    exact ⟨z + c • y, heq⟩
  change A.adjoint = A
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hreverse)).symm

end IndexTheory.Analysis
