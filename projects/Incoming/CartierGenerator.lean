/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the local generators of a Cartier divisor.
-/
import CartierStalk

/-! # Local generators of the fractional ideal -/

noncomputable section
open AlgebraicGeometry
namespace MMPCheck.Projective

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The inverse local equation is a basis over the local ring. -/
theorem stalk_basis [CompactSpace X] (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (x : X) (d : X.functionField) (hd : LocalEquation v x d) :
    ∃ e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] cartierStalk v x,
      (e 1).val = d⁻¹ := by
  let A := X.presheaf.stalk x
  have h : d⁻¹ ∈ cartierStalk v x := by
    rw [cartier_stalk_eq hn v x d hd]
    exact Submodule.subset_span (Set.mem_singleton _)
  let g : cartierStalk v x := ⟨d⁻¹, h⟩
  let f := LinearMap.toSpanSingleton A (cartierStalk v x) g
  have hi : Function.Injective f := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    change a • d⁻¹ = b • d⁻¹ at hval
    rw [Algebra.smul_def, Algebra.smul_def] at hval
    exact IsFractionRing.injective A X.functionField
      (mul_right_cancel₀ (inv_ne_zero hd.1) hval)
  have hs : Function.Surjective f := by
    intro y
    have hy : y.val ∈ Submodule.span A {d⁻¹} :=
      (show cartierStalk v x ≤ Submodule.span A {d⁻¹} from
        (cartier_stalk_eq hn v x d hd).le) y.property
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩, ?_⟩
  change (1 : A) • d⁻¹ = d⁻¹
  rw [one_smul]

/-- When d = a d', the frame 1/d' is a times the frame 1/d. -/
theorem stalk_basis_change {v : X → ℤ} {x : X} {d d' : X.functionField}
    (hd : d ≠ 0) (hd' : d' ≠ 0) {f g : cartierStalk v x}
    (hf : f.val = d⁻¹) (hg : g.val = d'⁻¹) (a : X.presheaf.stalk x)
    (h : d = algebraMap (X.presheaf.stalk x) X.functionField a * d') : g = a • f := by
  apply Subtype.ext
  change g.val = a • f.val
  rw [hg, hf, Algebra.smul_def]
  apply mul_left_cancel₀ hd
  rw [mul_left_comm d, mul_inv_cancel₀ hd, mul_one]
  rw [h, mul_assoc, mul_inv_cancel₀ hd', mul_one]

end MMPCheck.Projective
end
