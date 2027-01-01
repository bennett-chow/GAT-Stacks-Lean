/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscDivisorLocus

/-! # Evaluation of projected regular functions at resolution points -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u

/-- On the inverse image of an affine chart evaluate all
sections using the given resolution points. Identify the
kernel with the actual point and preserve complex scalars. -/
def nativeDiscProjectedValuesContract : Prop :=
  ∀ {M X : Scheme.{u}} (p : M ⟶ X) {Y : Type*} (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (b : ℂ →+* Γ(X, ⊤)),
    (∀ y a, ε y (M.presheaf.germ (p ⁻¹ᵁ ⊤) (m y) (by simp) (p.app ⊤ (b a))) = a) →
    ∀ (V : X.Opens) (hV : IsAffineOpen V) [Algebra ℂ Γ(X, V)],
    (∀ a, algebraMap ℂ Γ(X, V) a = X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (b a)) →
    ∀ y₀, p (m y₀) ∈ V →
    ∃ e : Y → Γ(X, V) →ₐ[ℂ] ℂ, ∀ y (hy : p (m y) ∈ V),
      (∀ f, e y f = ε y (M.presheaf.germ (p ⁻¹ᵁ V) (m y) hy (p.app V f))) ∧
      hV.fromSpec ⟨RingHom.ker (e y), RingHom.ker_isPrime (e y)⟩ = p (m y)

/-- Evaluate after the local pullback on stalks. The choice
outside the chart is never used in the kernel calculation. -/
theorem native_disc_projected_values : nativeDiscProjectedValuesContract := by
  classical
  intro M X p Y m ε _ b hb V hV _ ha y₀ hy₀
  let E (y : Y) (hy : p (m y) ∈ V) : Γ(X, V) →+* ℂ :=
    ((ε y).comp (p.stalkMap (m y)).hom).comp (X.presheaf.germ V (p (m y)) hy).hom
  have hs (y) (hy : p (m y) ∈ V) (a : ℂ) :
      E y hy (algebraMap ℂ Γ(X, V) a) = algebraMap ℂ ℂ a := by
    change ε y (p.stalkMap (m y) (X.presheaf.germ V (p (m y)) hy
      (algebraMap ℂ Γ(X, V) a))) = a
    rw [ha, X.presheaf.germ_res_apply, p.germ_stalkMap_apply]
    exact hb y a
  let A (y) (hy : p (m y) ∈ V) : Γ(X, V) →ₐ[ℂ] ℂ :=
    { E y hy with commutes' := hs y hy }
  let e (y) := if h : p (m y) ∈ V then A y h else A y₀ hy₀
  refine ⟨e, fun y hy => ?_⟩
  have he : e y = A y hy := dite_eq_left hy
  constructor
  · intro f
    rw [he]
    exact congrArg (ε y) (p.germ_stalkMap_apply V (m y) hy f)
  let t : V := ⟨p (m y), hy⟩
  have hk : (⟨RingHom.ker (e y), RingHom.ker_isPrime (e y)⟩ :
      PrimeSpectrum Γ(X, V)) = hV.primeIdealOf t := by
    apply PrimeSpectrum.ext
    ext f
    apply not_iff_not.mp
    change e y f ≠ 0 ↔ f ∉ (hV.primeIdealOf t).asIdeal
    rw [he]
    change ε y ((p.stalkMap (m y)).hom (X.presheaf.germ V (p (m y)) hy f)) ≠ 0 ↔
      f ∉ (hV.primeIdealOf t).asIdeal
    rw [← isUnit_iff_ne_zero, isUnit_map_iff, isUnit_map_iff,
      ← X.mem_basicOpen _ (p (m y)) hy]
    exact (native_disc_scheme_graph p).1 V hV t f
  rw [hk]
  exact hV.fromSpec_primeIdealOf t

end DifferentialGeometry.PDE.RicciFlow
end
