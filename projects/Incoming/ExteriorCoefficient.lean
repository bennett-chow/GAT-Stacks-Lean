/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the canonical line with the differential minors.
-/
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Kaehler.Basic

/-! # The image of the exterior power of the module of differentials

In the incoming application A is a local ring and K the rational field.
The image in the rational line is unchanged by torsion in the source.
The statement also permits transport from K to the field of a model.
-/

noncomputable section

open Module KaehlerDifferential

namespace MMPCheck.Projective

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K]
    (A : Type*) [CommRing A] [Algebra k A] [Algebra A K] [Algebra A L]
    [IsScalarTower k A K] {n : ℕ}

/-- Write a top wedge of local differentials as a coefficient in the
rational frame Q, then transport the coefficient by e. -/
def exteriorCoefficient (Q : Basis (Fin n) K (KaehlerDifferential k K))
    (e : K ≃ₐ[A] L) : (⋀[A]^n (KaehlerDifferential k A)) →ₗ[A] L :=
  let t : AlternatingMap A (KaehlerDifferential k K) K (Fin n) :=
    ⟨Q.det.toMultilinearMap.restrictScalars A, Q.det.map_eq_zero_of_eq'⟩
  exteriorPower.alternatingMapLinearEquiv
    (e.toLinearMap.compAlternatingMap (t.compLinearMap (KaehlerDifferential.map k k A K)))

/-- The coefficients of the exact wedges already span the full image.
In particular the rational top form gives a generator of the image
precisely when its coefficient generates the determinant lattice. -/
theorem exterior_coefficient_range (Q : Basis (Fin n) K (KaehlerDifferential k K))
    (e : K ≃ₐ[A] L) :
    LinearMap.range (exteriorCoefficient A Q e) =
      Submodule.span A (Set.range (fun u : Fin n → A =>
        e (Q.det fun j => D k K (algebraMap A K (u j))))) := by
  let F := exteriorCoefficient A Q e
  let W := exteriorPower.ιMulti A n (M := KaehlerDifferential k A)
  have hspan : Submodule.span A (W '' {v | Set.range v ⊆ Set.range (D k A)}) = ⊤ :=
    exteriorPower.ιMulti_span_of_span A n (KaehlerDifferential k A)
      (KaehlerDifferential.span_range_derivation k A)
  have hvalue (u : Fin n → A) :
      F (W (fun j => D k A (u j))) = e (Q.det fun j => D k K (algebraMap A K (u j))) := by
    unfold F W exteriorCoefficient
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change e (Q.det fun j => KaehlerDifferential.map k k A K (D k A (u j))) = _
    simp only [KaehlerDifferential.map_D]
  rw [← Submodule.map_top, ← hspan, Submodule.map_span]
  apply congrArg (Submodule.span A)
  ext z
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    choose u hu using fun j => hv (Set.mem_range_self j)
    refine ⟨u, ?_⟩
    exact (hvalue u).symm.trans (congrArg (fun a => F (W a)) (funext hu))
  · rintro ⟨u, rfl⟩
    refine ⟨_, ⟨fun j => D k A (u j), ?_, rfl⟩, hvalue u⟩
    rintro _ ⟨j, rfl⟩
    exact Set.mem_range_self _

end MMPCheck.Projective
end
