/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralCyclicProduct
import RicciFlow.EtaSignature.CircleProductEta
import RicciFlow.EtaSignature.ActionEquivalence
import RicciFlow.EtaSignature.UniformTorusCertificates

/-! # Internal certificates and exact eta for the remaining tetrahedral full products

The parameter `m` specifies the normalized odd product: the actual left order
is `m` or `2m`. Its existing rational evaluator remains executable. The actual
effective quotient retains classical finite instances.
-/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect
open scoped Matrix

variable (n m : ℕ) [NeZero n] [NeZero m]
  (hcop : m.Coprime (Fintype.card BinaryTetrahedral.Group)) (hn : n = m ∨ n = 2 * m)

include hcop hn in
/-- Reindexing the actual matrices gives the accepted normalized-product defect. -/
theorem cotangentDefect_tetrahedralCyclicProduct_eq :
    cotangentDefect (tetrahedralCyclicAction n ⊤) =
      cotangentDefect (circleProductAction m BinaryTetrahedral.representation) := by
  obtain ⟨e, he, _⟩ := exists_tetrahedralCyclicProduct_equiv n m hcop hn
  have h : tetrahedralCyclicAction n ⊤ =
      (circleProductAction m BinaryTetrahedral.representation).comp e.toMonoidHom := by
    apply MonoidHom.ext
    intro g
    exact (he g).symm
  rw [h]
  exact cotangentDefect_comp_equiv _ _

include hn in
/-- Positive torus normal forms are transported from the specified actual product matrices. -/
theorem exists_tetrahedralCyclicProduct_torusPower (g : TetrahedralCyclicEffective n ⊤) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (tetrahedralCyclicAction n ⊤ g).toLinearEquiv.toLinearMap =
        P * torusMatrix z (z ^ ZMod.signedCrtExponent hcop) * Pᵀ := by
  obtain ⟨e, he, _⟩ := exists_tetrahedralCyclicProduct_equiv n m hcop hn
  rw [← he g]
  exact exists_circleProduct_torusPower m BinaryTetrahedral.representation hcop (e g)

/-- Internal residue data on the actual effective group, with classical enumeration. -/
noncomputable def tetrahedralCyclicProductWeights :
    CyclicWeights (TetrahedralCyclicEffective n ⊤) :=
  uniformCyclicWeights _ (dvd_of_eq (by
    simpa only [Nat.card_eq_fintype_card, BinaryTetrahedral.card] using
      tetrahedralCyclicProduct_card n m hcop hn)) (ZMod.signedCrtUnit hcop)

/-- Actual generator and positive-frame certificates, with no defect or eta fields. -/
noncomputable def tetrahedralCyclicProductCertificates :
    CyclicCertificates (tetrahedralCyclicAction n ⊤)
      (tetrahedralCyclicProductWeights n m hcop hn) :=
  uniformTorusCertificates _ (tetrahedralCyclicProduct_free n m hcop hn) _
    (ZMod.signedCrtUnit hcop) rfl (exists_tetrahedralCyclicProduct_torusPower n m hcop hn)

include hn in
/-- The unchanged executable evaluator gives the intrinsic defect of the actual effective action. -/
theorem cotangentDefect_tetrahedralCyclicProduct_eq_evaluator :
    cotangentDefect (tetrahedralCyclicAction n ⊤) =
      (circleProductEta m BinaryTetrahedral.Group hcop : ℝ) := by
  rw [cotangentDefect_tetrahedralCyclicProduct_eq n m hcop hn,
    circleProductEta_eq_cotangentDefect m BinaryTetrahedral.representation
      BinaryTetrahedral.representation_injective hcop]

/-- The actual quotient's internal certificate evaluation equals the executable normalized value. -/
theorem rationalEta_tetrahedralCyclicProductWeights :
    rationalEta (tetrahedralCyclicProductWeights n m hcop hn) =
      circleProductEta m BinaryTetrahedral.Group hcop := by
  have h := rationalEta_eq_cotangentDefect _ _ (tetrahedralCyclicProductCertificates n m hcop hn)
  rw [cotangentDefect_tetrahedralCyclicProduct_eq_evaluator n m hcop hn] at h
  exact_mod_cast h

end RicciFlow.EtaSignature
