/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CircleProductNormalForm
import RicciFlow.EtaSignature.TorusPowerCertificate

/-! # Explicit CRT weights and oriented certificates for coprime mixed actions -/

namespace RicciFlow.EtaSignature

open FiniteCyclicSubgroups IndexTheory.SphericalCotangentDefect
open scoped Quaternion

/-- Executable CRT weights reduced to each distinct cyclic carrier's actual order. -/
def circleProductWeights (m : ℕ) [NeZero m] (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (hcop : m.Coprime (Fintype.card G)) :
    CyclicWeights (Multiplicative (ZMod m) × G) := fun s hs =>
  ZMod.unitsMap (by simpa using card_dvd s hs) (ZMod.signedCrtUnit hcop)

/-- Every assigned unit is the same global CRT exponent reduced modulo the carrier order. -/
theorem circleProductWeights_val (m : ℕ) [NeZero m] (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (hcop : m.Coprime (Fintype.card G))
    (s : Finset (Multiplicative (ZMod m) × G)) (hs : s ∈ cyclicCarriers _) :
    (circleProductWeights m G hcop s hs : ZMod s.card) = ZMod.signedCrtExponent hcop := by
  rw [circleProductWeights, ZMod.unitsMap_val, ZMod.signedCrtUnit_val]
  exact ZMod.cast_natCast (by simpa using card_dvd s hs) _

/-- Oriented certificates for every cyclic restriction of the actual mixed action.
The only representation hypothesis is faithfulness of the specified right factor. -/
noncomputable def circleProductCertificates {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (m : ℕ) [NeZero m] (π : G →* unitary ℍ)
    (hπ : Function.Injective π) (hcop : m.Coprime (Fintype.card G)) :
    CyclicCertificates (circleProductAction m π) (circleProductWeights m G hcop) := by
  classical
  intro s hs
  have : NeZero s.card := ⟨(card_pos s hs).ne'⟩
  apply Classical.choice
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := carrierSubgroup s hs)
  let φ := zmodMulEquivOfGenerator hg (card_carrierSubgroup s hs)
  obtain ⟨z, P, hP, hp, hmat⟩ :=
    exists_circleProduct_torusPower m π hcop (φ (Multiplicative.ofAdd 1))
  exact exists_torusPowerCertificate (circleProductAction m π)
    (circleProductAction_free m π hπ hcop) _ φ (ZMod.signedCrtExponent hcop)
    (circleProductWeights m G hcop s hs) (circleProductWeights_val m G hcop s hs)
    z P hP hp hmat

end RicciFlow.EtaSignature
