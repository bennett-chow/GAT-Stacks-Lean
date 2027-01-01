/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.UniformTorusCertificates

/-! # Full cyclic defect sums for a uniform positive torus exponent -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect
open scoped Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

/-- Positive generator frames give the full sum on any actual cyclic subgroup.
The subgroup order alone determines the sum here because the exponent is fixed
by the specified representation's matrix equations. -/
theorem subgroupDefectSum_eq_uniform_dedekind
    {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1)
    {N Q : ℕ} (hN : Fintype.card G ∣ N) (q : (ZMod N)ˣ)
    (hq : (q : ZMod N) = Q)
    (hnormal : ∀ g : G, ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ),
      Pᵀ * P = 1 ∧ P.det = 1 ∧
        standardMatrix (ρ g).toLinearEquiv.toLinearMap =
          P * torusMatrix z (z ^ Q) * Pᵀ)
    (H : Subgroup G) [Fintype H] [IsCyclic H] :
    subgroupDefectSum ρ H = 4 * Nat.card H *
      (DedekindSum.dedekindSumRat (Q : ℤ) (Nat.card H) : ℝ) := by
  classical
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  have hd : Nat.card H ∣ N := H.card_subgroup_dvd_card.trans
    (by simpa only [Nat.card_eq_fintype_card] using hN)
  let w : (ZMod (Nat.card H))ˣ := ZMod.unitsMap hd q
  have hw : (w : ZMod (Nat.card H)) = Q := by
    rw [show (w : ZMod (Nat.card H)) = _ from ZMod.unitsMap_val hd q, hq]
    exact ZMod.cast_natCast hd _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  let φ := zmodMulEquivOfGenerator hg rfl
  obtain ⟨z, P, hP, hp, hmat⟩ := hnormal (φ (Multiplicative.ofAdd 1))
  obtain ⟨c⟩ := exists_torusPowerCertificate ρ hfree H φ Q w hw z P hP hp hmat
  rw [c.defect_sum_eq]
  have he : DedekindSum.dedekindSumRat (w.val.val : ℤ) (Nat.card H) =
      DedekindSum.dedekindSumRat (Q : ℤ) (Nat.card H) := by
    apply DedekindSum.dedekindSumRat_congr
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hw
  rw [he]

end RicciFlow.EtaSignature
