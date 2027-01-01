/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRootDisplacement
import OriginalLeadingRootSources

/-! # Frequent simultaneous repair from the contracted ideal -/
noncomputable section
open scoped Topology
namespace DifferentialGeometry.PDE.RicciFlow
open Polynomial

open Filter Set

/-- Residuals of all members of I decay faster than every power. Include
every base polynomial with this property in the contraction. -/
def nativeFrequentLiftContract : Prop :=
  ∀ {m : ℕ} {ι : Type*} (l : Filter ι) [l.NeBot] (r : ι → ℝ)
    (x : ι → Fin m → ℂ) (z : ι → ℂ) (R : ℝ)
    (I : Ideal (Polynomial (MvPolynomial (Fin m) ℂ))),
    let J := Ideal.comap C I
    Tendsto r l (𝓝[>] 0) → (∀ᶠ i in l, ‖x i‖ ≤ R ∧ ‖z i‖ ≤ R) →
    (∀ P ∈ I, ∀ n : ℕ, ∀ᶠ i in l, ‖(P.map (MvPolynomial.eval (x i))).eval (z i)‖ ≤ r i ^ n) →
    (∀ b, (∀ n : ℕ, ∀ᶠ i in l, ‖MvPolynomial.eval (x i) b‖ ≤ r i ^ n) → b ∈ J) →
    (∀ K : ℕ, ∀ᶠ i in l, ∃ y, dist y (x i) ≤ r i ^ K ∧
      ∀ b ∈ J, MvPolynomial.eval y b = 0) →
    ∀ k : ℕ, ∃ᶠ i in l, ∃ y w, dist y (x i) ≤ r i ^ k ∧ dist w (z i) ≤ r i ^ k ∧
      ∀ P ∈ I, (P.map (MvPolynomial.eval y)).eval w = 0

/-- The exceptional set of small coefficients cannot contain a tail
at every exponent. Intersect a frequent lower bound with the fixed
repair estimate at the required exponent. -/
theorem native_frequent_lift : nativeFrequentLiftContract := by
  intro m ι l _ r x z R I J hr hb hI hJ hbase k
  have hr' := hr.eventually (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
  rcases native_leading_root I with hall | ⟨P, hP, hd, ha, lift⟩
  · apply Eventually.frequently
    filter_upwards [hbase k, hr'] with i hi hi'
    obtain ⟨y, hy, hy'⟩ := hi
    refine ⟨y, z i, hy, by rw [dist_self]; exact pow_nonneg hi'.1.le _, ?_⟩
    intro Q hQ
    have hm : Q.map (MvPolynomial.eval y) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, hy' _ (hall Q hQ n)]
    rw [hm, eval_zero]
  obtain ⟨M, hM⟩ := not_forall.mp (mt (hJ P.leadingCoeff) ha)
  have hf : ∃ᶠ i in l, r i ^ M < ‖MvPolynomial.eval (x i) P.leadingCoeff‖ :=
    fun h => hM (h.mono fun _ hi => le_of_not_gt hi)
  let K := M + k * P.natDegree + 1
  have hK : k ≤ K := by
    have := Nat.le_mul_of_pos_right k hd
    unfold K
    omega
  have hs := hr.eventually (native_root_displacement P R M k)
  refine (hf.and_eventually (hb.and (hr'.and (hs.and
    ((hbase K).and (hI P hP K)))))).mono ?_
  rintro i ⟨hbig, ⟨hx, hz⟩, hi, hshift, ⟨y, hy, hy'⟩, hres⟩
  obtain ⟨hne, w, hw, hw'⟩ := hshift (x i) y (z i) hx hz hy hbig hres
  exact ⟨y, w, hy.trans (pow_le_pow_of_le_one hi.1.le hi.2.le hK), hw.le,
    lift (MvPolynomial.eval y) w hy' hne hw'⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_frequent_lift))

end DifferentialGeometry.PDE.RicciFlow
end
