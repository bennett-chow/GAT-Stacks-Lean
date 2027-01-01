/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the canonical divisor on the resolution.
-/
import PrimeCycle
import ResolutionPrimes

/-! # Recovering the full discrepancy identity

The equality away from the exceptional primes controls the support.
Keep every exceptional component, including those with coefficient zero.
-/

noncomputable section
open AlgebraicGeometry
namespace MMPCheck.Projective

/-- The integer-valued coefficients at primes extend to a unique cycle.
The difference with the divided pullback is the sum over the listed primes,
also at points of other codimensions. -/
theorem discrepancy_extension {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {δ : Type*} [Fintype δ] (z : δ → M) (hi : Function.Injective z)
    (hz : ∀ i, Order.coheight (z i) = 1) (P : AlgebraicCycle M ℤ) (hP : P.IsWeilDivisor)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (v : M → ℤ)
    (ho : ∀ y : M, Order.coheight y = 1 → y ∉ Set.range z → P y = (ℓ : ℤ) * v y) :
    let α := fun i => (v (z i) : ℝ) - (P (z i) : ℝ) / ℓ
    ∃! D : AlgebraicCycle M ℤ, (D.IsWeilDivisor ∧
      ∀ y : M, Order.coheight y = 1 → D y = v y) ∧
      ∀ y : M, (D y : ℝ) = (P y : ℝ) / ℓ + ∑ i, Set.indicator {z i} (fun _ => α i) y := by
  intro α
  have hs (y : M) (hy : Order.coheight y = 1) (hn : y ∉ Set.range z) (hp : P y = 0) :
      v y = 0 := by
    rw [ho y hy hn] at hp
    exact (mul_eq_zero.mp hp).resolve_left (by exact_mod_cast hℓ.ne')
  obtain ⟨D₀, hD, hu⟩ := prime_cycle v P z hs
  refine ⟨D₀, ⟨hD, ?_⟩, fun D h => hu D h.1⟩
  let b := fun y : M => (D₀ y : ℝ) - (P y : ℝ) / ℓ
  have ha : α = fun i => b (z i) := by
    funext i
    dsimp only [b, α]
    rw [hD.2 _ (hz i)]
  have hoff (y : M) (hn : y ∉ Set.range z) : b y = 0 := by
    dsimp only [b]
    by_cases hy : Order.coheight y = 1
    · rw [hD.2 y hy, ho y hy hn, Int.cast_mul, Int.cast_natCast, mul_comm,
        mul_div_cancel_right₀ _ (by exact_mod_cast hℓ.ne' : (ℓ : ℝ) ≠ 0), sub_self]
    rw [weil_off_prime hD.1 hy, weil_off_prime hP hy]
    simp
  intro y
  rw [ha, discrepancy_sum z hi b y (hoff y)]
  exact (sub_eq_iff_eq_add'.mp (show (D₀ y : ℝ) - (P y : ℝ) / ℓ = b y from rfl))

end MMPCheck.Projective
end
