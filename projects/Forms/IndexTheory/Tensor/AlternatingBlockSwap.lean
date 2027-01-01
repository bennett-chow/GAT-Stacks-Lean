import DifferentialGeometry.Tensor.Alternating.Wedge

/-! # Graded interchange of two blocks in an alternating covector -/
noncomputable section
set_option autoImplicit false
namespace ContinuousAlternatingMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Interchanging argument blocks of lengths k and l contributes (-1)^(k*l).
The degree transport is the canonical equality of the two sums. -/
theorem apply_append_comm {k l : ℕ} (A : V [⋀^Fin (k+l)]→L[ℝ] ℝ)
    (u : Fin k → V) (v : Fin l → V) :
    A (Fin.append u v) = (-1 : ℝ)^(k*l) *
      A (fun i => Fin.append v u (Fin.cast (Nat.add_comm k l) i)) := by
  let σ := Equiv.Perm.addCasesSwapPerm k l
  have he : (Fin.append u v) ∘ σ =
      fun i => Fin.append v u (Fin.cast (Nat.add_comm k l) i) := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : (i : ℕ) < l
    · have hs : σ i = Fin.natAdd k (⟨i, hi⟩ : Fin l) := by
        apply Fin.ext
        dsimp [σ, Equiv.Perm.addCasesSwapPerm]
        simp [hi]
      rw [hs, Fin.append_right]
      rw [show Fin.cast (Nat.add_comm k l) i = (⟨i, hi⟩ : Fin l).castAdd k from
        Fin.ext rfl, Fin.append_left]
    · let j : Fin k := ⟨(i : ℕ)-l, by omega⟩
      have hs : σ i = j.castAdd l := by
        apply Fin.ext
        dsimp [σ, Equiv.Perm.addCasesSwapPerm]
        simp [hi, j]
      rw [hs, Fin.append_left]
      rw [show Fin.cast (Nat.add_comm k l) i = Fin.natAdd l j from
        Fin.ext (by dsimp [j]; omega), Fin.append_right]
  have h := A.toAlternatingMap.map_congr_perm σ (v := Fin.append u v)
  rw [show Equiv.Perm.sign σ = (-1 : ℤˣ)^(k*l) from
    Equiv.Perm.addCasesSwapPerm_sign k l, he] at h
  have hu (z : ℝ) : ((-1 : ℤˣ)^(k*l)) • z = (-1 : ℝ)^(k*l) * z := by
    rcases Nat.even_or_odd (k*l) with ht | ht
    · rw [ht.neg_one_pow, ht.neg_one_pow, one_smul, one_mul]
    · rw [ht.neg_one_pow, ht.neg_one_pow, Units.neg_smul, one_smul, neg_one_mul]
  change A (Fin.append u v) = ((-1 : ℤˣ)^(k*l)) •
    A (fun i => Fin.append v u (Fin.cast (Nat.add_comm k l) i)) at h
  rw [hu] at h
  exact h
end ContinuousAlternatingMap
