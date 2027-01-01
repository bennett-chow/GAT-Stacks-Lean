/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib

/-!
# Index algebra for `Δ∇²f - ∇²Δf`

Finite-sum identities in an orthonormal frame, used by `LaplacianCommutatorProof`.

* `nablaRicci_components_symm`: a contraction `∇_A R_{BC} = Σ_k ∇_A R_{kBCk}` of a tensor with
  the symmetries of `∇Rm` is symmetric in `B, C`.
* `contracted_bianchi_components`: `Σ_a ∇_a R_{aijl} = ∇_l R_{ij} - ∇_j R_{il}`.
* `hessLaplacianCommutator_components`: the commutator formula from the differentiated and
  plain Ricci identities, the trace identity for `∇²Δf`, and the second Bianchi identity.
-/

namespace RicciFlow.Geometry.HessianEvolution

variable {ι : Type*} [Fintype ι]

/-- A Ricci-type contraction of a tensor with the symmetries of `∇Rm` is symmetric. -/
theorem nablaRicci_components_symm (NN : ι → ι → ι → ι → ι → ℝ) (DRic : ι → ι → ι → ℝ)
    (hN1 : ∀ A X Y Z W, NN A X Y Z W = -NN A X Y W Z)
    (hN2 : ∀ A X Y Z W, NN A Y X Z W = -NN A X Y Z W)
    (hN3 : ∀ A X Y Z W, NN A X Y Z W = NN A Z W X Y)
    (hDRic : ∀ A B C, DRic A B C = ∑ k, NN A k B C k) (A B C : ι) :
    DRic A B C = DRic A C B := by
  rw [hDRic, hDRic]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hN3 A k B C k, hN2 A k C k B, hN1 A k C k B]
  ring

/-- The contracted second Bianchi identity in components:
`Σ_a ∇_a R_{aijl} = ∇_l R_{ij} - ∇_j R_{il}`. -/
theorem contracted_bianchi_components (NN : ι → ι → ι → ι → ι → ℝ) (DRic : ι → ι → ι → ℝ)
    (hBi : ∀ A X Y Z W, NN A X Y Z W + NN X Y A Z W + NN Y A X Z W = 0)
    (hN1 : ∀ A X Y Z W, NN A X Y Z W = -NN A X Y W Z)
    (hN2 : ∀ A X Y Z W, NN A Y X Z W = -NN A X Y Z W)
    (hN3 : ∀ A X Y Z W, NN A X Y Z W = NN A Z W X Y)
    (hDRic : ∀ A B C, DRic A B C = ∑ k, NN A k B C k) (i j l : ι) :
    ∑ a, NN a a i j l = DRic l i j - DRic j i l := by
  have hsym := nablaRicci_components_symm NN DRic hN1 hN2 hN3 hDRic
  have hterm : ∀ a, NN a a i j l = -NN j a l i a + NN l a j i a := by
    intro a
    have hb := hBi a j l a i
    have h1 : NN j l a a i = NN j a l i a := by
      rw [hN2 j a l a i, hN1 j a l a i]
      ring
    have h2 : NN l a j a i = -NN l a j i a := hN1 l a j a i
    rw [hN3 a a i j l]
    linarith
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← hDRic, ← hDRic, hsym j l i, hsym l j i]
  ring

/-- **Index form of the Hessian-Laplacian commutator.** Here `t a b c d = ∇_a∇_b h_{cd}`,
`hh = h = ∇²f`, `R = Rm`, `NN = ∇Rm`, `df = ∇f`, `DRic = ∇Ric`, `H = ∇²Δf`. -/
theorem hessLaplacianCommutator_components
    (t : ι → ι → ι → ι → ℝ) (hh : ι → ι → ℝ) (R : ι → ι → ι → ι → ℝ)
    (NN : ι → ι → ι → ι → ι → ℝ) (df : ι → ℝ) (DRic : ι → ι → ι → ℝ) (Ric : ι → ι → ℝ)
    (H : ι → ι → ℝ)
    (hD1 : ∀ a b c d, t a b c d - t a c b d =
      -(∑ l, NN a b c d l * df l) - ∑ l, R b c d l * hh a l)
    (hR2 : ∀ a b c d, t a b c d - t b a c d =
      -(∑ l, R a b c l * hh l d) - ∑ l, R a b d l * hh c l)
    (hD3 : ∀ a b c d, t a b c d = t a b d c)
    (hT : ∀ a c, H a c = ∑ k, t a c k k)
    (hBi : ∀ A X Y Z W, NN A X Y Z W + NN X Y A Z W + NN Y A X Z W = 0)
    (hN1 : ∀ A X Y Z W, NN A X Y Z W = -NN A X Y W Z)
    (hN2 : ∀ A X Y Z W, NN A Y X Z W = -NN A X Y Z W)
    (hN3 : ∀ A X Y Z W, NN A X Y Z W = NN A Z W X Y)
    (hDRic : ∀ A B C, DRic A B C = ∑ k, NN A k B C k)
    (hRic : ∀ u v, Ric u v = ∑ k, R k u v k)
    (hR1 : ∀ a b c d, R a b c d = -R a b d c)
    (hhsymm : ∀ k l, hh k l = hh l k) (i j : ι) :
    ∑ a, t a a i j =
      H i j - 2 * ∑ k, ∑ l, R k i j l * hh k l +
        ∑ l, (Ric i l * hh j l + Ric j l * hh i l) +
        ∑ l, (DRic i j l + DRic j i l - DRic l i j) * df l := by
  have key : ∀ a, t a a i j = t i j a a - (∑ l, NN a a i j l * df l) -
      2 * (∑ l, R a i j l * hh a l) - (∑ l, R a i a l * hh l j) -
      (∑ l, NN i a j a l * df l) - ∑ l, R a j a l * hh i l := by
    intro a
    have h1 := hD1 a a i j
    have h2 := hR2 a i a j
    have h3 := hD3 i a a j
    have h4 := hD1 i a j a
    linarith
  have hricci : ∀ u l, ∑ a, R a u a l = -Ric u l := by
    intro u l
    rw [hRic, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => hR1 a u a l
  have S1 : ∑ a, ∑ l, NN a a i j l * df l = ∑ l, (DRic l i j - DRic j i l) * df l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul,
      contracted_bianchi_components NN DRic hBi hN1 hN2 hN3 hDRic i j l]
  have S2 : ∑ a, ∑ l, R a i a l * hh l j = -∑ l, Ric i l * hh j l := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, hricci, hhsymm l j]
    ring
  have S3 : ∑ a, ∑ l, NN i a j a l * df l = -∑ l, DRic i j l * df l := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, hDRic, ← neg_mul, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => hN1 i a j a l
  have S4 : ∑ a, ∑ l, R a j a l * hh i l = -∑ l, Ric j l * hh i l := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, hricci]
    ring
  rw [Finset.sum_congr rfl fun a _ => key a]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hT, Finset.sum_add_distrib,
    add_mul, sub_mul]
  rw [S1, S2, S3, S4]
  simp only [Finset.sum_sub_distrib, sub_mul]
  ring

end RicciFlow.Geometry.HessianEvolution
