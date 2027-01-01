/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowDerivative

/-! # Null directions for the real Hermitian pairing -/
noncomputable section
open scoped nonZeroDivisors Topology
open Set Filter DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.RankMass
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- A physical Hermitian bilinear form with a nonzero null
direction in the second slot has deficient complex Gram rank. -/
def nativeDiscRowGramContract : Prop :=
  ∀ (n : ℕ) (b : RankMass.Bilinear (n + 1)),
    (∀ v w, b (complexJ (n + 1) v) (complexJ (n + 1) w) = b v w) →
    (∃ v : Model (n + 1), v ≠ 0 ∧ ∀ w, b w v = 0) →
    (complexGram b).rank ≤ n

open private complex_smul_decompose from RicciFlow.Analysis.Complex.ComplexMixedTraceVolume

private def gram_row {m : ℕ} (b : RankMass.Bilinear m)
    (hb : ∀ u v, b (complexJ m u) (complexJ m v) = b u v) (u : Model m) :
    Model m →ₗ[ℂ] ℂ where
  toFun v := ⟨b u v, b (complexJ m u) v⟩
  map_add' v w := by apply Complex.ext <;> simp
  map_smul' z v := by
    have hj : b u (complexJ m v) = -b (complexJ m u) v := by
      have he := hb u (complexJ m v)
      rw [complexJ_complexJ, map_neg] at he
      exact he.symm
    rw [complex_smul_decompose z v]
    change (⟨b u (z.re • v + z.im • complexJ m v),
      b (complexJ m u) (z.re • v + z.im • complexJ m v)⟩ : ℂ) =
        z * ⟨b u v, b (complexJ m u) v⟩
    apply Complex.ext <;> simp only [map_add, map_smul, smul_eq_mul, hj, hb,
      Complex.mul_re, Complex.mul_im]
    ring

private lemma gram_apply {m : ℕ} (b : RankMass.Bilinear m)
    (hb : ∀ u v, b (complexJ m u) (complexJ m v) = b u v) (v : Model m) (i : Fin m) :
    (complexGram b).mulVecLin (fun j => v j) i = gram_row b hb (basisVector m i) v := by
  have h : (∑ j, v j • basisVector m j) = v := by
    ext k
    simp [basisVector, Pi.single_apply]
  conv_rhs => rw [← h, map_sum]
  change (∑ j, complexGram b i j * v j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The imaginary part uses the first slot rotated by J.
Thus the second slot is complex linear and gives the matrix kernel. -/
theorem native_disc_row_gram : nativeDiscRowGramContract := by
  rintro n b hb ⟨v, hv, h⟩
  let T := (complexGram b).mulVecLin
  let w := fun i => v i
  have hw : w ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    funext i
    change (complexGram b).mulVecLin (fun j => v j) i = 0
    rw [gram_apply b hb]
    apply Complex.ext <;> exact h _
  have hk : 0 < Module.finrank ℂ (LinearMap.ker T) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨w, hw⟩, fun he => hv ?_⟩
    ext i
    exact congrFun (congrArg Subtype.val he) i
  have hc := T.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hc
  change Module.finrank ℂ (LinearMap.range T) ≤ n
  omega

end DifferentialGeometry.PDE.RicciFlow
end
