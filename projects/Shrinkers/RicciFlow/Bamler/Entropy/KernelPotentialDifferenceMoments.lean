/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifference
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # Centered potential and gradient moments of the actual two-pole test -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Centering at the two original Nash anchors leaves a constant
proportional to the pole-time gap and the later centered anchor. -/
theorem kernelPotentialDifference_eq_centered
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T U r : ℝ) (p q : M) (t : ℝ) (x : M) :
    kernelPotentialDifference g K T U r p q t x =
      (U - t) * (kernelPotential g K t U q x -
        ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (U - r ^ 2) U q)) -
      (T - t) * (kernelPotential g K t T p x -
        ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (T - r ^ 2) T p)) +
      (U - T) * ((Module.finrank ℝ E : ℝ) / 2 +
        pointedNashEntropy g K (U - r ^ 2) U q) := by
  unfold kernelPotentialDifference
  ring

/-- The actual eighth potential moment reduces to the two centered
moments and the pole-gap anchor term, with an absolute numerical factor. -/
theorem kernelPotentialDifference_pow_eight_le
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T U r : ℝ) (p q : M) (t : ℝ) (x : M) :
    (kernelPotentialDifference g K T U r p q t x) ^ 8 ≤
      16384 * ((U - t) ^ 8 * (kernelPotential g K t U q x -
        ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (U - r ^ 2) U q)) ^ 8 +
      (T - t) ^ 8 * (kernelPotential g K t T p x -
        ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (T - r ^ 2) T p)) ^ 8 +
      (U - T) ^ 8 * ((Module.finrank ℝ E : ℝ) / 2 +
        pointedNashEntropy g K (U - r ^ 2) U q) ^ 8) := by
  rw [kernelPotentialDifference_eq_centered]
  have hb (A B C : ℝ) : (A - B + C) ^ 8 ≤ 16384 * (A ^ 8 + B ^ 8 + C ^ 8) := by
    have h₁ : (A - B + C) ^ 8 ≤ 128 * ((A - B) ^ 8 + C ^ 8) := by
      simpa only [show (2 : ℝ) ^ (8 - 1) = 128 by norm_num] using
        (show Even 8 by decide).add_pow_le (a := A - B) (b := C)
    have h₂ : (A - B) ^ 8 ≤ 128 * (A ^ 8 + B ^ 8) := by
      simpa only [sub_eq_add_neg, neg_pow, Even.neg_one_pow (by decide : Even 8), one_mul,
        show (2 : ℝ) ^ (8 - 1) = 128 by norm_num] using
        (show Even 8 by decide).add_pow_le (a := A) (b := -B)
    calc
      _ ≤ 128 * (128 * (A ^ 8 + B ^ 8) + C ^ 8) :=
        h₁.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) (by norm_num))
      _ ≤ _ := by nlinarith only [pow_nonneg (sq_nonneg C) 4]
  simpa only [mul_pow] using hb
    ((U - t) * (kernelPotential g K t U q x -
      ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (U - r ^ 2) U q)))
    ((T - t) * (kernelPotential g K t T p x -
      ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (T - r ^ 2) T p)))
    ((U - T) * ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (U - r ^ 2) U q))

/-- The entropy correction is spatially constant, and therefore the
actual fourth gradient moment is controlled by the two original ones. -/
theorem normGradSq_kernelPotentialDifference_sq_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T U : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t)
    (htT : t < T) (htU : t < U) (hTb : T ≤ b) (hUb : U ≤ b)
    (r : ℝ) (p q x : M) :
    (normGradSqFun (g t) (kernelPotentialDifference g K T U r p q t) x) ^ 2 ≤
      8 * ((U - t) ^ 4 * (normGradSqFun (g t) (kernelPotential g K t U q) x) ^ 2 +
        (T - t) ^ 4 * (normGradSqFun (g t) (kernelPotential g K t T p) x) ^ 2) := by
  exact normGradSqFun_affine_sub_sq_le (g t)
    ((kernelPotential_contMDiff hK hat htU hUb q).mdifferentiableAt (by simp))
    ((kernelPotential_contMDiff hK hat htT hTb p).mdifferentiableAt (by simp))
    (U - t) (T - t) ((pointedNashEntropy g K (U - r ^ 2) U q -
      pointedNashEntropy g K (T - r ^ 2) T p) * (T - t))

end RicciFlow.Bamler.Entropy
