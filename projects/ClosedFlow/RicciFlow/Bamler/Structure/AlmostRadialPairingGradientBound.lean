/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPotential
import RicciFlow.Geometry.Operator.Hessian.GradientPairingDefect
import RicciFlow.Geometry.Metric.VectorFiniteSum

/-! # Actual radial pairing gradient with a signed Gram remainder

Bamler III `eq_nabq_nabyi_computation`: substitute the prescribed q in the
intrinsic defect estimate and rewrite the vector remainder exactly before
taking its norm. No orthonormality or quantitative smallness is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The gradient of an actual radial-coordinate pairing is controlled by
the radial Hessian defect, coordinate Hessian, and absolute Gram errors. -/
theorem almostRadialPotential_gradient_pairing_gradient_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (y j t))
    (r : ℝ) (p x : M) (i : Fin k) :
    let q := almostRadialPotential g K T r p y t
    Real.sqrt (normGradSqFun (g t) (fun z => (g t).inner z (gradientFun (g t) q z)
      (gradientFun (g t) (y i t) z)) x) ≤
      Real.sqrt (normSq0S (g t) x 2
        (hessTensorAt (g t) q x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
          (differential1FormFun (I := I) (y j t) x).product
            (differential1FormFun (I := I) (y j t) x)))) *
        Real.sqrt (normGradSqFun (g t) (y i t) x) +
      Real.sqrt (normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)) *
        Real.sqrt (normGradSqFun (g t) q x) +
      2 * ∑ j : Fin k,
        |(g t).inner x (gradientFun (g t) (y j t) x) (gradientFun (g t) (y i t) x) -
          (if j = i then 1 else 0)| * Real.sqrt (normGradSqFun (g t) (y j t) x) := by
  classical
  let q := almostRadialPotential g K T r p y t
  let Y := fun j => gradientFun (g t) (y j t) x
  let B := fun j => (g t).inner x (Y j) (Y i) - (if j = i then (1 : ℝ) else 0)
  let V := Y i - ∑ j, ((g t).inner x (Y j) (Y i)) • Y j
  have hq : ContMDiff I 𝓘(ℝ) ∞ q :=
    (contMDiff_const.mul
      ((kernelPotential_contMDiff hK ht.1 ht.2 hTb p).sub contMDiff_const)).sub
      (contMDiff_finsetSum fun j _ => (hy j).pow 2)
  have hs : (∑ j, B j • Y j) = (∑ j, ((g t).inner x (Y j) (Y i)) • Y j) - Y i := by
    simp only [B, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have he : V = -(∑ j, B j • Y j) := by rw [hs]; dsimp only [V]; abel
  have hv : Real.sqrt ((g t).inner x V V) ≤
      ∑ j, |B j| * Real.sqrt (normGradSqFun (g t) (y j t) x) := by
    have hn (j : Fin k) : normGradSqFun (g t) (y j t) x = (g t).inner x (Y j) (Y j) := rfl
    simp_rw [hn]
    rw [he]
    simpa only [map_neg, neg_apply, neg_neg] using
      (g t).sqrt_inner_sum_smul_le x Finset.univ B Y
  have hb := sqrt_normGradSq_gradient_pairing_le_hessian_defect (g t) hq (hy i)
    (fun j => y j t) x
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by norm_num)))

end RicciFlow.Bamler.Structure
