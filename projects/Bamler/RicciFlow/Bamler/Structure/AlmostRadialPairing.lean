/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPotential

/-! # Exact almost-radial gradient pairing

The canonical gradient identity, centered at the coordinate Gram matrix.
This is the pointwise algebra preceding Bamler III `eq_nabyi_nabq_naby`.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Exact centered coordinate pairing of the prescribed almost-radial gradient.
No coordinate normalization, heat equation or smallness is assumed. -/
theorem almostRadialPotential_gradient_pairing_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i t))
    (r : ℝ) (z x : M) (i : Fin k) :
    (g t).inner x (gradientFun (g t) (almostRadialPotential g K T r z y t) x)
      (gradientFun (g t) (y i t) x) =
      4 * (T - t) * (g t).inner x (gradientFun (g t) (kernelPotential g K t T z) x)
        (gradientFun (g t) (y i t) x) - 2 * y i t x -
      2 * ∑ j : Fin k, y j t x *
        ((g t).inner x (gradientFun (g t) (y j t) x) (gradientFun (g t) (y i t) x) -
          if j = i then 1 else 0) := by
  classical
  rw [almostRadialPotential_gradient hK hTb ht hy]
  simp only [map_sub, map_smul, map_sum, sub_apply, smul_apply, sum_apply, smul_eq_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end RicciFlow.Bamler.Structure
