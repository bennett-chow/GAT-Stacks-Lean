/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPotential
import RicciFlow.Geometry.Metric.VectorFiniteSumSquared

/-! # The actual radial-gradient energy bound

The pointwise p=2 algebra behind Bamler III `eq_nabq2_bound_C`, with the
prescribed potential, Nash anchor and original splitting coordinates.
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

/-- The actual q gradient is bounded by the potential-gradient energy and
the product of the summed squared coordinates and coordinate gradients. -/
theorem almostRadialPotential_gradient_energy_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i t))
    (r : ℝ) (p x : M) :
    normGradSqFun (g t) (almostRadialPotential g K T r p y t) x ≤
      32 * (T - t) ^ 2 * normGradSqFun (g t) (kernelPotential g K t T p) x +
        8 * (∑ i : Fin k, normGradSqFun (g t) (y i t) x) * (∑ i : Fin k, y i t x ^ 2) := by
  let U := (4 * (T - t)) • gradientFun (g t) (kernelPotential g K t T p) x
  let V := (2 : ℝ) • ∑ i : Fin k, y i t x • gradientFun (g t) (y i t) x
  have hb : (g t).inner x (U - V) (U - V) ≤
      2 * (g t).inner x U U + 2 * (g t).inner x V V := by
    have hh := metric_inner_self_nonneg (g t) x (U + V)
    simp only [map_add, add_apply] at hh
    simp only [map_sub, sub_apply]
    linarith only [hh]
  have hs := (g t).inner_sum_smul_self_le x Finset.univ (fun i : Fin k => y i t x)
    (fun i => gradientFun (g t) (y i t) x)
  change (g t).inner x (gradientFun (g t) _ x) (gradientFun (g t) _ x) ≤ _
  rw [almostRadialPotential_gradient hK hTb ht hy r p x]
  apply hb.trans
  dsimp only [U, V]
  rw [(g t).metric_inner_smul_self, (g t).metric_inner_smul_self]
  change 2 * ((4 * (T - t)) ^ 2 * normGradSqFun (g t) (kernelPotential g K t T p) x) +
    2 * ((2 : ℝ) ^ 2 * _) ≤ _
  have hn (i : Fin k) : (g t).inner x (gradientFun (g t) (y i t) x)
      (gradientFun (g t) (y i t) x) = normGradSqFun (g t) (y i t) x := rfl
  simp_rw [hn] at hs
  nlinarith only [hs]

end RicciFlow.Bamler.Structure
