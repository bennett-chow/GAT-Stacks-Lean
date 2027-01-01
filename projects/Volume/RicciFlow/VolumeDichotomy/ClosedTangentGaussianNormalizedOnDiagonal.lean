/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Entropy.NashUniform

/-! # The actual normalized outer-column square bound -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The actual squared outer column has the same universal entropy-normalized
coefficient used in the two-column localization argument. -/
theorem actual_kernel_normalized_column_sq_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hR : ∀ y, -κ / (t - s) ≤ metricScalarAt (S.family.metric s) y) (x w : M) :
    (t - s) ^ (Module.finrank ℝ E : ℝ) *
      Real.exp (2 * pointedNashEntropy S.family.metric K s t x) * (K x t w s) ^ 2 ≤
        (kernelBound (Module.finrank ℝ E) κ) ^ 2 := by
  let τ := t - s
  let n : ℝ := Module.finrank ℝ E
  let Nt := pointedNashEntropy S.family.metric K s t x
  have hτ : 0 < τ := sub_pos.mpr hst
  have hdeficit : -(-κ / τ) * τ ≤ κ := by
    field_simp [hτ.ne']
    exact le_rfl
  have hc := kernel_normalized_le_universal S hS hK hg hflow hcarrier
    has hst htb hn (-κ / τ) hR κ hκ hdeficit t ⟨hst, le_rfl⟩ x w
  have hD := kernelBound_pos hn hκ
  have hnonneg : 0 ≤ τ ^ (n / 2) * Real.exp Nt * |K x t w s| := by positivity
  have hs := (sq_le_sq₀ hnonneg hD.le).mpr hc
  have hpow : (τ ^ (n / 2)) ^ 2 = τ ^ n := by
    rw [pow_two, ← Real.rpow_add hτ]
    congr 1
    ring
  have hexp : (Real.exp Nt) ^ 2 = Real.exp (2 * Nt) := by
    rw [pow_two (Real.exp Nt), ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, mul_pow, hpow, hexp, sq_abs] at hs
  exact hs

end RicciFlow.VolumeDichotomy
