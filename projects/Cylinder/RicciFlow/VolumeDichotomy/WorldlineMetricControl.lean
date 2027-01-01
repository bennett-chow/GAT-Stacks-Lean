/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineChartDistance
import DifferentialGeometry.Geometry.Metric.Family.Comparison
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Uniform metric control on an actual transported worldline patch -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
/-- A bound on the actual Ricci quadratic forms integrates to uniform metric
comparison on a common chart. The Ricci-flow equation is checked explicitly. -/
theorem worldline_inner_le_exp_of_ricci_bound
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b K s t : ℝ}
    (hT : Icc a b ⊆ T)
    (hRic : ∀ r ∈ Icc a b, ∀ x : N, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      |ricciTensor (g r) x v v| ≤ K*(g r).inner x v v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : N) (v : TangentSpace 𝓘(ℝ, E) x) :
    (g s).inner x v v ≤ Real.exp (2*K*|s-t|) * (g t).inner x v v := by
  apply inner_le_exp_mul_inner_of_abs_deriv_le g x v
    (K := 2*K) (hs := hs) (ht := ht)
  intro r hr
  refine ⟨-2*ricciTensor (g r) x v v, (hg.equation r (hT hr) x v v).mono hT, ?_⟩
  rw [abs_mul]
  norm_num only [abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
  nlinarith [hRic r hr x v]

/-- Completeness passes across the actual uniformly controlled transported
metric family. No complete target slice or global product is assumed. -/
theorem worldline_metric_complete_of_ricci_bound
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b K s t : ℝ}
    (hT : Icc a b ⊆ T)
    (hRic : ∀ r ∈ Icc a b, ∀ x : N, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      |ricciTensor (g r) x v v| ≤ K*(g r).inner x v v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hc : RiemannianMetricComplete (g s)) :
    RiemannianMetricComplete (g t) := by
  let C := Real.exp (2*K*|s-t|)
  apply RiemannianMetricComplete.of_lower hc (c := C⁻¹) (inv_pos.mpr (Real.exp_pos _))
  intro x v
  have hh := worldline_inner_le_exp_of_ricci_bound hg hT hRic hs ht x v
  calc C⁻¹*(g s).inner x v v ≤ C⁻¹*(C*(g t).inner x v v) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = (g t).inner x v v := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]

end RicciFlow.VolumeDichotomy
