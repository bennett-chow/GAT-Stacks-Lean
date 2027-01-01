/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalPositivity.BackwardPotential
import RicciFlow.Geometry.Operator.Family.WithinRegularity
import RicciFlow.Geometry.RicciFlow

/-! # Strict positivity from a nonzero terminal trace -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Analysis.Parabolic.BackwardPositivity
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M

/-- A smooth nonnegative conjugate heat solution on a connected manifold is
strictly positive throughout the open slab if one terminal pairing has a
nonzero limit. This uses local scalar-curvature control. -/
theorem conjugateHeat_pos_of_nonzero_terminal_trace
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {k : ℝ → M → ℝ}
    (hG : IsRicciFlowOn G (Icc l h))
    (hk : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry k) (Ioo l h ×ˢ univ))
    (hnonneg : ∀ s ∈ Ioo l h, ∀ y, 0 ≤ k s y)
    (hbackward : ∀ s ∈ Ioo l h, ∀ y, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (G s)) (G s) (k s) y + metricScalarAt (G s) y * k s y) s)
    {ψ : M → ℝ} {a : ℝ} (ha : a ≠ 0)
    (htrace : Tendsto (fun s => ∫ y, ψ y * k s y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s))
      (𝓝[<] h) (𝓝 a)) :
    ∀ s ∈ Ioo l h, ∀ y, 0 < k s y := by
  intro s hs y
  refine (hnonneg s hs y).lt_of_ne fun hzero => ha ?_
  have hlh := hs.1.trans hs.2
  have hmetric := (hG.locallySmooth l (left_mem_Icc.mpr hlh.le)
    h (right_mem_Icc.mpr hlh.le) hlh.le).contMDiffOn.mono
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hscalar := (RicciFlow.Geometry.Operator.contMDiffOn_scalar_of_joint_metric G
    hmetric).continuousOn
  have hvanish := conjugateHeat_zero_on_of_zero G hmetric isOpen_univ isPreconnected_univ
    hscalar k hk (fun t ht x _ => hnonneg t ht x)
    (fun t ht x _ => (hbackward t ht x).congr_deriv (by ring)) hs (mem_univ y) hzero.symm
  have htraceZero : Tendsto
      (fun t => ∫ x, ψ x * k t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t))
      (𝓝[<] h) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    have hz (x : M) : k t x = 0 := hvanish t ⟨ht.1.le, ht.2⟩ x (mem_univ x)
    simp only [hz, mul_zero, integral_zero]
  exact tendsto_nhds_unique htrace htraceZero

/-- The terminal Dirac trace on smooth compactly supported tests suffices to
give strict positivity of a nonnegative conjugate heat solution. -/
theorem conjugateHeat_pos_of_smooth_terminal_trace
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h : ℝ} {p : M} {k : ℝ → M → ℝ}
    (hG : IsRicciFlowOn G (Icc l h))
    (hk : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry k) (Ioo l h ×ˢ univ))
    (hnonneg : ∀ s ∈ Ioo l h, ∀ y, 0 ≤ k s y)
    (hbackward : ∀ s ∈ Ioo l h, ∀ y, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (G s)) (G s) (k s) y + metricScalarAt (G s) y * k s y) s)
    (htrace : ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun s => ∫ y, ψ y * k s y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G s))
        (𝓝[<] h) (𝓝 (ψ p))) :
    ∀ s ∈ Ioo l h, ∀ y, 0 < k s y := by
  obtain ⟨b, -, -⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.mp
    (univ_mem : (univ : Set M) ∈ 𝓝 p)
  exact conjugateHeat_pos_of_nonzero_terminal_trace hG hk hnonneg hbackward
    (show b p ≠ 0 by rw [b.eq_one]; exact one_ne_zero) (htrace b b.contMDiff b.hasCompactSupport)

end RicciFlow.VolumeDichotomy
