/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CenterGaussian
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison

/-!
# The center comparison for constructed Ricci-flow kernels

Both the kernel and a genuine Hn-center are produced from the Ricci-flow
hypotheses. The constant is chosen before the manifold and the flow.
-/

noncomputable section

universe u

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- A uniform Gaussian comparison at a constructed center of the fixed canonical
kernel of a compact connected Ricci flow, including the zero time-gap case. -/
theorem exists_center_integral_exp_sq_le_of_ricciFlow
    {l : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1) (c : ℝ≥0) (hc : 0 < c)
    {D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J)
      (hS : IsSolutionOn S) (a b : ℝ) (hab : a < b) (hJ : Icc a b ⊆ J.regular),
      let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
      let K := compactHeatKernel S.base.metric hab hg
      ∀ (s t : ℝ), a ≤ s → s ≤ t → t ≤ b →
        32 * (l / (1 - l)) * (c : ℝ) ^ 2 * (t - s) ≤ 1 →
        ∀ (x : M), ∃ z : M, IsHnCenter S.base.metric K x t s z ∧
          ∀ (p : M) (w : M → ℝ),
          (∀ y v, edist (w y) (w v) ≤
            (c : ℝ≥0∞) * riemannianEDistOf (S.base.metric s) y v) →
          (∀ y, 0 ≤ w y) → (riemannianEDistOf (S.base.metric s) p z).toReal ≤ D →
          Integrable (fun y ↦ Real.exp (-(w y) ^ 2 +
            A * (riemannianEDistOf (S.base.metric s) y z).toReal))
            (conjugateKernelMeasure S.base.metric K t x s) ∧
          (∫ y, Real.exp (-(w y) ^ 2 + A * (riemannianEDistOf (S.base.metric s) y z).toReal)
            ∂conjugateKernelMeasure S.base.metric K t x s) ≤ C * Real.exp (-l * (w p) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_exp_sq_le_at_center (I := I) hl₀ hl₁ c hc hD hA
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ J S hS a b hab hJ
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  let K := compactHeatKernel S.base.metric hab hg
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
  have hSR : ∀ q ∈ Ioo a b, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (S.base.metric q) y V V ≤
        deriv (fun r ↦ (S.base.metric r).inner y V V) q := by
    intro q hq y V
    exact ((metricPDE_Icc S hS (hJ.trans J.regular_subset)
      (Ioo_subset_Icc_self.trans hJ) q ⟨hq.1.le, hq.2.le⟩ y V V).hasDerivAt
      (Icc_mem_nhds hq.1 hq.2)).deriv.ge
  dsimp only
  intro s t has hst htb hsmall x
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR has hst htb x
  refine ⟨z, hz, ?_⟩
  intro p w hw hw₀ hp
  exact hbound M S.base.metric K a b s t hK hg has htb
    (fun q hq ↦ hSR q ⟨has.trans_lt hq.1, hq.2.trans_le htb⟩)
    hsmall x z p hz w hw hw₀ hp

end RicciFlow.Bamler.Structure
