/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.KernelIntegration
import DifferentialGeometry.Analysis.Heat.Kernel.Approximation

/-! The constructed spectral heat kernel on compact connected manifolds realizes
the CJN heat-kernel interface. Compactness is explicit: this is not a construction
on arbitrary complete noncompact manifolds. -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Analysis.HeatEquation
open Integral.DivergenceTheorem.Continuous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 1000000 in
-- Elaborating all ten fields includes the spectral kernel's dependent measure instances.
/-- The actual positive conservative spectral kernel, with every field proved
from the pinned construction. The initial-value field includes all continuous
compactly supported test functions. -/
def compactPositiveHeatKernel (g : SmoothRiemannianMetric I M) : PositiveHeatKernel g where
  density := heatKernel g
  positive t ht := heatKernel_pos g ht
  spatial_smooth t ht := heatKernel_right_contMDiff g ht
  joint_smooth x := by
    simpa only [heatKernel_symm g _ x] using contMDiffOn_heatKernel_left g x
  heat_equation t ht x y := by
    rw [show heatKernel g t x = (fun z => heatKernel g t z x) from
      funext (fun z => heatKernel_symm g t x z)]
    exact (heatKernel_hasDerivAt g ht y x).congr_of_eventuallyEq
      (Eventually.of_forall (fun s => heatKernel_symm g s x y))
  symmetric t _ := heatKernel_symm g t
  mass_one t ht x := by
    have hInt := integrable_of_hasCompactSupport_riemannianVolumeMeasure
      g (heatKernel_right_contMDiff g ht x).continuous (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall (fun y => (heatKernel_pos g ht x y).le)), integral_heatKernel g ht x]
    simp
  semigroup_integrable s hs t ht x y := by
    exact integrable_of_hasCompactSupport_riemannianVolumeMeasure
      g ((heatKernel_right_contMDiff g hs x).continuous.mul
        (heatKernel_left_contMDiff g ht y).continuous) (HasCompactSupport.of_compactSpace _)
  semigroup s hs t ht x y := (heatKernel_convolution g ht hs x y).symm
  initial x φ hφ _ := by
    apply (tendsto_integral_heatKernel_mul_of_continuous g hφ x).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [kernelMeasure, integral_withDensity_eq_integral_toReal_smul
      ((heatKernel_right_contMDiff g ht x).continuous.measurable.ennreal_ofReal)
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      change _ = (ENNReal.ofReal (heatKernel g t x y)).toReal * φ y
      rw [ENNReal.toReal_ofReal (heatKernel_pos g ht x y).le])

@[simp] theorem compactPositiveHeatKernel_density (g : SmoothRiemannianMetric I M) :
    (compactPositiveHeatKernel g).density = heatKernel g := rfl

end CheegerJiangNaber
