/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedKernelComparisonScaled
import RicciFlow.Bamler.Structure.KernelComparisonConstants
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Sharp weighted conjugate-measure comparison on the original admitted interval -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Derive the sharp bound from the same original interval flow and full kernel. -/
theorem weighted_kernel_measure_comparison_sharp_bound_on_interval
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (A D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s r t₀ t₁ : ℝ} (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (hslab : Icc s (max t₀ t₁) ⊆ J.carrier) (x₀ x₁ : M)
    (hR : ∀ y, -(A : ℝ) / (r - s) ≤ metricScalarAt (S.base.metric s) y)
    (hL0 : t₀ - r ≤ (D : ℝ) ^ 2 * (r - s))
    (hL1 : t₁ - r ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
      (α₀ - α₁) / (1 - α₀) * (r - s)) :
    let hKslab := hK s (max t₀ t₁) (hsr.trans_le (ht₀.trans (le_max_left _ _))) hslab
    letI : PreconnectedSpace M :=
      hKslab.preconnectedSpace (hsr.trans_le (ht₀.trans (le_max_left _ _)))
    (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₀ (le_max_left _ _) x₀)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₁ (le_max_right _ _) x₁)).toReal
        ≤ D * Real.sqrt (r - s) →
    (conjugateKernelMeasure S.base.metric K t₁ x₁ s).withDensity
        (fun y => ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.base.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal (weightedKernelComparisonSharpConstant (Module.finrank ℝ E)
        α₀ α₁ (-A) D ((D : ℝ) ^ 2)
        (kernelComparisonTimeScale (Module.finrank ℝ E) A * (α₀ - α₁) / (1 - α₀)) *
          Real.exp (-(α₀ - α₁) * pointedNashEntropy S.base.metric K s t₀ x₀)) •
        (conjugateKernelMeasure S.base.metric K t₀ x₀ s).withDensity
          (fun y => ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.base.metric K s t₀ x₀ y)))
    := by
  dsimp only
  intro hW
  have hab := hsr.trans_le (ht₀.trans (le_max_left t₀ t₁))
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hab hslab
  have hg : MetricFamilyLocallySmoothOn S.base.metric s (max t₀ t₁) :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hKslab := hK s (max t₀ t₁) hab hslab
  have hreg : Ioo s (max t₀ t₁) ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  let : PreconnectedSpace M := hKslab.preconnectedSpace hab
  let : ConnectedSpace M := ⟨⟨x₀⟩⟩
  let L1 : ℝ≥0 := ⟨kernelComparisonTimeScale (Module.finrank ℝ E) A *
    (α₀ - α₁) / (1 - α₀),
    (div_pos (mul_pos (kernelComparisonTimeScale_pos _ _) (sub_pos.mpr hα))
      (sub_pos.mpr hα₀)).le⟩
  have hcomp := weighted_kernel_measure_comparison_sharp_bound hα hα₀ (-A) D (D ^ 2) L1
    (kernelComparisonTimeScale_weight_bound _ _ hα hα₀) S hS hKslab hg hreg hslab
    le_rfl hsr ht₀ ht₁ (le_max_left _ _) (le_max_right _ _) x₀ x₁ hR
    (by simpa only [NNReal.coe_pow] using hL0) hL1 hW
  simp only [NNReal.coe_pow] at hcomp
  convert hcomp using 1 <;> rfl


end RicciFlow.Bamler.Structure
