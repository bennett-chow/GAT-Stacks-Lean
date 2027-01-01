/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalWeightedKernelComparison
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # The printed entropy alternative on its original admitted interval -/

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


/-- The original actual flow and full kernel derive every analytic slab input. -/
theorem weighted_kernel_measure_comparison_bound_printed_entropy_on_interval
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (A : ℝ≥0) (Y : ℝ) (D : ℝ≥0)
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
    (-Y ≤ pointedNashEntropy S.base.metric K s t₀ x₀ ∨
      (t₁ - (t₀ - s) ∈ J.carrier ∧
        -Y ≤ pointedNashEntropy S.base.metric K (t₁ - (t₀ - s)) t₁ x₁)) →
    (conjugateKernelMeasure S.base.metric K t₁ x₁ s).withDensity
        (fun y => ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.base.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal (structureComparisonPrintedConstant (Module.finrank ℝ E) A Y D α₀ α₁) •
        (conjugateKernelMeasure S.base.metric K t₀ x₀ s).withDensity
          (fun y => ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.base.metric K s t₀ x₀ y)))
    := by
  dsimp only
  intro hW hN
  let L1 : ℝ≥0 := ⟨kernelComparisonTimeScale (Module.finrank ℝ E) A *
    (α₀ - α₁) / (1 - α₀),
    (div_pos (mul_pos (kernelComparisonTimeScale_pos _ _) (sub_pos.mpr hα))
      (sub_pos.mpr hα₀)).le⟩
  let loss := entropyScaleChangeLoss (Module.finrank ℝ E) A L1
  have hloss : 0 ≤ loss := entropyScaleChangeLoss_nonneg _ _ _
  apply weighted_kernel_measure_comparison_bound_on_interval hα hα₀ A (Y + loss) D
    S hinterval hregular hflow hK hsr ht₀ ht₁ hslab x₀ x₁ hR hL0 hL1 hW
  rcases hN with hN | ⟨hscale, hN⟩
  · exact Or.inl (by linarith only [hN, hloss])
  · apply Or.inr
    let a := min s (t₁ - (t₀ - s))
    have hab : a < max t₀ t₁ :=
      (min_le_left _ _).trans_lt (hsr.trans_le (ht₀.trans (le_max_left _ _)))
    have hs : s ∈ J.carrier := hslab ⟨le_rfl,
      (hsr.trans_le (ht₀.trans (le_max_left _ _))).le⟩
    have ha : a ∈ J.carrier := by
      rcases le_total s (t₁ - (t₀ - s)) with h | h
      · simpa only [a, min_eq_left h] using hs
      · simpa only [a, min_eq_right h] using hscale
    have hb : max t₀ t₁ ∈ J.carrier := hslab
      ⟨(hsr.trans_le (ht₀.trans (le_max_left _ _))).le, le_rfl⟩
    have hext : Icc a (max t₀ t₁) ⊆ J.carrier := hinterval.out ha hb
    have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hab hext
    have hg : MetricFamilyLocallySmoothOn S.base.metric a (max t₀ t₁) :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hext
    have hreg : Ioo a (max t₀ t₁) ⊆ J.regular :=
      ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hext)).trans hregular
    exact pointedNashEntropy_ge_of_scale_bound S hS (hK a (max t₀ t₁) hab hext)
      hg hreg hext (min_le_left _ _) hsr ht₀ ht₁ (le_max_right _ _)
      (min_le_right _ _) A L1 hR hL1 x₁ Y hN

end RicciFlow.Bamler.Structure
