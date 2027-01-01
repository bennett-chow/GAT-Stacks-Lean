/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRowChart
import RicciFlow.Analysis.Heat.Evolving.LocalPairingLipschitzChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Viscosity
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # The weak chart equation from separate classical heat derivatives

On a stationary Ricci-flat solution the conjugate heat operator in backward
coordinates is the ordinary forward heat operator. Use Qin's chartwise
viscosity-to-weak theorem for the solution and its negative. Each function
itself is the lower contact barrier in the intrinsic upper-test criterion.
-/
open Set Filter MeasureTheory Real
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ENNReal Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
  (g : SmoothRiemannianMetric I M)
  (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
private theorem isViscosity_of_separate_heat {a b : ℝ} (u : ℝ → M → ℝ)
    (hs : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hd : ∀ t ∈ Ioc a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita g) g (u t) x) t) :
    IsViscosityHeatSubsolutionOn (fun _ => g) u a b := by
  apply isViscosityHeatSubsolutionOn_of_lower_supports
  intro t ht x
  refine ⟨u, rfl, (hd t ht x).differentiableAt, ((hs t ht).of_le (by simp)).contMDiffAt,
    Eventually.of_forall (fun _ => le_rfl), ?_⟩
  unfold Analysis.Parabolic.heatOperator
  rw [(hd t ht x).deriv, sub_self]

omit [NeZero (Module.finrank ℝ E)] [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
include hric in
private theorem chart_weak_le_of_viscosity {a b : ℝ} (α : M) (u : ℝ → M → ℝ)
    (hu : IsViscosityHeatSubsolutionOn (fun _ => g) u a b)
    (hL : LocallyLipschitzOn (Ioo a b ×ˢ (extChartAt I α).target)
      (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2)))
    (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure] {φ : ℝ × E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hC : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ioo a b ×ˢ interior (extChartAt I α).target) (hn : ∀ z, 0 ≤ φ z) :
    (∑ i, ∑ j, ∫ z, (chartInvGramOnE g α i j z.2 * chartDensityOnE g α z.2) *
      lineDeriv ℝ (fun w : ℝ × E => u w.1 ((extChartAt I α).symm w.2)) z (0, chartModelBasis E j) *
      fderiv ℝ φ z (0, chartModelBasis E i) ∂μ) ≤
      ∫ z, chartDensityOnE g α z.2 * u z.1 ((extChartAt I α).symm z.2) *
        fderiv ℝ φ z (1, 0) ∂μ := by
  let D := RealTimeInterval.ancient (-a + 1)
  let S := SolutionOn.const g D
  have hS := isSolutionOn_const_of_ricciTensor_eq_zero g hric D
  have hz (t : ℝ) (y : M) : S.scalar t y = 0 := by
    change metricScalarAt g y = 0
    obtain ⟨v, hv⟩ := Tensor0SBundle.exists_orthonormal_basis g y
    rw [metricScalarAt_eq_orthonormal_trace g y v hv]
    simp only [hric, Finset.sum_const_zero]
  have hφlip : LocallyLipschitz φ :=
    (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).locallyLipschitz
  apply conjugate_heat_weak_le_in_chart_of_upper_tests S hS 0 isOpen_Ioo (J := Ioo a b)
    (fun t ht => by simp [D]; linarith [ht.1]) α
    (hL.mono (prod_mono Subset.rfl interior_subset)) _ μ
    hφlip.locallyLipschitzOn hC hsupp hn
  intro z h ψ hψ hmax
  rw [hz, zero_mul, add_zero]
  exact RicciFlow.Analysis.Heat.Evolving.chart_upper_test_of_isViscosityHeatSubsolutionOn
    (fun _ => g) hu α ⟨h.1, interior_subset h.2⟩ ψ hψ hmax

omit [NeZero (Module.finrank ℝ E)] in
include hric in
/-- Equality for every nonnegative smooth compact test in a coordinate cylinder. -/
theorem chart_weak_eq_of_separate_heat_of_nonneg_test {a b : ℝ} (α : M)
    (u : ℝ → M → ℝ) (hs : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hd : ∀ t ∈ Ioc a b, ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita g) g (u t) x) t)
    (hL : LocallyLipschitzOn (Ioo a b ×ˢ (extChartAt I α).target)
      (fun z : ℝ × E => u z.1 ((extChartAt I α).symm z.2)))
    (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure] {φ : ℝ × E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hC : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ioo a b ×ˢ interior (extChartAt I α).target) (hn : ∀ z, 0 ≤ φ z) :
    (∑ i, ∑ j, ∫ z, (chartInvGramOnE g α i j z.2 * chartDensityOnE g α z.2) *
      lineDeriv ℝ (fun w : ℝ × E => u w.1 ((extChartAt I α).symm w.2)) z (0, chartModelBasis E j) *
      fderiv ℝ φ z (0, chartModelBasis E i) ∂μ) =
      ∫ z, chartDensityOnE g α z.2 * u z.1 ((extChartAt I α).symm z.2) *
        fderiv ℝ φ z (1, 0) ∂μ := by
  apply le_antisymm (chart_weak_le_of_viscosity g hric α u
    (isViscosity_of_separate_heat g u hs hd) hL μ hφ hC hsupp hn)
  have hd' (t : ℝ) (ht : t ∈ Ioc a b) (x : M) : HasDerivAt (fun r => -u r x)
      (laplacian (LeviCivita g) g (fun y => -u t y) x) t := by
    have hf : (fun y => -u t y) = (-1 : ℝ) • u t := by ext; simp
    rw [hf, laplacian_const_smul (LeviCivita g) g (-1)
      (fun y => (hs t ht).mdifferentiableAt (x := y) (by simp))
        (gradientFun_mdiffAt g (hs t ht) x), neg_one_mul]
    exact (hd t ht x).neg
  have H := chart_weak_le_of_viscosity g hric α (fun t x => -u t x)
    (isViscosity_of_separate_heat g _ (fun t ht => (hs t ht).neg) hd') hL.neg μ hφ hC hsupp hn
  have hneg (z v : ℝ × E) :
      lineDeriv ℝ (fun w : ℝ × E => -u w.1 ((extChartAt I α).symm w.2)) z v =
      -lineDeriv ℝ (fun w : ℝ × E => u w.1 ((extChartAt I α).symm w.2)) z v := by
    simp only [lineDeriv, deriv.fun_neg]
  simpa only [hneg, mul_neg, neg_mul, integral_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using H

end
end BryantBlueprint.SphericalEnd
