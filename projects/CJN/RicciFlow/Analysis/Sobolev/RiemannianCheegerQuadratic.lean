/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RiemannianEnergyDomain


/-! The parallelogram identity for actual Riemannian Cheeger energy. The proof
uses the full finite-energy-domain identification with canonical scalar H1.
If both the sum and difference have finite energy, their H1 representatives
recover the original two classes, which also resolves all infinite cases.
No quadraticity of a singular limit energy is asserted. -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Integral.Measure Analysis.Parabolic.TensorSpectral Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem cheegerEnergy_parallelogram_of_h1
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u v : TensorH1Compl g 0 0) :
    cheegerEnergy (riemannianVolumeMeasure I M g)
        (tensorH1ScalarLpNoncompact g u + tensorH1ScalarLpNoncompact g v) +
      cheegerEnergy (riemannianVolumeMeasure I M g)
        (tensorH1ScalarLpNoncompact g u - tensorH1ScalarLpNoncompact g v) =
      2 * (cheegerEnergy (riemannianVolumeMeasure I M g) (tensorH1ScalarLpNoncompact g u) +
        cheegerEnergy (riemannianVolumeMeasure I M g) (tensorH1ScalarLpNoncompact g v)) := by
  rw [← map_add, ← map_sub]
  simp only [cheegerEnergy_tensorH1ScalarLp_eq g hmetric]
  simp only [map_add, map_sub]
  rw [← mul_add, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    parallelogram_law_with_norm ℝ, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  ring

/-- The actual Cheeger energy of a proper smooth Riemannian member satisfies
the parallelogram identity, including infinite energies. -/
theorem cheegerEnergy_parallelogram
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    cheegerEnergy (riemannianVolumeMeasure I M g) (u + v) +
        cheegerEnergy (riemannianVolumeMeasure I M g) (u - v) =
      2 * (cheegerEnergy (riemannianVolumeMeasure I M g) u +
        cheegerEnergy (riemannianVolumeMeasure I M g) v) := by
  let μ := riemannianVolumeMeasure I M g
  let A := tensorH1ScalarLpNoncompact g
  by_cases hfin : cheegerEnergy μ u < (∞ : ℝ≥0∞) ∧ cheegerEnergy μ v < (∞ : ℝ≥0∞)
  · obtain ⟨U, rfl⟩ := (cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric u).mp hfin.1
    obtain ⟨V, rfl⟩ := (cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric v).mp hfin.2
    exact cheegerEnergy_parallelogram_of_h1 g hmetric U V
  · have htop : cheegerEnergy μ u = (∞ : ℝ≥0∞) ∨ cheegerEnergy μ v = (∞ : ℝ≥0∞) := by
      simpa only [lt_top_iff_ne_top, not_and_or, not_not] using hfin
    have hrhs : 2 * (cheegerEnergy μ u + cheegerEnergy μ v) = (∞ : ℝ≥0∞) := by
      rcases htop with hu | hv
      · simp [hu]
      · simp [hv]
    change cheegerEnergy μ (u + v) + cheegerEnergy μ (u - v) = _
    rw [hrhs]
    by_contra hnot
    obtain ⟨hp, hm⟩ := ENNReal.add_ne_top.mp hnot
    obtain ⟨P, hP⟩ := (cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric (u + v)).mp
      (lt_top_iff_ne_top.mpr hp)
    obtain ⟨Q, hQ⟩ := (cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric (u - v)).mp
      (lt_top_iff_ne_top.mpr hm)
    have hu : u ∈ Set.range A := by
      refine ⟨(1 / 2 : ℝ) • (P + Q), ?_⟩
      simp only [A, map_smul, map_add, hP, hQ]
      module
    have hv : v ∈ Set.range A := by
      refine ⟨(1 / 2 : ℝ) • (P - Q), ?_⟩
      simp only [A, map_smul, map_sub, hP, hQ]
      module
    exact hfin ⟨(cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric u).mpr hu,
      (cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric v).mpr hv⟩

end RicciFlow.Analysis.Sobolev
