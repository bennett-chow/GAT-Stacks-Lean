/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RiemannianH1Convergence
import RicciFlow.Analysis.Sobolev.RiemannianEnergyDomain

/-!
# Energy of differences on a proper Riemannian member

The full finite-energy-domain identification lifts scalar classes into the actual
H1 completion. Strong scalar convergence with exact Cheeger-energy convergence
then forces the Cheeger energies of the differences to vanish. No finite-volume
assumption is made. This result uses the fixed smooth Riemannian structure;
it does not assert quadraticity or gradient convergence on a singular limit.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Geometry.Riemannian Integral.Measure
open Analysis.Parabolic.TensorSpectral Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a proper smooth Riemannian member, scalar L2 convergence and exact
finite-energy convergence imply that the energy of the differences vanishes. -/
theorem tendsto_cheegerEnergy_sub_of_scalar_energy_convergence
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {v : ℕ → Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    {u : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hv : ∀ n, cheegerEnergy (riemannianVolumeMeasure I M g) (v n) ≠ (∞ : ℝ≥0∞))
    (hu : cheegerEnergy (riemannianVolumeMeasure I M g) u ≠ (∞ : ℝ≥0∞))
    (hlim : Tendsto v atTop (𝓝 u))
    (hE : Tendsto (fun n => cheegerEnergy (riemannianVolumeMeasure I M g) (v n))
      atTop (𝓝 (cheegerEnergy (riemannianVolumeMeasure I M g) u))) :
    Tendsto (fun n => cheegerEnergy (riemannianVolumeMeasure I M g) (v n - u))
      atTop (𝓝 0) := by
  obtain ⟨U, hU⟩ := (cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric u).mp
    (lt_top_iff_ne_top.mpr hu)
  have hpre (n : ℕ) := (cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric
    (v n)).mp (lt_top_iff_ne_top.mpr (hv n))
  choose V hV using hpre
  have hstrong : Tendsto V atTop (𝓝 U) := by
    apply tendsto_tensorH1_of_scalar_energy_convergence g hmetric
    · simpa only [hV, hU] using hlim
    · simpa only [hV, hU] using hE
  have hdiff : Tendsto (fun n => tensorCovGradL2Compl g 0 0 (V n - U))
      atTop (𝓝 0) := by
    have hh := (tensorCovGradL2Compl g 0 0).continuous.continuousAt.tendsto.comp
      (hstrong.sub_const U)
    simpa only [Function.comp_def, sub_self, map_zero] using hh
  have hn : Tendsto (fun n => ENNReal.ofReal
      (‖tensorCovGradL2Compl g 0 0 (V n - U)‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.tendsto _ |>.comp (hdiff.norm.pow 2)
  have hh := ENNReal.Tendsto.const_mul hn
    (Or.inr (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ (∞ : ℝ≥0∞)))
  simp only [mul_zero] at hh
  convert hh using 1
  funext n
  rw [← hV n, ← hU, ← map_sub, cheegerEnergy_tensorH1ScalarLp_eq g hmetric]
end RicciFlow.Analysis.Sobolev
