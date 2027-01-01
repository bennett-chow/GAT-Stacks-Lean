/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.SmallLaplacianCutoffs
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernelConservativity

/-!
# Conservation of the actual complete exhaustion heat kernel

Constructed geometric cutoffs close the mass-one proof under completeness and
a global Ricci lower bound in dimension at least two. No kernel normalization
or cutoff existence is assumed.
-/
noncomputable section
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open _root_.Manifold Set Filter _root_.MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)

theorem regularExhaustionHeatKernel_mass_one_complete
    (hg : RiemannianMetricComplete g) (hm : 1 ≤ m) (a : ℝ) (ha : 0 < a)
    (hRic : ricciBoundedBelowOn g univ (-(m : ℝ) * a))
    (t : ℝ) (ht : 0 < t) (x : M) :
    (∫⁻ y, ENNReal.ofReal (regularExhaustionHeatKernel I g t ht (x, y))
      ∂riemannianVolumeMeasure I M g) = 1 := by
  have hdim : Module.finrank ℝ (MorseModel (m + 1)) = m + 1 := by
    simp only [MorseModel, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨χ, hχ, hχc, hχr, hχx, hχl⟩ := exists_small_laplacian_cutoffs_scaled
    g hg (by rw [hdim]; omega) x a ha (by simpa only [hdim, Nat.add_sub_cancel] using hRic)
  let f : ℕ → C^∞⟮I, M; ℝ⟯ := fun n => ⟨χ n, hχ n⟩
  let C := a * DifferentialGeometry.Analysis.ricciCutoffGapBound
    (Module.finrank ℝ (MorseModel (m + 1)))
  have hC : 0 ≤ C := mul_nonneg ha.le
    (DifferentialGeometry.Analysis.ricci_cutoff_gap_bound_pos (by rw [hdim]; omega)).le
  apply regularExhaustionHeatKernel_mass_one_of_cutoffs I g f hχc
    (fun n y => (hχr n y).2) (fun n => C / ((n : ℝ) + 1))
    (fun n => div_nonneg hC (by positivity)) ?_ ?_ x ?_ t ht
  · intro n y
    change |ΔG g (⟨χ n, hχ n⟩ : C^∞⟮I, M; ℝ⟯) y| ≤ _
    rw [← laplacian_levi_eq g (hχ n) y]
    exact hχl n y
  · have hh : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [mul_zero, mul_one_div] using hh
  · change Tendsto (fun n => χ n x) atTop (𝓝 1)
    simpa only [hχx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
