/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.JointJetConvergence

/-! # Compact smooth convergence of the actual coordinate heat drift -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
variable {P E H M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The contracted Christoffel drift of the actual Laplacian converges jointly
and smoothly when the actual Gram coefficients do. -/
theorem mapCInfConvergence_joint_chartDrift
    (g : ℕ → P → SmoothRiemannianMetric I M) (g₀ : P → SmoothRiemannianMetric I M)
    (p : M) {U : Set (P × E)} (hU : IsOpen U)
    (hUt : ∀ z ∈ U, z.2 ∈ (extChartAt I p).target)
    (hg : ∀ n i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g n z.1) p i j z.2) U)
    (hg₀ : ∀ i j, ContDiffOn ℝ ∞
      (fun z : P × E => chartGramOnE (g₀ z.1) p i j z.2) U)
    (hgram : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n z => chartGramOnE (g n z.1) p i j z.2)
      (fun z => chartGramOnE (g₀ z.1) p i j z.2)) (k : Fin (Module.finrank ℝ E)) :
    MapCInfConvergenceOnCompacts U
      (fun n z => -∑ i, ∑ j, chartInvGramOnE (g n z.1) p i j z.2 *
        chartChristoffel (g n z.1) p i j k z.2)
      (fun z => -∑ i, ∑ j, chartInvGramOnE (g₀ z.1) p i j z.2 *
        chartChristoffel (g₀ z.1) p i j k z.2) := by
  let A : MatJet E (Module.finrank ℝ E) → ℝ := fun J =>
    -∑ i, ∑ j, (Matrix.of J.1)⁻¹ i j * jetChristoffel (chartModelBasis E) J i j k
  have hA (J : MatJet E (Module.finrank ℝ E)) (hJ : (Matrix.of J.1).det ≠ 0) :
      ContDiffAt ℝ ∞ A J :=
    (ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
      (contDiffAt_jetInvGram hJ i j).mul
        (contDiffAt_jetChristoffel (chartModelBasis E) hJ i j k)))).neg
  have heq (a : SmoothRiemannianMetric I M) (z : P × E) (hz : z ∈ U) :
      (-∑ i, ∑ j, chartInvGramOnE a p i j z.2 * chartChristoffel a p i j k z.2) =
        A (jet2 (chartGramPi a p) z.2) := by
    have hs : ContDiffOn ℝ ∞ (chartGramPi a p) (extChartAt I p).target :=
      contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => chartGramOnE_contDiffOn a p i j
    have hd := (hs.contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hUt z hz))).differentiableAt (by simp)
    dsimp only [A]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [chartChristoffel_eq_jet a p hd i j k, jet2_chartGram_invGram]
  have h := RicciFlow.Geometry.Metric.mapCInfConvergence_joint_chartJetOperator
    g g₀ p hU hUt hg hg₀ hgram A hA
  exact h.congr hU (fun n z hz => heq (g n z.1) z hz) (fun z hz => heq (g₀ z.1) z hz)

end RicciFlow.Geometry.Operator
