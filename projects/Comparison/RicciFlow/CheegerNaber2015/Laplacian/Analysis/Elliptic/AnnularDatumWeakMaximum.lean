/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumPositivePart
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactH1ThresholdEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularWeakMaximum

/-! A weak maximum principle on the actual noncompact annular H1 space. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual smooth datum below a nonnegative constant on both zero regions,
plus an annular H1 perturbation with nonpositive weak energy, stays below that constant. -/
theorem annular_datum_ae_le_of_weak_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (d : SmoothCcTensorH1 g 0 0) (u : annularTensorH1Space g o)
    {c : ℝ} (hc : 0 ≤ c)
    (hi : ∀ x ∈ riemannianBallOf g o 1, TensorRSField.scalar0 d.toCcTensor.toSection x ≤ c)
    (ho : ∀ x ∉ riemannianBallOf g o 2, TensorRSField.scalar0 d.toCcTensor.toSection x ≤ c)
    (hweak : ∀ v : annularTensorH1Space g o,
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ tensorH1ScalarLpNoncompact g v x) →
      ⟪tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 d + u),
        tensorCovGradL2Compl g 0 0 v⟫_ℝ ≤ 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 d + u) x ≤ c := by
  obtain ⟨w, hw, _, _⟩ := exists_annular_datum_positive_part g o d u hc hi ho
  have hnonneg : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ tensorH1ScalarLpNoncompact g w x := hw.mono fun x hx => by
    rw [hx]
    exact le_max_right _ _
  have he := (tensorH1_positive_threshold_energy_le g
    (smoothToTensorH1Compl g 0 0 d + u) w hc hw).trans (hweak w hnonneg)
  obtain ⟨C, hC, hcoercive⟩ := exists_annularTensorH1Space_coercivity g hg hn o hRic
  have hwzero : w = 0 := by
    have hnw := hcoercive w
    have hh : C * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC.le he
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hj : tensorH1ScalarLpNoncompact g w = 0 := by rw [hwzero]; exact map_zero _
  rw [hj] at hw
  filter_upwards [hw, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hz
  rw [hz] at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx.symm)
end DifferentialGeometry
