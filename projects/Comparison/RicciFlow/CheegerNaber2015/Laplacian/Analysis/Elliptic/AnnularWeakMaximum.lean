/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularPositiveEnergy

/-! A weak maximum principle on the actual noncompact annular H1 space. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Nonpositive weak energy against all nonnegative admissible tests forces the
actual annular scalar representative to be nonpositive almost everywhere. -/
theorem annular_ae_nonpos_of_weak_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (u : annularTensorH1Space g o)
    (hweak : ∀ v : annularTensorH1Space g o,
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ tensorH1ScalarLpNoncompact g v x) →
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 v⟫_ℝ ≤ 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, tensorH1ScalarLpNoncompact g u x ≤ 0 := by
  obtain ⟨w, hw, _, _⟩ := exists_annular_positive_part g o u
  have hnonneg : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ tensorH1ScalarLpNoncompact g w x := hw.mono fun x hx => by
    rw [hx]
    exact le_max_right _ _
  have he := (annular_positive_part_energy_le g o u w hw).trans (hweak w hnonneg)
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
  exact (le_max_left _ _).trans_eq hx.symm

/-- Ordered actual L2 forcing orders genuine annular variational solutions. -/
theorem annular_variational_forcing_order
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (F Hf : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hFH : (F : M → ℝ) ≤ᵐ[riemannianVolumeMeasure I M g] Hf)
    (u v : annularTensorH1Space g o)
    (hu : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 w⟫_ℝ =
        ⟪F, tensorH1ScalarLpNoncompact g w⟫_ℝ)
    (hv : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0 v, tensorCovGradL2Compl g 0 0 w⟫_ℝ =
        ⟪Hf, tensorH1ScalarLpNoncompact g w⟫_ℝ) :
    (tensorH1ScalarLpNoncompact g u : M → ℝ) ≤ᵐ[riemannianVolumeMeasure I M g]
      tensorH1ScalarLpNoncompact g v := by
  have hweak : ∀ w : annularTensorH1Space g o,
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ tensorH1ScalarLpNoncompact g w x) →
      ⟪tensorCovGradL2Compl g 0 0 (u - v), tensorCovGradL2Compl g 0 0 w⟫_ℝ ≤ 0 := by
    intro w hw
    rw [map_sub, inner_sub_left, hu w, hv w, ← inner_sub_left, L2.inner_def]
    apply integral_nonpos_of_ae
    filter_upwards [hFH, hw, Lp.coeFn_sub F Hf] with x hx hwx hsub
    rw [hsub]
    dsimp only [Pi.sub_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hwx (sub_nonpos.mpr hx)
  have hle := annular_ae_nonpos_of_weak_energy g hg hn o hRic (u - v) hweak
  change ∀ᵐ x ∂riemannianVolumeMeasure I M g,
    tensorH1ScalarLpNoncompact g ((u : TensorH1Compl g 0 0) - v) x ≤ 0 at hle
  rw [map_sub] at hle
  filter_upwards [hle, Lp.coeFn_sub (tensorH1ScalarLpNoncompact g u)
    (tensorH1ScalarLpNoncompact g v)] with x hx heq
  rw [heq] at hx
  exact sub_nonpos.mp hx

/-- Nonnegative actual forcing has a nonnegative annular variational solution. -/
theorem annular_variational_nonneg
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x)
    (u : annularTensorH1Space g o)
    (hu : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0 u, tensorCovGradL2Compl g 0 0 w⟫_ℝ =
        ⟪F, tensorH1ScalarLpNoncompact g w⟫_ℝ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ tensorH1ScalarLpNoncompact g u x := by
  have hzero : ((0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ)
      ≤ᵐ[riemannianVolumeMeasure I M g] F := by
    filter_upwards [hF, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hz
    simpa only [hz, Pi.zero_apply] using hx
  have hzvar : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0 (0 : annularTensorH1Space g o),
        tensorCovGradL2Compl g 0 0 w⟫_ℝ = ⟪(0 : Lp ℝ 2 _),
          tensorH1ScalarLpNoncompact g w⟫_ℝ := by
    intro w
    simp only [Submodule.coe_zero, map_zero, inner_zero_left]
  have hh := annular_variational_forcing_order g hg hn o hRic 0 F hzero 0 u hzvar hu
  have hj : tensorH1ScalarLpNoncompact g (0 : annularTensorH1Space g o) = 0 := map_zero _
  rw [hj] at hh
  filter_upwards [hh, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hz
  simpa only [hz, Pi.zero_apply] using hx
end DifferentialGeometry
