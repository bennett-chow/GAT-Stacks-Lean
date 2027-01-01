/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumVariational
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumLaplacian
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularDatumWeakMaximum
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactH1ThresholdEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularWeakMaximum

/-! A weak maximum principle on the actual noncompact annular H1 space. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The given smooth representative of the retained affine variational
solution is pointwise bounded above by one for nonnegative Poisson forcing. -/
theorem annular_variational_datum_le_one
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (d : compactlySupportedSmoothFunctions I M)
    (hi : (d.val : M → ℝ) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o 1)] 1)
    (ho : tsupport (d.val : M → ℝ) ⊆ riemannianBallOf g o 2)
    (hdle : ∀ x, d.val x ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (u : annularTensorH1Space g o) (k : M → ℝ)
    (hk : ContMDiffOn I 𝓘(ℝ) ∞ k {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2})
    (hku : (fun x => k x - d.val x) =ᵐ[riemannianVolumeMeasure I M g]
      tensorH1ScalarLpNoncompact g u)
    (he : ∀ w : annularTensorH1Space g o,
      ⟪tensorCovGradL2Compl g 0 0
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g d⟩ + u),
        tensorCovGradL2Compl g 0 0 w⟫_ℝ =
        ∫ x, ({y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2}.indicator
          (fun y => laplacian (Geometry.Connection.LeviCivita g) g d.val y - δ) x -
            laplacian (Geometry.Connection.LeviCivita g) g d.val x) *
          tensorH1ScalarLpNoncompact g w x ∂riemannianVolumeMeasure I M g)
 :
    ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 → k x ≤ 1 := by
  let T : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g d⟩
  let K : TensorH1Compl g 0 0 := smoothToTensorH1Compl g 0 0 T + u
  have hscalar : TensorRSField.scalar0 T.toCcTensor.toSection = d.val :=
    SmoothCcTensor.scalar0_ofScalar g d
  have hweak : ∀ w : annularTensorH1Space g o,
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ tensorH1ScalarLpNoncompact g w x) →
      ⟪tensorCovGradL2Compl g 0 0 K, tensorCovGradL2Compl g 0 0 w⟫_ℝ ≤ 0 := by
    intro w hw
    rw [he w]
    apply integral_nonpos_of_ae
    filter_upwards [hw] with x hx
    apply mul_nonpos_of_nonpos_of_nonneg _ hx
    by_cases hxA : (riemannianEDistOf g o x).toReal ∈ Ioo 1 2
    · rw [indicator_of_mem (show x ∈ {y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2}
        from hxA)]
      linarith
    · rw [indicator_of_notMem (show x ∉ {y | (riemannianEDistOf g o y).toReal ∈ Ioo 1 2}
        from hxA), annular_datum_laplacian_eq_zero_outside g o d.val.contMDiff hi ho hxA]
      norm_num
  have hKle := annular_datum_ae_le_of_weak_energy g hg hn o hRic T u
    (by norm_num : (0 : ℝ) ≤ 1) (by intro x _; rw [hscalar]; exact hdle x)
    (by intro x _; rw [hscalar]; exact hdle x) hweak
  have hJa : (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 T) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] (d.val : M → ℝ) := by
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [hscalar] using MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2)
  have hkle : ∀ᵐ x ∂riemannianVolumeMeasure I M g, k x ≤ 1 := by
    rw [map_add] at hKle
    filter_upwards [hKle, hku, hJa, Lp.coeFn_add
      (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 T))
      (tensorH1ScalarLpNoncompact g u)] with x hx hxu hxd hsum
    rw [hsum] at hx
    dsimp only [Pi.add_apply] at hx
    rw [hxd] at hx
    change k x - d.val x = tensorH1ScalarLpNoncompact g u x at hxu
    linarith
  let A := {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}
  have hd : Continuous (fun x => (riemannianEDistOf g o x).toReal) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hA : IsOpen A := isOpen_Ioo.preimage hd
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hmin : (fun x => min (k x) 1) =ᵐ[μ.restrict A] k :=
    (ae_restrict_of_ae hkle).mono fun x hx => min_eq_left hx
  have heq := μ.eqOn_open_of_ae_eq hmin hA (hk.continuousOn.inf continuousOn_const)
    hk.continuousOn
  intro x hx
  exact min_eq_left_iff.mp (heq hx)
end DifferentialGeometry
