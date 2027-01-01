/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Sobolev.ScalarH10PositiveTests
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Sobolev.DistributionH1Energy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10WeakSupport
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactScalarH1Energy
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.SmoothDistanceLaplacian
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RemoteDistanceDistribution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScaledLocalRicciCutoff
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicH10Orthogonality
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RicciBoundLimit
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalDoubling
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.HarmonicDistanceApproximation
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.LocalH1GradientDifference

/-! Weak energy identity using an actual nonnegative H1_0 comparison test. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem harmonic_error_energy_of_nonnegative_test
    (g : SmoothRiemannianMetric I M) {V : Set M} {f : M → ℝ} {Q ν : ℝ}
    (hΔ : IsLaplacianLEDistributionalOn g f (fun _ => Q) V)
    (u₀ u χ : TensorH1Compl g 0 0)
    (hrep₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ V → tensorH1ScalarLpNoncompact g u₀ x = f x)
    (P : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hP : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ V → P x = 1)
    (htrace : u - u₀ + ν • χ ∈ scalarH10 g V)
    (hpos : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ tensorH1ScalarLpNoncompact g (u - u₀ + ν • χ) x)
    (horth : ⟪tensorCovGradL2Compl g 0 0 u,
      tensorCovGradL2Compl g 0 0 (u - u₀)⟫_ℝ = 0) :
    ‖tensorCovGradL2Compl g 0 0 (u - u₀)‖ ^ 2 ≤
      ν * ⟪tensorCovGradL2Compl g 0 0 u₀, tensorCovGradL2Compl g 0 0 χ⟫_ℝ +
        Q * ⟪P, tensorH1ScalarLpNoncompact g (u - u₀ + ν • χ)⟫_ℝ := by
  let D := tensorCovGradL2Compl g 0 0
  let J := tensorH1ScalarLpNoncompact g
  let l : TensorH1Compl g 0 0 →L[ℝ] ℝ :=
    -((innerSL ℝ (D u₀)).comp D + Q • (innerSL ℝ P).comp J)
  have htest (T : SmoothCcTensorH1 g 0 0)
      (hTs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ V)
      (hT0 : ∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) :
      l (smoothToTensorH1Compl g 0 0 T) ≤ 0 := by
    have hh := tensorH1_energy_ge_of_local_distributional_laplacian g hΔ u₀ hrep₀ T hTs hT0
    have heq : ⟪P, J (smoothToTensorH1Compl g 0 0 T)⟫_ℝ =
        ∫ x, TensorRSField.scalar0 T.toCcTensor.toSection x ∂riemannianVolumeMeasure I M g := by
      rw [L2.inner_def]
      have hrep : (J (smoothToTensorH1Compl g 0 0 T) : M → ℝ)
          =ᵐ[riemannianVolumeMeasure I M g] TensorRSField.scalar0 T.toCcTensor.toSection := by
        dsimp only [J]
        rw [tensorH1ScalarLpNoncompact_smooth]
        exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2)
      apply integral_congr_ae
      filter_upwards [hP, hrep] with x hx hxT
      change J (smoothToTensorH1Compl g 0 0 T) x * P x = _
      rw [hxT]
      by_cases hxs : x ∈ tsupport (TensorRSField.scalar0 T.toCcTensor.toSection)
      · rw [hx (hTs hxs), mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul]
    change -(⟪D u₀, D (smoothToTensorH1Compl g 0 0 T)⟫_ℝ +
      Q * ⟪P, J (smoothToTensorH1Compl g 0 0 T)⟫_ℝ) ≤ 0
    rw [heq]
    rw [integral_const_mul] at hh
    linarith
  have hh := scalarH10_linear_le_of_nonnegative_smooth_tests g V l htest
    ⟨u - u₀ + ν • χ, htrace⟩ hpos
  change -(⟪D u₀, D (u - u₀ + ν • χ)⟫_ℝ +
    Q * ⟪P, J (u - u₀ + ν • χ)⟫_ℝ) ≤ 0 at hh
  rw [map_add, map_smul, inner_add_right, real_inner_smul_right] at hh
  have hid : ‖D (u - u₀)‖ ^ 2 = -⟪D u₀, D (u - u₀)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have ho : ⟪D u, D u - D u₀⟫_ℝ = 0 := by
      simpa only [map_sub] using horth
    rw [map_sub, inner_sub_left, ho]
    ring
  rw [hid]
  linarith
end DifferentialGeometry

/-! Actual positive Sobolev tests and their volume-controlled scalar mass. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem positive_cutoff_test_and_mass
    (g : SmoothRiemannianMetric I M) {U V : Set M} (hUV : U ⊆ V)
    (hV : MeasurableSet V) (hμV : riemannianVolumeMeasure I M g V ≠ ⊤)
    {ν : ℝ} (hν : 0 ≤ ν) (w : TensorH1Compl g 0 0) (hw : w ∈ scalarH10 g U)
    (hwb : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      (x ∈ U → |tensorH1ScalarLpNoncompact g w x| ≤ ν) ∧
      (x ∉ U → tensorH1ScalarLpNoncompact g w x = 0))
    (χ : compactlySupportedSmoothFunctions I M)
    (hχs : tsupport (χ.val : M → ℝ) ⊆ V)
    (hχb : ∀ x, 0 ≤ χ.val x ∧ χ.val x ≤ 1)
    (hχU : ∀ x ∈ U, χ.val x = 1) :
    let Hχ := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g χ⟩
    let v := w + ν • Hχ
    v ∈ scalarH10 g V ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ tensorH1ScalarLpNoncompact g v x) ∧
      ⟪indicatorConstLp 2 hV hμV (1 : ℝ), tensorH1ScalarLpNoncompact g v⟫_ℝ ≤
        2 * ν * (riemannianVolumeMeasure I M g).real V := by
  intro Hχ v
  let J := tensorH1ScalarLpNoncompact g
  let μ := riemannianVolumeMeasure I M g
  have hH : Hχ ∈ scalarH10 g V := by
    apply smooth_mem_scalarH10 g
    simpa only [SmoothCcTensor.scalar0_ofScalar] using hχs
  have hv : v ∈ scalarH10 g V :=
    (scalarH10 g V).add_mem (scalarH10_mono g hUV hw) ((scalarH10 g V).smul_mem ν hH)
  have hHrep : (J Hχ : M → ℝ) =ᵐ[μ] (χ.val : M → ℝ) := by
    dsimp only [J, Hχ]
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g χ) 2)
  have hvrep : (J v : M → ℝ) =ᵐ[μ] fun x => J w x + ν * χ.val x := by
    dsimp only [J, v]
    rw [map_add, map_smul]
    filter_upwards [hHrep, Lp.coeFn_smul ν (J Hχ), Lp.coeFn_add (J w) (ν • J Hχ)]
      with x hx hsm hadd
    rw [hadd]
    change J w x + (ν • J Hχ) x = J w x + ν * χ.val x
    rw [hsm]
    change J w x + ν * J Hχ x = J w x + ν * χ.val x
    rw [hx]
  have hvb : ∀ᵐ x ∂μ, 0 ≤ J v x ∧ J v x ≤ 2 * ν := by
    filter_upwards [hwb, hvrep] with x hx hxr
    rw [hxr]
    by_cases hxU : x ∈ U
    · have hb := abs_le.mp (hx.1 hxU)
      rw [hχU x hxU, mul_one]
      constructor <;> linarith
    · rw [hx.2 hxU, zero_add]
      exact ⟨mul_nonneg hν (hχb x).1,
        (mul_le_of_le_one_right hν (hχb x).2).trans (by linarith)⟩
  refine ⟨hv, hvb.mono (fun _ hx => hx.1), ?_⟩
  let P : Lp ℝ 2 μ := indicatorConstLp 2 hV hμV 1
  change ⟪P, J v⟫_ℝ ≤ 2 * ν * μ.real V
  rw [L2.inner_def]
  change (∫ x, J v x * P x ∂μ) ≤ 2 * ν * μ.real V
  have hprod : Integrable (fun x => J v x * P x) μ :=
    (Lp.memLp (J v)).integrable_mul (Lp.memLp P)
  have hbound : Integrable (V.indicator (fun _ : M => 2 * ν)) μ :=
    (integrableOn_const hμV).integrable_indicator hV
  have hi := integral_mono_ae hprod hbound (by
    filter_upwards [hvb, indicatorConstLp_coeFn (p := 2) (hs := hV) (hμs := hμV)
      (c := (1 : ℝ))] with x hx hxP
    change J v x * P x ≤ V.indicator (fun _ : M => 2 * ν) x
    rw [hxP]
    by_cases hxV : x ∈ V
    · simpa only [indicator_of_mem hxV, mul_one] using hx.2
    · simp only [indicator_of_notMem hxV, mul_zero, le_refl])
  rw [integral_indicator hV, integral_const, smul_eq_mul] at hi
  simpa only [Measure.real, Measure.restrict_apply_univ, mul_comm] using hi
end DifferentialGeometry

/-! A local value and cutoff-Laplacian bound controls the actual H1 pairing. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem compact_cutoff_energy_le_volume
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    (χ : compactlySupportedSmoothFunctions I M) {V : Set M}
    (hV : MeasurableSet V) (hμV : riemannianVolumeMeasure I M g V ≠ ⊤)
    (hχs : tsupport (χ.val : M → ℝ) ⊆ V)
    {f : M → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hrep : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ V → tensorH1ScalarLpNoncompact g u x = f x)
    (hf : ∀ x ∈ V, |f x| ≤ A)
    (hΔ : ∀ x ∈ V, |laplacian (LeviCivita g) g χ.val x| ≤ B) :
    ⟪tensorCovGradL2Compl g 0 0 u,
      tensorCovGradL2Compl g 0 0
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g χ⟩)⟫_ℝ ≤
      A * B * (riemannianVolumeMeasure I M g).real V := by
  let J := tensorH1ScalarLpNoncompact g
  let μ := riemannianVolumeMeasure I M g
  let P := (memLp_laplacian_compact_smooth g χ).toLp (laplacian (LeviCivita g) g χ.val)
  have hzero (x : M) (hx : x ∉ V) : laplacian (LeviCivita g) g χ.val x = 0 := by
    have he : (χ.val : M → ℝ) =ᶠ[𝓝 x] (fun _ => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hχs h))
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g χ.val.contMDiff.contMDiffAt
      contMDiffAt_const he, laplacian_const]
  rw [real_inner_comm, tensorH1_compact_scalar_energy, L2.inner_def, ← integral_neg]
  change (∫ x, -(J u x * P x) ∂μ) ≤ A * B * μ.real V
  have hi : Integrable (fun x => -(J u x * P x)) μ :=
    ((Lp.memLp (J u)).integrable_mul (Lp.memLp P)).neg
  have hb : Integrable (V.indicator (fun _ : M => A * B)) μ :=
    (integrableOn_const hμV).integrable_indicator hV
  have hle := integral_mono_ae hi hb (by
    filter_upwards [hrep, MemLp.coeFn_toLp (memLp_laplacian_compact_smooth g χ)]
      with x hx hxP
    change -(J u x * P x) ≤ V.indicator (fun _ : M => A * B) x
    rw [hxP]
    by_cases hxV : x ∈ V
    · rw [indicator_of_mem hxV, hx hxV]
      calc
        -(f x * laplacian (LeviCivita g) g χ.val x) ≤
            |-(f x * laplacian (LeviCivita g) g χ.val x)| := le_abs_self _
        _ = |f x| * |laplacian (LeviCivita g) g χ.val x| := by rw [abs_neg, abs_mul]
        _ ≤ A * B := mul_le_mul (hf x hxV) (hΔ x hxV) (abs_nonneg _) hA
    · rw [indicator_of_notMem hxV, hzero x hxV, mul_zero, neg_zero])
  rw [integral_indicator hV, integral_const, smul_eq_mul] at hle
  simpa only [Measure.real, Measure.restrict_apply_univ, mul_comm] using hle
end DifferentialGeometry

/-! Energy error controlled by local values, cutoff Laplacian and local volume. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem harmonic_error_energy_le_cutoff_volume
    (g : SmoothRiemannianMetric I M) {U V : Set M} (hUV : U ⊆ V)
    (hV : MeasurableSet V) (hμV : riemannianVolumeMeasure I M g V ≠ ⊤)
    {ν Q A B : ℝ} (hν : 0 ≤ ν) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    {f : M → ℝ} (hΔ : IsLaplacianLEDistributionalOn g f (fun _ => Q) V)
    (u₀ u : TensorH1Compl g 0 0) (htrace : u - u₀ ∈ scalarH10 g U)
    (hrep₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ V → tensorH1ScalarLpNoncompact g u₀ x = f x)
    (hf : ∀ x ∈ V, |f x| ≤ A)
    (hwb : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      (x ∈ U → |tensorH1ScalarLpNoncompact g (u - u₀) x| ≤ ν) ∧
      (x ∉ U → tensorH1ScalarLpNoncompact g (u - u₀) x = 0))
    (horth : ⟪tensorCovGradL2Compl g 0 0 u,
      tensorCovGradL2Compl g 0 0 (u - u₀)⟫_ℝ = 0)
    (χ : compactlySupportedSmoothFunctions I M)
    (hχs : tsupport (χ.val : M → ℝ) ⊆ V)
    (hχb : ∀ x, 0 ≤ χ.val x ∧ χ.val x ≤ 1)
    (hχU : ∀ x ∈ U, χ.val x = 1)
    (hχΔ : ∀ x ∈ V, |laplacian (LeviCivita g) g χ.val x| ≤ B) :
    ‖tensorCovGradL2Compl g 0 0 (u - u₀)‖ ^ 2 ≤
      ν * (A * B + 2 * Q) * (riemannianVolumeMeasure I M g).real V := by
  let μ := riemannianVolumeMeasure I M g
  let D := tensorCovGradL2Compl g 0 0
  let J := tensorH1ScalarLpNoncompact g
  let Hχ := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g χ⟩
  let v := u - u₀ + ν • Hχ
  let P : Lp ℝ 2 μ := indicatorConstLp 2 hV hμV 1
  obtain ⟨hv, hv0, hmass⟩ := positive_cutoff_test_and_mass g hUV hV hμV hν
    (u - u₀) htrace hwb χ hχs hχb hχU
  have hP : ∀ᵐ x ∂μ, x ∈ V → P x = 1 := indicatorConstLp_coeFn_mem
  have he := harmonic_error_energy_of_nonnegative_test g hΔ u₀ u Hχ hrep₀ P hP
    hv hv0 horth
  have hpair := compact_cutoff_energy_le_volume g u₀ χ hV hμV hχs hA hrep₀ hf hχΔ
  have hp := mul_le_mul_of_nonneg_left hpair hν
  have hm := mul_le_mul_of_nonneg_left hmass hQ
  calc
    ‖D (u - u₀)‖ ^ 2 ≤ ν * ⟪D u₀, D Hχ⟫_ℝ + Q * ⟪P, J v⟫_ℝ := he
    _ ≤ ν * (A * B * μ.real V) + Q * (2 * ν * μ.real V) := add_le_add hp hm
    _ = ν * (A * B + 2 * Q) * μ.real V := by ring
end DifferentialGeometry

/-! Exact radius and curvature budgets for the harmonic-distance application. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

private theorem normalized_distance_distribution_on_double_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o p : M)
    (c : ℝ) {R L τ : ℝ} (hR : 0 < R) (hL : 2 < L) (hτ : 0 ≤ τ)
    (hfar : L * R ≤ (riemannianEDistOf g o p).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2)) :
    IsLaplacianLEDistributionalOn g (fun x => (riemannianEDistOf g p x).toReal - c)
      (fun _ => (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (L - 2) +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt τ) / R)
      (riemannianBallOf g o (2 * R)) := by
  let s := (L - 2) * R / 2
  let q := Real.sqrt τ / R
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hs : 0 < s := div_pos (mul_pos (sub_pos.mpr hL) hR) (by norm_num)
  have hq : 0 ≤ q := div_nonneg (Real.sqrt_nonneg τ) hR.le
  have hp : 2 * R + s ≤ (riemannianEDistOf g o p).toReal := by
    apply le_trans _ hfar
    dsimp only [s]
    nlinarith
  have hcoef : m * (-(q ^ 2)) = m * (-τ) / R ^ 2 := by
    dsimp only [q]
    rw [div_pow, Real.sq_sqrt hτ]
    ring
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R + 3 * s))
      (m * (-(q ^ 2))) := by
    rw [hcoef]
    apply ricciBoundedBelowOn_mono _ hRic
    apply riemannianBallOf_mono
    dsimp only [s]
    nlinarith
  have hh := riemannian_normalized_distance_isLaplacianLEDistributionalOn_ball
    g hg o p c hs hq hp hRic'
  have hbound : 2 * m / s + m * q = (4 * m / (L - 2) + m * Real.sqrt τ) / R := by
    dsimp only [s, q]
    field_simp
    ring
  change IsLaplacianLEDistributionalOn g _ (fun _ => 2 * m / s + m * q) _ at hh
  simpa only [hbound, m] using hh
end DifferentialGeometry

/-! The larger-ball distance comparison has a fixed dimensional scale bound. -/
noncomputable section
namespace DifferentialGeometry
private theorem double_distance_error_le_dimensional
    {m L τ R : ℝ} (hm : 0 ≤ m) (hL : 15 ≤ L)
    (hτsmall : τ ≤ 1 / 16) (hR : 0 < R) :
    (4 * m / (L - 2) + m * Real.sqrt τ) / R ≤ m / R := by
  apply div_le_div_of_nonneg_right _ hR.le
  have hsqrt : Real.sqrt τ ≤ 1 / 4 := by
    have hh := Real.sqrt_le_sqrt hτsmall
    norm_num at hh
    exact hh
  have hfirst : 4 * m / (L - 2) ≤ m / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < L - 2)).mpr
    nlinarith [mul_nonneg hm (show 0 ≤ L - 10 by linarith)]
  have hsecond := mul_le_mul_of_nonneg_left hsqrt hm
  linarith
end DifferentialGeometry

/-! Quantitative energy error for the actual harmonic replacement of remote distance. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem harmonic_distance_energy_le_double_ball_volume
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o p : M)
    {R L τ ν : ℝ} (hR : 0 < R) (hL : 15 ≤ L) (hτ : 0 ≤ τ)
    (hτsmall : τ ≤ 1 / 16) (hν : 0 ≤ ν)
    (hfar : L * R ≤ (riemannianEDistOf g o p).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2))
    (u₀ u : TensorH1Compl g 0 0) (b : M → ℝ)
    (htrace : u - u₀ ∈ scalarH10 g (riemannianBallOf g o R))
    (hrep₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ riemannianBallOf g o (2 * R) →
      tensorH1ScalarLpNoncompact g u₀ x =
        (riemannianEDistOf g p x).toReal - (riemannianEDistOf g p o).toReal)
    (hbrep : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ riemannianBallOf g o R →
      tensorH1ScalarLpNoncompact g u x = b x)
    (hb : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R))
    (hbΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0)
    (herr : ∀ x ∈ riemannianBallOf g o R,
      |b x - ((riemannianEDistOf g p x).toReal - (riemannianEDistOf g p o).toReal)| ≤ ν) :
    ‖tensorCovGradL2Compl g 0 0 (u - u₀)‖ ^ 2 ≤
      (2 * ν / R) * (((Module.finrank ℝ E - 1 : ℕ) : ℝ) +
        localRicciCutoffBound (Module.finrank ℝ E)) *
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (2 * R)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let K := localRicciCutoffBound (Module.finrank ℝ E)
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o R
  let V := riemannianBallOf g o (2 * R)
  let f := fun x => (riemannianEDistOf g p x).toReal - (riemannianEDistOf g p o).toReal
  let J := tensorH1ScalarLpNoncompact g
  let w := u - u₀
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hV : IsOpen V := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hUV : U ⊆ V := riemannianBallOf_mono g o (by linarith)
  have hμV : μ V ≠ ⊤ :=
    (riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < 2 * R)).2
  have hRic2 : ricciBoundedBelowOn g V (-m / R ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-τ) / R ^ 2)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      nlinarith [mul_nonneg hm (show 0 ≤ 1 - τ by linarith)]
    · apply ricciBoundedBelowOn_mono _ hRic
      apply riemannianBallOf_mono
      nlinarith
  obtain ⟨χ, hχ, hχc, hχs, hχb, hχone, _, hχΔ⟩ :=
    exists_smooth_cutoff_of_local_ricci_at_radius g hg hn o hR hRic2
  have hχV : tsupport χ ⊆ V := by
    intro x hx
    have hd := ENNReal.toReal_le_of_le_ofReal
      (by positivity : 0 ≤ (3 : ℝ) / 2 * R) (hχs hx)
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)).mpr
    linarith
  have hχU (x : M) (hx : x ∈ U) : χ x = 1 := by
    apply hχone
    change riemannianEDistOf g o x ≤ ENNReal.ofReal R
    exact le_of_lt hx
  let Q := (4 * m / (L - 2) + m * Real.sqrt τ) / R
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact div_nonneg (add_nonneg (div_nonneg (by positivity) (by linarith))
      (mul_nonneg hm (Real.sqrt_nonneg _))) hR.le
  have hQbound : Q ≤ m / R := double_distance_error_le_dimensional hm hL hτsmall hR
  have hΔ := normalized_distance_distribution_on_double_ball g hg o p
    ((riemannianEDistOf g p o).toReal) hR (by linarith : 2 < L) hτ hfar hRic
  have hf (x : M) (hx : x ∈ V) : |f x| ≤ 2 * R := by
    have hxo : dist o x < 2 * R := ENNReal.toReal_lt_of_lt_ofReal hx
    have hh := (LipschitzWith.dist_right p).dist_le_mul x o
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hh
    change |dist p x - dist p o| ≤ 2 * R
    exact hh.trans (by rw [dist_comm]; exact hxo.le)
  obtain ⟨G, _, _, hzero, _⟩ := scalarH10_exists_weak_gradient_zero_off g hU.measurableSet w htrace
  have hwb : ∀ᵐ x ∂μ, (x ∈ U → |J w x| ≤ ν) ∧ (x ∉ U → J w x = 0) := by
    have hsub : (J w : M → ℝ) =ᵐ[μ] fun x => J u x - J u₀ x := by
      dsimp only [J, w]
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub, hzero, hrep₀, hbrep] with x hx hz hx₀ hxb
    refine ⟨?_, fun hxu => (hz hxu).1⟩
    intro hxU
    rw [hx, hxb hxU, hx₀ (hUV hxU)]
    exact herr x hxU
  have hbrest : (J u : M → ℝ) =ᵐ[μ.restrict U] b :=
    (ae_restrict_iff' hU.measurableSet).mpr hbrep
  have horth := tensorH1_energy_orthogonal_scalarH10_of_harmonic
    g u hU hb hbΔ hbrest w htrace
  let χc : compactlySupportedSmoothFunctions I M := ⟨⟨χ, hχ⟩, hχc⟩
  have he := harmonic_error_energy_le_cutoff_volume g hUV hV.measurableSet hμV hν hQ
    (show 0 ≤ 2 * R by positivity) hΔ u₀ u htrace hrep₀ hf hwb horth χc hχV hχb hχU
    (fun x _ => hχΔ x)
  have hAB : 2 * R * (K / R ^ 2) = 2 * K / R := by
    field_simp
  have hcoef : ν * (2 * R * (K / R ^ 2) + 2 * Q) ≤ (2 * ν / R) * (m + K) := by
    rw [hAB]
    calc
      ν * (2 * K / R + 2 * Q) ≤ ν * (2 * K / R + 2 * (m / R)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hQbound (show (0 : ℝ) ≤ 2 by norm_num))) hν
      _ = (2 * ν / R) * (m + K) := by ring
  exact he.trans (mul_le_mul_of_nonneg_right hcoef measureReal_nonneg)
end DifferentialGeometry

/-! Dimension-only volume ratio for the local harmonic error estimate. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem harmonic_error_double_ball_volume
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {R : ℝ} (hR : 0 < R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R ^ 2)) :
    let μ := riemannianVolumeMeasure I M g
    let D := doublingConstant (Module.finrank ℝ E) (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    0 < D ∧ 0 < μ.real (riemannianBallOf g o R) ∧
      μ (riemannianBallOf g o (2 * R)) ≠ ⊤ ∧
      μ.real (riemannianBallOf g o (2 * R)) ≤ D * μ.real (riemannianBallOf g o R) := by
  intro μ D
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD : 0 < D := doublingConstant_pos _ _ hn (by positivity)
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R))
      (-(4 * m) / (2 * R) ^ 2) := by
    convert hRic using 1
    dsimp only [m]
    field_simp
    ring
  have hvol := riemannianBallOf_volume_doubling g hg o hn (by positivity : 0 ≤ 4 * m)
    hR (by linarith : R ≤ 2 * R) (le_refl (2 * R)) hRic'
  have hsmall := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hbig := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < 2 * R)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsmall.2) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] at hh
  exact ⟨hD, ENNReal.toReal_pos hsmall.1 hsmall.2, hbig.2, hh⟩
end DifferentialGeometry

/-! Uniform and gradient-energy approximation with actual weak gradients. -/
noncomputable section
universe uE uH uM
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis Analysis.Parabolic.TensorSpectral Analysis.Sobolev.IntrinsicLp Integral.Measure
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Uniform harmonic approximation of normalized remote distance, together with
normalized energy control of the actual gradient difference. The constants precede
the manifold, metric and radius; curvature is controlled only on the large ball. -/
theorem exists_harmonic_distance_approximation_energy_constants
    (n : ℕ) (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ (o p₁ p₂ : M) (R : ℝ), 0 < R →
        let f := fun y => (riemannianEDistOf g p₁ y).toReal - (riemannianEDistOf g p₁ o).toReal
        let e := fun y => (riemannianEDistOf g p₁ y).toReal +
          (riemannianEDistOf g p₂ y).toReal - (riemannianEDistOf g p₁ p₂).toReal
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
          ((((n - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2) →
        L * R ≤ (riemannianEDistOf g o p₁).toReal →
        L * R ≤ (riemannianEDistOf g o p₂).toReal → e o ≤ τ * R →
        ∃ (F : M → ℝ) (Lf : ℝ≥0) (u₀ u : TensorH1Compl g 0 0) (b : M → ℝ),
          HasCompactSupport F ∧
          (∀ x z, edist (F x) (F z) ≤ (Lf : ℝ≥0∞) * riemannianEDistOf g x z) ∧
          F =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (2 * R))] f ∧
          (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F ∧
          u - u₀ ∈ scalarH10 g (riemannianBallOf g o R) ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R) ∧
          b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
          (∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0) ∧
          (∀ x ∈ riemannianBallOf g o R, |b x - f x| ≤ ε * R) ∧
          ‖tensorCovGradL2Compl g 0 0 (u - u₀)‖ ^ 2 /
            (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) ≤ ε ∧
          ∃ G : ∀ x : M, TangentSpace I x,
            HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g (u - u₀)) G ∧
            MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
              (riemannianVolumeMeasure I M g) ∧
            (∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ riemannianBallOf g o R →
              tensorH1ScalarLpNoncompact g (u - u₀) x = b x - f x) ∧
            (∫ x in riemannianBallOf g o R, g.inner x (G x) (G x)
              ∂riemannianVolumeMeasure I M g) /
                (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) ≤ ε ∧
            G =ᵐ[(riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o R)]
              (fun x => gradFun g b x - gradFun g f x) ∧
            IntegrableOn (fun x =>
              g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x))
              (riemannianBallOf g o R) (riemannianVolumeMeasure I M g) ∧
            (∫ x in riemannianBallOf g o R,
              g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x)
              ∂riemannianVolumeMeasure I M g) /
                (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) ≤ ε := by
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let K := localRicciCutoffBound n
  let D := doublingConstant n (4 * m)
  let A := 2 * (m + K) * D
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : 0 < K := local_ricci_cutoff_bound_pos (by omega)
  have hD : 0 < D := doublingConstant_pos n (4 * m) hn2 (by positivity)
  have hA : 0 < A := by dsimp only [A]; positivity
  let η := ε / (A + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hηε : η ≤ ε := div_le_self hε.le (by linarith)
  have hAη : A * η ≤ ε := by
    have hid : (A + 1) * η = ε := by dsimp only [η]; field_simp
    nlinarith [hη.le]
  obtain ⟨τ₀, hτ₀, L₀, hL₀, happ⟩ :=
    exists_harmonic_distance_approximation_constants.{uE, uH, uM} n hn2 hη
  let τ := min τ₀ (1 / 16)
  let L := max L₀ 15
  have hτ : 0 < τ := lt_min hτ₀ (by norm_num)
  have hL : 0 < L := lt_of_lt_of_le hL₀ (le_max_left _ _)
  have hτ₀' : τ ≤ τ₀ := min_le_left _ _
  have hτsmall : τ ≤ 1 / 16 := min_le_right _ _
  have hL₀' : L₀ ≤ L := le_max_left _ _
  have hL15 : 15 ≤ L := le_max_right _ _
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ R hR f e hRic hfar₁ hfar₂ hbase
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o R
  let V := riemannianBallOf g o (2 * R)
  have hU : IsOpen U :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hUV : U ⊆ V := riemannianBallOf_mono g o (by linarith)
  have hRic₀ : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L₀ * R))
      (m * (-τ₀) / R ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-τ) / R ^ 2)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      exact mul_le_mul_of_nonneg_left (neg_le_neg hτ₀') hm
    · apply ricciBoundedBelowOn_mono _ hRic
      apply riemannianBallOf_mono
      nlinarith
  have hfar₁₀ : L₀ * R ≤ (riemannianEDistOf g o p₁).toReal :=
    (mul_le_mul_of_nonneg_right hL₀' hR.le).trans hfar₁
  have hfar₂₀ : L₀ * R ≤ (riemannianEDistOf g o p₂).toReal :=
    (mul_le_mul_of_nonneg_right hL₀' hR.le).trans hfar₂
  have hbase₀ : e o ≤ τ₀ * R := hbase.trans (mul_le_mul_of_nonneg_right hτ₀' hR.le)
  obtain ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ, herr⟩ :=
    happ E hn H I M g hg o p₁ p₂ R hR hRic₀ hfar₁₀ hfar₂₀ hbase₀
  have hrepV : ∀ᵐ x ∂μ, x ∈ V → tensorH1ScalarLpNoncompact g u₀ x = f x := by
    filter_upwards [hrep₀] with x hx hxV
    rw [hx]
    have hxc : x ∈ riemannianClosedBallOf g o (2 * R) := by
      change riemannianEDistOf g o x ≤ ENNReal.ofReal (2 * R)
      exact le_of_lt hxV
    exact (hFeq.filter_mono (nhds_le_nhdsSet hxc)).eq_of_nhds
  have hrepU : ∀ᵐ x ∂μ, x ∈ U → tensorH1ScalarLpNoncompact g u x = b x :=
    hbrep.mono fun _ hx _ => hx.symm
  have hn' : 2 ≤ Module.finrank ℝ E := by omega
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2) := by
    simpa only [hn] using hRic
  have he := harmonic_distance_energy_le_double_ball_volume g hg hn' o p₁ hR hL15 hτ.le
    hτsmall (show 0 ≤ η * R by positivity) hfar₁ hRic' u₀ u b htrace hrepV hrepU hb hbΔ herr
  rw [hn] at he
  change ‖tensorCovGradL2Compl g 0 0 (u - u₀)‖ ^ 2 ≤
    (2 * (η * R) / R) * (m + K) * μ.real V at he
  have hRic2 : ricciBoundedBelowOn g V (-m / R ^ 2) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-τ) / R ^ 2)
    · apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      nlinarith [mul_nonneg hm (show 0 ≤ 1 - τ by linarith)]
    · apply ricciBoundedBelowOn_mono _ hRic
      apply riemannianBallOf_mono
      nlinarith
  have hRic2' : ricciBoundedBelowOn g V (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R ^ 2) := by
    simpa only [hn] using hRic2
  obtain ⟨_, hμU, _, hvol⟩ := harmonic_error_double_ball_volume g hg hn' o hR hRic2'
  rw [hn] at hvol
  have hfactor : 0 ≤ (2 * (η * R) / R) * (m + K) := by positivity
  have hcoef : (2 * (η * R) / R) * (m + K) * D = A * η := by
    dsimp only [A]
    field_simp
  have heps : ‖tensorCovGradL2Compl g 0 0 (u - u₀)‖ ^ 2 / μ.real U ≤ ε := by
    apply (div_le_iff₀ hμU).mpr
    calc
      ‖tensorCovGradL2Compl g 0 0 (u - u₀)‖ ^ 2 ≤
          (2 * (η * R) / R) * (m + K) * μ.real V := he
      _ ≤ (2 * (η * R) / R) * (m + K) * (D * μ.real U) :=
        mul_le_mul_of_nonneg_left hvol hfactor
      _ = A * η * μ.real U := by rw [← mul_assoc, hcoef]
      _ ≤ ε * μ.real U := mul_le_mul_of_nonneg_right hAη measureReal_nonneg
  obtain ⟨G, hG, hGmem, _, hGE⟩ :=
    scalarH10_exists_weak_gradient_zero_off g hU.measurableSet (u - u₀) htrace
  have hFf : ∀ x ∈ U, F =ᶠ[𝓝 x] f := by
    intro x hx
    apply hFeq.filter_mono
    apply nhds_le_nhdsSet
    change riemannianEDistOf g o x ≤ ENNReal.ofReal (2 * R)
    exact le_of_lt (hUV hx)
  have hactual := tensorH1_weak_error_gradient_eq_actual_difference g hU hF hFc hFf
    (hb.of_le (by simp)) u₀ u hrep₀ hbrep.symm hG hGmem
  have hGint : Integrable (fun x => g.inner x (G x) (G x)) μ := by
    have hi := (memLp_two_iff_integrable_sq hGmem.aestronglyMeasurable).mp hGmem
    simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hi
  have hactualInt : IntegrableOn (fun x =>
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x)) U μ := by
    apply hGint.integrableOn.congr
    filter_upwards [hactual] with x hx
    rw [hx]
  have hactualE : (∫ x in U,
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x) ∂μ) =
      ∫ x in U, g.inner x (G x) (G x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hactual] with x hx
    rw [hx]
  refine ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ,
    ?_, heps, G, hG, hGmem, ?_, ?_, hactual, hactualInt, ?_⟩
  · intro x hx
    exact (herr x hx).trans (mul_le_mul_of_nonneg_right hηε hR.le)
  · have hsub : (tensorH1ScalarLpNoncompact g (u - u₀) : M → ℝ) =ᵐ[μ]
        fun x => tensorH1ScalarLpNoncompact g u x - tensorH1ScalarLpNoncompact g u₀ x := by
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub, hrepV, hrepU] with x hx hx₀ hxb hxU
    rw [hx, hxb hxU, hx₀ (hUV hxU)]
  · rwa [← hGE]
  · rwa [hactualE, ← hGE]
end DifferentialGeometry
