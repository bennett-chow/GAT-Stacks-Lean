/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScalarH10HarmonicOrder
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.CompactLipschitzProduct
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Elliptic.BoundedBallPoisson
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.SmoothDistanceLaplacian
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactScalarH1Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Sobolev.DistributionH1Energy
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactLipschitzH1
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RemoteDistanceDistribution
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicH10Orthogonality
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.SmallTriangleExcess
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Elliptic.LipschitzBallReplacement
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BallH10Coercivity

/-! Uniform harmonic distance approximation with actual Sobolev boundary data. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

end DifferentialGeometry

/-! Compact nonnegative supersolution barriers for the internal harmonic comparison. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Integral.L2 Integral.Measure Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem exists_compact_nonnegative_poisson_barrier
    (g : SmoothRiemannianMetric I M) {U V K : Set M}
    (hV : IsOpen V) (hK : IsCompact K) (hUK : U ⊆ K) (hKV : K ⊆ V)
    {G : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G V)
    (hGb : ∀ x ∈ V, 0 ≤ G x ∧ G x ≤ C)
    (hGΔ : ∀ x ∈ U, laplacian (LeviCivita g) g G x = 1) :
    ∃ h : compactlySupportedSmoothFunctions I M,
      (∀ x, 0 ≤ h.val x ∧ h.val x ≤ C) ∧
      ∀ x ∈ U, laplacian (LeviCivita g) g h.val x = -1 := by
  obtain ⟨χ, hχ, hχc, hχone, hχs, hχb⟩ := Analysis.exists_mfd_bump (I := I) hK hV hKV
  let η := fun x => χ x * (C - G x)
  have hηs : ContMDiff I 𝓘(ℝ, ℝ) ∞ η := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxV : x ∈ V := hχs (tsupport_mul_subset_left hx)
    exact hχ.contMDiffAt.mul (contMDiffAt_const.sub (hG.contMDiffAt (hV.mem_nhds hxV)))
  have hηc : HasCompactSupport η := hχc.mul_right
  refine ⟨⟨⟨η, hηs⟩, hηc⟩, ?_, ?_⟩
  · intro x
    change 0 ≤ η x ∧ η x ≤ C
    by_cases hx : x ∈ tsupport χ
    · have hχx := hχb (mem_range_self x)
      have hGx := hGb x (hχs hx)
      dsimp only [η]
      constructor
      · exact mul_nonneg hχx.1 (sub_nonneg.mpr hGx.2)
      · have hh := mul_le_mul_of_nonneg_right hχx.2 hC
        nlinarith [mul_nonneg hχx.1 hGx.1]
    · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simpa only [η, hz, zero_mul] using And.intro (le_refl 0) hC
  · intro x hx
    change laplacian (LeviCivita g) g η x = -1
    have hGx := hG.contMDiffAt (hV.mem_nhds (hKV (hUK hx)))
    have he : η =ᶠ[𝓝 x] (fun y => C - G y) := by
      filter_upwards [hχone.filter_mono (nhds_le_nhdsSet (hUK hx))] with y hy
      change χ y = 1 at hy
      simp only [η, hy, one_mul]
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hηs.contMDiffAt
      (contMDiffAt_const.sub hGx) he,
      Geometry.Topology.laplacian_sub_of_contMDiffAt (LeviCivita g) g contMDiffAt_const hGx,
      laplacian_const, hGΔ x hx]
    norm_num
end DifferentialGeometry

/-! Internal energy and representative comparisons for a compact Poisson barrier. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem compact_poisson_test_energy
    (g : SmoothRiemannianMetric I M) (h : compactlySupportedSmoothFunctions I M)
    {U : Set M} (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g h.val x = -1)
    (T : SmoothCcTensorH1 g 0 0)
    (hTs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U) :
    ⟪tensorCovGradL2Compl g 0 0
      (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g h⟩),
      tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ =
      ∫ x, TensorRSField.scalar0 T.toCcTensor.toSection x
        ∂riemannianVolumeMeasure I M g := by
  rw [tensorH1_compact_scalar_energy, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  have hrep : (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 T) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] TensorRSField.scalar0 T.toCcTensor.toSection := by
    rw [tensorH1ScalarLpNoncompact_smooth]
    exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2)
  filter_upwards [MemLp.coeFn_toLp (memLp_laplacian_compact_smooth g h), hrep]
    with x hx hxT
  change -(tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 T) x *
    (memLp_laplacian_compact_smooth g h).toLp
      (laplacian (LeviCivita g) g h.val) x) = _
  rw [hx, hxT]
  by_cases hxs : x ∈ tsupport (TensorRSField.scalar0 T.toCcTensor.toSection)
  · rw [hΔ x (hTs hxs)]
    ring
  · rw [image_eq_zero_of_notMem_tsupport hxs]
    simp

omit [I.Boundaryless] in
private theorem pointwise_le_on_open_of_ae
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {f k : M → ℝ} (hf : ContinuousOn f U) (hk : ContinuousOn k U)
    (hae : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict U, f x ≤ k x) :
    ∀ x ∈ U, f x ≤ k x := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hmin : (fun x => min (f x) (k x)) =ᵐ[μ.restrict U] f :=
    hae.mono fun x hx => min_eq_left hx
  have heq := μ.eqOn_open_of_ae_eq hmin hU (hf.inf hk) hf
  intro x hx
  exact min_eq_left_iff.mp (heq hx)
end DifferentialGeometry

/-! Uniform numerical choices for the harmonic-distance comparison. -/
noncomputable section
namespace DifferentialGeometry

private theorem harmonic_comparison_parameters
    {m C ε τ₀ L₀ : ℝ} (hm : 0 ≤ m) (hC : 0 < C) (hε : 0 < ε)
    (hτ₀ : 0 < τ₀) (hL₀ : 0 < L₀) :
    ∃ τ L : ℝ, 0 < τ ∧ 0 < L ∧ τ ≤ τ₀ ∧ L₀ ≤ L ∧
      τ ≤ 1 / 16 ∧ 15 ≤ L ∧
      C * (4 * m / (L - 1) + m * Real.sqrt τ) ≤ ε / 2 := by
  let A := ε / (4 * C * (m + 1))
  have hA : 0 < A := div_pos hε (by positivity)
  let τ := min τ₀ (min (1 / 16) (A ^ 2))
  let L := 20 + L₀ + 16 * C * (m + 1) / ε
  have hτ : 0 < τ := lt_min hτ₀ (lt_min (by norm_num) (sq_pos_of_pos hA))
  have hτa : τ ≤ A ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hτ₀' : τ ≤ τ₀ := min_le_left _ _
  have hτsmall : τ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hterm : 0 < 16 * C * (m + 1) / ε := by positivity
  have hL15 : 15 ≤ L := by dsimp only [L]; linarith
  have hL₀' : L₀ ≤ L := by dsimp only [L]; linarith
  have hden : 0 < L - 1 := by linarith
  have hidentity : ε * (L - 1) = ε * (19 + L₀) + 16 * C * (m + 1) := by
    dsimp only [L]
    field_simp
    ring
  have hdenbound : 16 * C * (m + 1) ≤ ε * (L - 1) := by
    rw [hidentity]
    have hh : 0 ≤ ε * (19 + L₀) := by positivity
    linarith
  have hfirst : C * (4 * m / (L - 1)) ≤ ε / 4 := by
    rw [show C * (4 * m / (L - 1)) = (4 * C * m) / (L - 1) by ring]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hsqrt : Real.sqrt τ ≤ A := by
    have hh := Real.sqrt_le_sqrt hτa
    rwa [Real.sqrt_sq hA.le] at hh
  have hroot : Real.sqrt τ * (4 * C * (m + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp hsqrt
  have hsecond : C * m * Real.sqrt τ ≤ ε / 4 := by
    nlinarith [mul_nonneg hC.le (Real.sqrt_nonneg τ)]
  refine ⟨τ, L, hτ, by linarith, hτ₀', hL₀', hτsmall, hL15, ?_⟩
  nlinarith
end DifferentialGeometry

/-! Internal two-sided weak comparison before the quantitative distance application. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem ae_two_sided_harmonic_comparison
    (g : SmoothRiemannianMetric I M) {U K : Set M} (hK : IsCompact K) (hUK : U ⊆ K)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hcoercive : ∀ w ∈ scalarH10 g U,
      ‖w‖ ^ 2 ≤ C₀ * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2)
    {fPlus fMinus F : M → ℝ} {LPlus LMinus L : ℝ≥0}
    (hfPlus : ∀ x y, edist (fPlus x) (fPlus y) ≤ (LPlus : ℝ≥0∞) * riemannianEDistOf g x y)
    (hfMinus : ∀ x y, edist (fMinus x) (fMinus y) ≤ (LMinus : ℝ≥0∞) * riemannianEDistOf g x y)
    (hE : ∀ x, 0 ≤ fPlus x + fMinus x)
    (hF : ∀ x y, edist (F x) (F y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hFc : HasCompactSupport F) (hFU : EqOn F fPlus U)
    {Q C : ℝ} (hQ : 0 ≤ Q)
    (hΔPlus : IsLaplacianLEDistributionalOn g fPlus (fun _ => Q) U)
    (hΔMinus : IsLaplacianLEDistributionalOn g fMinus (fun _ => Q) U)
    (h : compactlySupportedSmoothFunctions I M)
    (hhb : ∀ x, 0 ≤ h.val x ∧ h.val x ≤ C)
    (hhΔ : ∀ x ∈ U, laplacian (LeviCivita g) g h.val x = -1)
    (u₀ u : TensorH1Compl g 0 0)
    (hrep₀ : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F)
    (htrace : u - u₀ ∈ scalarH10 g U)
    (hhar : ∀ T : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U →
      ⟪tensorCovGradL2Compl g 0 0 u,
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ = 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ U →
      -fMinus x - Q * C ≤ tensorH1ScalarLpNoncompact g u x ∧
        tensorH1ScalarLpNoncompact g u x ≤ fPlus x + Q * C := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let J := tensorH1ScalarLpNoncompact g
  let D := tensorCovGradL2Compl g 0 0
  let ι := smoothToTensorH1Compl g 0 0
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨χ, hχ, hχc, hχone, _, hχb⟩ :=
    Analysis.exists_mfd_bump (I := I) hK isOpen_univ (subset_univ K)
  have hχU (x : M) (hx : x ∈ U) : χ x = 1 :=
    (hχone.filter_mono (nhds_le_nhdsSet (hUK hx))).eq_of_nhds
  have hsum : LipschitzWith (LPlus + LMinus) (fun x => fPlus x + fMinus x) :=
    (show LipschitzWith LPlus fPlus from hfPlus).add (show LipschitzWith LMinus fMinus from hfMinus)
  obtain ⟨Le, hLe, hEc⟩ := exists_intrinsic_lipschitz_compact_mul g hχ hχc hsum
  let Fe := fun x => χ x * (fPlus x + fMinus x)
  have hFe0 (x : M) : 0 ≤ Fe x := mul_nonneg (hχb (mem_range_self x)).1 (hE x)
  have hFeU (x : M) (hx : x ∈ U) : Fe x = fPlus x + fMinus x := by
    dsimp only [Fe]
    rw [hχU x hx, one_mul]
  obtain ⟨e, herep⟩ := exists_tensorH1_of_compact_lipschitz g hLe hEc
  let H₁ : TensorH1Compl g 0 0 := ι ⟨SmoothCcTensor.ofScalar g h⟩
  have hHrep : (J H₁ : M → ℝ) =ᵐ[μ] (h.val : M → ℝ) := by
    dsimp only [J, H₁, ι]
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g h) 2)
  have hQs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Q * h.val x) :=
    contMDiff_const.mul h.val.contMDiff
  have hQc : HasCompactSupport (fun x => Q * h.val x) := h.property.mul_left
  obtain ⟨Lq, _, hLq⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (hQs.of_le (by simp)) hQc
  have hQrep : (J (Q • H₁) : M → ℝ) =ᵐ[μ] (fun x => Q * h.val x) := by
    dsimp only [J]
    rw [map_smul]
    filter_upwards [hHrep, Lp.coeFn_smul Q (J H₁)] with x hx hxs
    rw [hxs]
    change Q * J H₁ x = Q * h.val x
    rw [hx]
  have haddrep (a b : TensorH1Compl g 0 0) {fa fb : M → ℝ}
      (ha : (J a : M → ℝ) =ᵐ[μ] fa) (hb : (J b : M → ℝ) =ᵐ[μ] fb) :
      (J (a + b) : M → ℝ) =ᵐ[μ] (fun x => fa x + fb x) := by
    dsimp only [J]
    rw [map_add]
    filter_upwards [ha, hb, Lp.coeFn_add (J a) (J b)] with x hxa hxb hxsum
    rw [hxsum]
    change J a x + J b x = fa x + fb x
    rw [hxa, hxb]
  have hneg : (J (-u₀) : M → ℝ) =ᵐ[μ] (fun x => -F x) := by
    dsimp only [J]
    rw [map_neg]
    filter_upwards [hrep₀, Lp.coeFn_neg (J u₀)] with x hx hxn
    rw [hxn]
    change -J u₀ x = -F x
    rw [hx]
  let vPlus := u₀ + Q • H₁
  let v₀ := -u₀ + e
  let vMinus := v₀ + Q • H₁
  have hrepPlus := haddrep u₀ (Q • H₁) hrep₀ hQrep
  have hrepbase := haddrep (-u₀) e hneg herep
  have hrepMinus := haddrep v₀ (Q • H₁) hrepbase hQrep
  have hlocalPlus : ∀ᵐ x ∂μ, x ∈ U → J u₀ x = fPlus x :=
    hrep₀.mono fun x hx hxU => hx.trans (hFU hxU)
  have hlocalMinus : ∀ᵐ x ∂μ, x ∈ U → J v₀ x = fMinus x := by
    filter_upwards [hrepbase] with x hx hxU
    rw [hx]
    change -F x + Fe x = fMinus x
    rw [hFU hxU, hFeU x hxU]
    ring
  have hpair (T : SmoothCcTensorH1 g 0 0)
      (hTs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U) :
      ⟪D H₁, D (ι T)⟫_ℝ = ∫ x, TensorRSField.scalar0 T.toCcTensor.toSection x ∂μ :=
    compact_poisson_test_energy g h hhΔ T hTs
  have hsup (a : TensorH1Compl g 0 0) {f : M → ℝ}
      (hf : IsLaplacianLEDistributionalOn g f (fun _ => Q) U)
      (ha : ∀ᵐ x ∂μ, x ∈ U → J a x = f x)
      (T : SmoothCcTensorH1 g 0 0)
      (hTs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U)
      (hT0 : ∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) :
      0 ≤ ⟪D (a + Q • H₁), D (ι T)⟫_ℝ := by
    have hh := tensorH1_energy_ge_of_local_distributional_laplacian g hf a ha T hTs hT0
    rw [integral_const_mul] at hh
    change 0 ≤ ⟪D (a + Q • H₁), D (ι T)⟫_ℝ
    rw [map_add, map_smul, inner_add_left, real_inner_smul_left, hpair T hTs]
    linarith
  have hup := scalarH10_ae_le_of_ordered_harmonic_boundary_data g U hC₀ hcoercive hF
    ((show LipschitzWith L F from hF).add (show LipschitzWith Lq _ from hLq))
    hFc (hFc.add hQc)
    (fun x _ => le_add_of_nonneg_right (mul_nonneg hQ (hhb x).1))
    u₀ u vPlus hrep₀ hrepPlus htrace hhar (hsup u₀ hΔPlus hlocalPlus)
  have htraceneg : -u - -u₀ ∈ scalarH10 g U := by
    rw [show -u - -u₀ = -(u - u₀) by abel]
    exact (scalarH10 g U).neg_mem htrace
  have hharneg (T : SmoothCcTensorH1 g 0 0)
      (hTs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U) :
      ⟪D (-u), D (ι T)⟫_ℝ = 0 := by
    rw [map_neg, inner_neg_left, hhar T hTs, neg_zero]
  have hdown := scalarH10_ae_le_of_ordered_harmonic_boundary_data g U hC₀ hcoercive
    (show LipschitzWith L (fun x => -F x) from (show LipschitzWith L F from hF).neg)
    (((show LipschitzWith L F from hF).neg.add
      (show LipschitzWith Le Fe from hLe)).add (show LipschitzWith Lq _ from hLq))
    hFc.neg ((hFc.neg.add hEc).add hQc)
    (fun x _ => by
      change -F x ≤ -F x + Fe x + Q * h.val x
      linarith [hFe0 x, mul_nonneg hQ (hhb x).1])
    (-u₀) (-u) vMinus hneg hrepMinus htraceneg hharneg (hsup v₀ hΔMinus hlocalMinus)
  have hJu : (J (-u) : M → ℝ) =ᵐ[μ] fun x => -J u x := by
    dsimp only [J]
    rw [map_neg]
    exact Lp.coeFn_neg _
  filter_upwards [hup, hdown, hrepPlus, hrepMinus, hJu] with x hxup hxdown hxPlus hxMinus hxu hxU
  rw [hxPlus] at hxup
  rw [hxMinus, hxu] at hxdown
  change -J u x ≤ -F x + Fe x + Q * h.val x at hxdown
  rw [hFU hxU, hFeU x hxU] at hxdown
  rw [hFU hxU] at hxup
  have hheight := mul_le_mul_of_nonneg_left (hhb x).2 hQ
  constructor <;> linarith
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

private theorem normalized_distance_distribution_of_long_pole
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o p : M)
    (c : ℝ) {R L τ : ℝ} (hR : 0 < R) (hL : 1 < L) (hτ : 0 ≤ τ)
    (hfar : L * R ≤ (riemannianEDistOf g o p).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2)) :
    IsLaplacianLEDistributionalOn g (fun x => (riemannianEDistOf g p x).toReal - c)
      (fun _ => (4 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (L - 1) +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt τ) / R)
      (riemannianBallOf g o R) := by
  let s := (L - 1) * R / 2
  let q := Real.sqrt τ / R
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hs : 0 < s := div_pos (mul_pos (sub_pos.mpr hL) hR) (by norm_num)
  have hq : 0 ≤ q := div_nonneg (Real.sqrt_nonneg τ) hR.le
  have hp : R + s ≤ (riemannianEDistOf g o p).toReal := by
    apply le_trans _ hfar
    dsimp only [s]
    nlinarith
  have hcoef : m * (-(q ^ 2)) = m * (-τ) / R ^ 2 := by
    dsimp only [q]
    rw [div_pow, Real.sq_sqrt hτ]
    ring
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (R + 3 * s))
      (m * (-(q ^ 2))) := by
    rw [hcoef]
    apply ricciBoundedBelowOn_mono _ hRic
    apply riemannianBallOf_mono
    dsimp only [s]
    nlinarith
  have hh := riemannian_normalized_distance_isLaplacianLEDistributionalOn_ball
    g hg o p c hs hq hp hRic'
  have hbound : 2 * m / s + m * q = (4 * m / (L - 1) + m * Real.sqrt τ) / R := by
    dsimp only [s, q]
    field_simp
    ring
  change IsLaplacianLEDistributionalOn g _ (fun _ => 2 * m / s + m * q) _ at hh
  simpa only [hbound, m] using hh
end DifferentialGeometry

/-! Pointwise error from actual weak two-sided comparison. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem pointwise_harmonic_error_of_excess
    (g : SmoothRiemannianMetric I M) {U K : Set M} (hU : IsOpen U)
    (hK : IsCompact K) (hUK : U ⊆ K)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hcoercive : ∀ w ∈ scalarH10 g U,
      ‖w‖ ^ 2 ≤ C₀ * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2)
    {fPlus fMinus F b : M → ℝ} {LPlus LMinus L : ℝ≥0}
    (hfPlus : ∀ x y, edist (fPlus x) (fPlus y) ≤ (LPlus : ℝ≥0∞) * riemannianEDistOf g x y)
    (hfMinus : ∀ x y, edist (fMinus x) (fMinus y) ≤ (LMinus : ℝ≥0∞) * riemannianEDistOf g x y)
    (hE : ∀ x, 0 ≤ fPlus x + fMinus x)
    (hF : ∀ x y, edist (F x) (F y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hFc : HasCompactSupport F) (hFU : EqOn F fPlus U)
    {Q C : ℝ} (hQ : 0 ≤ Q)
    (hΔPlus : IsLaplacianLEDistributionalOn g fPlus (fun _ => Q) U)
    (hΔMinus : IsLaplacianLEDistributionalOn g fMinus (fun _ => Q) U)
    (h : compactlySupportedSmoothFunctions I M)
    (hhb : ∀ x, 0 ≤ h.val x ∧ h.val x ≤ C)
    (hhΔ : ∀ x ∈ U, laplacian (LeviCivita g) g h.val x = -1)
    (u₀ u : TensorH1Compl g 0 0)
    (hrep₀ : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F)
    (htrace : u - u₀ ∈ scalarH10 g U)
    (hb : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U)
    (hbrep : b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u)
    (hbΔ : ∀ x ∈ U, laplacian (LeviCivita g) g b x = 0) :
    ∀ x ∈ U, |b x - fPlus x| ≤ fPlus x + fMinus x + Q * C := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  have hrep : (tensorH1ScalarLpNoncompact g u : M → ℝ) =ᵐ[μ.restrict U] b :=
    hbrep.symm.filter_mono (ae_mono Measure.restrict_le_self)
  have horth := tensorH1_energy_orthogonal_scalarH10_of_harmonic g u hU hb hbΔ hrep
  have hhar (T : SmoothCcTensorH1 g 0 0)
      (hTs : tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U) :
      ⟪tensorCovGradL2Compl g 0 0 u,
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ = 0 :=
    horth _ (smooth_mem_scalarH10 g hTs)
  have htwo := ae_two_sided_harmonic_comparison g hK hUK hC₀ hcoercive
    hfPlus hfMinus hE hF hFc hFU hQ hΔPlus hΔMinus h hhb hhΔ u₀ u hrep₀ htrace hhar
  have ha : ∀ᵐ x ∂μ.restrict U,
      -fMinus x - Q * C ≤ b x ∧ b x ≤ fPlus x + Q * C := by
    apply (ae_restrict_iff' hU.measurableSet).mpr
    filter_upwards [htwo, hbrep] with x hx hxb hxU
    rw [hxb]
    exact hx hxU
  have hcPlus : Continuous fPlus := (show LipschitzWith LPlus fPlus from hfPlus).continuous
  have hcMinus : Continuous fMinus := (show LipschitzWith LMinus fMinus from hfMinus).continuous
  have hup := pointwise_le_on_open_of_ae g hU hb.continuousOn
    (hcPlus.continuousOn.add continuousOn_const) (ha.mono fun _ hx => hx.2)
  have hdown := pointwise_le_on_open_of_ae g hU
    (hcMinus.continuousOn.neg.sub continuousOn_const) hb.continuousOn
    (ha.mono fun _ hx => hx.1)
  intro x hx
  have hl : -fMinus x - Q * C ≤ b x := hdown x hx
  have hu : b x ≤ fPlus x + Q * C := hup x hx
  apply abs_le.mpr
  constructor
  · linarith
  · linarith [hE x]
end DifferentialGeometry

/-! Exact local curvature budgets for harmonic replacement and the Poisson barrier. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem harmonic_comparison_ricci_budgets
    (g : SmoothRiemannianMetric I M) (o : M)
    {R L τ : ℝ} (hR : 0 < R) (hL : 15 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ 1 / 16)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2)) :
    ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((Real.sqrt τ / R) ^ 2))) ∧
    ricciBoundedBelowOn g (riemannianBallOf g o (30 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (16 * R ^ 2)) := by
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hcoef : m * (-((Real.sqrt τ / R) ^ 2)) = m * (-τ) / R ^ 2 := by
    rw [div_pow, Real.sq_sqrt hτ]
    ring
  constructor
  · change ricciBoundedBelowOn g _ (m * (-((Real.sqrt τ / R) ^ 2)))
    rw [hcoef]
    apply ricciBoundedBelowOn_mono _ hRic
    apply riemannianBallOf_mono
    nlinarith
  · apply ricciBoundedBelowOn_mono_bound (b := m * (-τ) / R ^ 2)
    · change -m / (16 * R ^ 2) ≤ m * (-τ) / R ^ 2
      rw [show -m / (16 * R ^ 2) = (-m / 16) / R ^ 2 by ring]
      apply div_le_div_of_nonneg_right _ (sq_nonneg R)
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hτsmall)]
    · apply ricciBoundedBelowOn_mono _ hRic
      apply riemannianBallOf_mono
      nlinarith
end DifferentialGeometry

/-! An actual harmonic distance replacement with explicit excess and curvature error. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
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

private theorem exists_harmonic_distance_with_explicit_error
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o p₁ p₂ : M)
    {R L τ : ℝ} (hR : 0 < R) (hL : 15 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ 1 / 16)
    (hfar₁ : L * R ≤ (riemannianEDistOf g o p₁).toReal)
    (hfar₂ : L * R ≤ (riemannianEDistOf g o p₂).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2)) :
    let f := fun x => (riemannianEDistOf g p₁ x).toReal - (riemannianEDistOf g p₁ o).toReal
    let e := fun x => (riemannianEDistOf g p₁ x).toReal +
      (riemannianEDistOf g p₂ x).toReal - (riemannianEDistOf g p₁ p₂).toReal
    let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
    let C := 1 + 16 / annularCutoffForcing (Module.finrank ℝ E)
    ∃ (F : M → ℝ) (Lf : ℝ≥0) (u₀ u : TensorH1Compl g 0 0) (b : M → ℝ),
      HasCompactSupport F ∧
      (∀ x z, edist (F x) (F z) ≤ (Lf : ℝ≥0∞) * riemannianEDistOf g x z) ∧
      F =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (2 * R))] f ∧
      (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F ∧
      u - u₀ ∈ scalarH10 g (riemannianBallOf g o R) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R) ∧
      b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0) ∧
      ∀ x ∈ riemannianBallOf g o R,
        |b x - f x| ≤ e x + C * (4 * m / (L - 1) + m * Real.sqrt τ) * R := by
  intro f e m C
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hd (x y : M) : (riemannianEDistOf g x y).toReal = dist x y := rfl
  let U := riemannianBallOf g o R
  let K := riemannianClosedBallOf g o R
  let V := riemannianBallOf g o (2 * R)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hV : IsOpen V := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact _ _
  have hUK : U ⊆ K := by
    intro x hx
    change riemannianEDistOf g o x ≤ ENNReal.ofReal R
    exact le_of_lt hx
  have hKV : K ⊆ V := by
    intro x hx
    have hx' : dist o x ≤ R := ENNReal.toReal_le_of_le_ofReal hR.le hx
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)).mpr
    rw [hd]
    linarith
  have hKdouble : U ⊆ riemannianClosedBallOf g o (2 * R) := by
    intro x hx
    change riemannianEDistOf g o x ≤ ENNReal.ofReal (2 * R)
    exact le_of_lt (show riemannianEDistOf g o x < ENNReal.ofReal (2 * R) from hKV (hUK hx))
  have hL1 : 1 < L := by linarith
  have hfar6 : 6 * R ≤ (riemannianEDistOf g o p₁).toReal := by
    apply le_trans _ hfar₁
    nlinarith
  have hfar2 : 2 * R ≤ (riemannianEDistOf g o p₁).toReal := by linarith
  obtain ⟨hRic9, hRic30⟩ := harmonic_comparison_ricci_budgets g o hR hL hτ hτsmall hRic
  have hq : 0 ≤ Real.sqrt τ / R := div_nonneg (Real.sqrt_nonneg _) hR.le
  have hlip (p : M) (c : ℝ) : LipschitzWith 1 (fun x : M => dist p x - c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right] using (LipschitzWith.dist_right p).dist_le_mul x y
  have hf : ∀ x z, edist (f x) (f z) ≤ (1 : ℝ≥0∞) * riemannianEDistOf g x z :=
    hlip p₁ (dist p₁ o)
  obtain ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ, _, _⟩ :=
    exists_smooth_ball_harmonic_replacement_of_lipschitz g hg hn o p₁ hR hq hfar2 hRic9 hf
  refine ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ, ?_⟩
  have hFU : EqOn F f U := fun x hx =>
    (hFeq.filter_mono (nhds_le_nhdsSet (hKdouble hx))).eq_of_nhds
  obtain ⟨C₀, hC₀, hcoercive⟩ := exists_ball_scalarH10_coercivity
    g hg hn o p₁ hR hq hfar2 hRic9
  obtain ⟨G, hGs, hGb⟩ := exists_bounded_smooth_poisson_on_ricci_ball
    g hg hn o p₁ hR hfar6 hRic30
  have hC : 0 ≤ C * R ^ 2 := by
    have hδ := (annular_cutoff_forcing_gap_properties (Module.finrank ℝ E)).1
    dsimp only [C]
    positivity
  obtain ⟨h, hhb, hhΔ⟩ := exists_compact_nonnegative_poisson_barrier g hV hK hUK hKV
    hC hGs (fun x hx => ⟨(sq_nonneg R).trans (hGb x hx).1, (hGb x hx).2.1⟩)
    (fun x hx => (hGb x (hKV (hUK hx))).2.2)
  let fMinus := fun x => (riemannianEDistOf g p₂ x).toReal -
    ((riemannianEDistOf g p₁ p₂).toReal - (riemannianEDistOf g p₁ o).toReal)
  have hfMinus : ∀ x z, edist (fMinus x) (fMinus z) ≤ (1 : ℝ≥0∞) * riemannianEDistOf g x z :=
    hlip p₂ (dist p₁ p₂ - dist p₁ o)
  have hEeq (x : M) : f x + fMinus x = e x := by dsimp only [f, fMinus, e]; ring
  have hE (x : M) : 0 ≤ f x + fMinus x := by
    rw [hEeq]
    change 0 ≤ dist p₁ x + dist p₂ x - dist p₁ p₂
    linarith [dist_triangle_right p₁ p₂ x]
  let Q := (4 * m / (L - 1) + m * Real.sqrt τ) / R
  have hQ : 0 ≤ Q := by
    have hm : 0 ≤ m := Nat.cast_nonneg _
    dsimp only [Q]
    exact div_nonneg (add_nonneg (div_nonneg (by positivity) (by linarith))
      (mul_nonneg hm (Real.sqrt_nonneg _))) hR.le
  have hΔPlus := normalized_distance_distribution_of_long_pole
    g hg o p₁ ((riemannianEDistOf g p₁ o).toReal) hR hL1 hτ hfar₁ hRic
  have hΔMinus := normalized_distance_distribution_of_long_pole
    g hg o p₂ ((riemannianEDistOf g p₁ p₂).toReal - (riemannianEDistOf g p₁ o).toReal)
    hR hL1 hτ hfar₂ hRic
  have herr := pointwise_harmonic_error_of_excess g hU hK hUK hC₀.le hcoercive
    hf hfMinus hE hF hFc hFU hQ hΔPlus hΔMinus h hhb hhΔ u₀ u hrep₀ htrace hb hbrep hbΔ
  have hbound : Q * (C * R ^ 2) = C * (4 * m / (L - 1) + m * Real.sqrt τ) * R := by
    dsimp only [Q]
    field_simp
  intro x hx
  simpa only [hEeq, hbound] using herr x hx
end DifferentialGeometry

/-! Uniform harmonic distance approximation from local Ricci control and small excess. -/
noncomputable section
universe uE uH uM
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis Analysis.Parabolic.TensorSpectral Integral.Measure
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

/-- Uniform harmonic approximation of normalized remote distance, with actual
Sobolev boundary data. The constants precede the manifold, metric and radius;
curvature is controlled only on the original large ball. -/
theorem exists_harmonic_distance_approximation_constants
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
          ∀ x ∈ riemannianBallOf g o R, |b x - f x| ≤ ε * R := by
  obtain ⟨τ₀, hτ₀, L₀, hL₀, hexcess⟩ :=
    exists_triangle_excess_constants_of_local_ricci.{uE, uH, uM} n
      (show 0 < ε / 2 by positivity)
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let C := 1 + 16 / annularCutoffForcing n
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hC : 0 < C := by
    have hδ := (annular_cutoff_forcing_gap_properties n).1
    dsimp only [C]
    positivity
  obtain ⟨τ, L, hτ, hL, hτ₀', hL₀', hτsmall, hL15, herror⟩ :=
    harmonic_comparison_parameters hm hC hε hτ₀ hL₀
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ R hR f e hRic hfar₁ hfar₂ hbase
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
  have he := hexcess E hn H I M g hg o p₁ p₂ R hR hRic₀ hfar₁₀ hfar₂₀ hbase₀
  have hn' : 2 ≤ Module.finrank ℝ E := by omega
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
      ((((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2) := by simpa only [hn] using hRic
  obtain ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ, herr⟩ :=
    exists_harmonic_distance_with_explicit_error g hg hn' o p₁ p₂ hR hL15 hτ.le
      hτsmall hfar₁ hfar₂ hRic'
  refine ⟨F, Lf, u₀, u, b, hFc, hF, hFeq, hrep₀, htrace, hb, hbrep, hbΔ, ?_⟩
  intro x hx
  have hxc : x ∈ riemannianClosedBallOf g o R := by
    change riemannianEDistOf g o x ≤ ENNReal.ofReal R
    exact le_of_lt hx
  have hex := he x hxc
  have hh := herr x hx
  rw [hn] at hh
  change |b x - f x| ≤ e x + C * (4 * m / (L - 1) + m * Real.sqrt τ) * R at hh
  have hc := mul_le_mul_of_nonneg_right herror hR.le
  linarith
end DifferentialGeometry
