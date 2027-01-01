/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.ScalarGradientLp
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Scalar
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactGradientConstruction
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual weak gradients with smooth approximants retaining the H1 zero support domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every element of the canonical H1 zero closure has an actual weak gradient
and compact smooth approximants supported in the same set, converging in both
the completion and actual metric-gradient L2. No domain regularity is required. -/
theorem scalarH10_exists_supported_weak_gradient
    (g : SmoothRiemannianMetric I M) {Ω : Set M} (u : TensorH1Compl g 0 0)
    (hu : u ∈ scalarH10 g Ω) :
    ∃ G : ∀ x : M, TangentSpace I x,
      HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G ∧
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g) ∧
      ∃ S : ℕ → SmoothCcTensorH1 g 0 0,
        (∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆ Ω) ∧
        Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 u) ∧
        Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
          (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - G x)
          (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - G x))) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let δ : ℕ → ℝ := fun n => (2 : ℝ)⁻¹ ^ n
  let ε : ℕ → ℝ≥0∞ := fun n => (2 : ℝ≥0∞)⁻¹ ^ n
  have hδε (n : ℕ) : ENNReal.ofReal (δ n) = ε n := by
    simp only [δ, ε, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hεmono : Antitone ε := fun _ _ h =>
    pow_le_pow_of_le_one (by positivity) (by norm_num) h
  have hcl : u ∈ closure (((smoothScalarTestsOn g Ω).map
      (smoothToTensorH1Compl g 0 0).toLinearMap) : Set (TensorH1Compl g 0 0)) := hu
  have hchoose (n : ℕ) : ∃ S : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆ Ω ∧
        dist (smoothToTensorH1Compl g 0 0 S) u < δ n := by
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hcl (δ n) (hδpos n)
    obtain ⟨S, hS, rfl⟩ := hv
    exact ⟨S, hS, by simpa only [dist_comm] using! hdist⟩
  choose S hsupport hS using hchoose
  have herr (n : ℕ) : ‖smoothToTensorH1Compl g 0 0 (S n) - u‖ ≤ δ n := by
    simpa only [dist_eq_norm', norm_sub_rev] using (hS n).le
  have hSlim : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 u) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) herr hδlim
  let f (n : ℕ) := TensorRSField.scalar0 (S n).toCcTensor.toSection
  let U := tensorH1ScalarLpNoncompact g u
  have hscalar : Tendsto (fun n => eLpNorm (fun x => f n x - U x) 2 μ) atTop (𝓝 0) := by
    have hlim := (tensorH1ScalarLpNoncompact g).continuous.continuousAt.tendsto.comp hSlim
    have heq (n : ℕ) : eLpNorm (fun x => f n x - U x) 2 μ =
        edist (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 (S n))) U := by
      rw [Lp.edist_def, tensorH1ScalarLpNoncompact_smooth]
      apply eLpNorm_congr_ae
      filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2)]
        with x hx
      change f n x - U x = _ - U x
      rw [hx]
    simpa only [heq, U, Function.comp_apply] using (tendsto_iff_edist_tendsto_0.mp hlim)
  have hf (n : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f n) :=
    TensorRSField.scalar0_smooth (S n).toCcTensor.toSection
  have hc (n : ℕ) : HasCompactSupport (f n) :=
    SmoothCcTensor.hasCompactSupport_scalar0 g (S n).toCcTensor
  let V (n : ℕ) := gradG g ⟨f n, hf n⟩
  let d (n m : ℕ) : ℝ≥0∞ := eLpNorm (fun x => Real.sqrt
    (g.inner x (V n x - V m x) (V n x - V m x))) 2 μ
  have hdbound (n m : ℕ) : d n m ≤ ε n + ε m := by
    refine (scalar_grad_sub_eLpNorm_le_h1_norm g (S n) (S m)).trans ?_
    rw [← hδε, ← hδε, ← ENNReal.ofReal_add (hδpos n).le (hδpos m).le]
    apply ENNReal.ofReal_le_ofReal
    calc
      ‖smoothToTensorH1Compl g 0 0 (S n) - smoothToTensorH1Compl g 0 0 (S m)‖ =
          ‖(smoothToTensorH1Compl g 0 0 (S n) - u) -
            (smoothToTensorH1Compl g 0 0 (S m) - u)‖ := by congr 1; abel
      _ ≤ ‖smoothToTensorH1Compl g 0 0 (S n) - u‖ +
          ‖smoothToTensorH1Compl g 0 0 (S m) - u‖ := norm_sub_le _ _
      _ ≤ δ n + δ m := add_le_add (herr n) (herr m)
  let r : ℕ → ℝ≥0∞ := fun n => 2 * ε n
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hεlim (Or.inr (by norm_num))
  have hstep (n : ℕ) : d (n + 1) n ≤ r n := by
    calc
      d (n + 1) n ≤ ε (n + 1) + ε n := hdbound _ _
      _ ≤ ε n + ε n := by gcongr; exact hεmono (Nat.le_succ n)
      _ = r n := (two_mul _).symm
  have hsum : (∑' n, d (n + 1) n) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hstep)
    dsimp only [r, ε]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    norm_num
  have htail (n : ℕ) : ∀ᶠ m in atTop, d n m ≤ r n := by
    filter_upwards [eventually_ge_atTop n] with m hm
    calc
      d n m ≤ ε n + ε m := hdbound _ _
      _ ≤ ε n + ε n := by gcongr; exact hεmono hm
      _ = r n := (two_mul _).symm
  have hweak (n : ℕ) : HasWeakRiemannianGradLp g (f n) (fun x => V n x) :=
    hasWeakRiemannianGradLp_of_smooth
      (Analysis.Sobolev.Intrinsic.hasWeakRiemannianGrad_grad_g_of_contMDiff g (hf n))
  obtain ⟨G, hG, hGmem, hGlim⟩ := exists_weak_gradient_of_summable_metric_steps g V
    (fun n => SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2) (Lp.memLp U)
    hweak (fun n => memLp_metric_grad_of_compactSupport g (hf n) (hc n) 2)
    hscalar hsum hr htail
  exact ⟨G, hG, hGmem, S, hsupport, hSlim, hGlim⟩
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
