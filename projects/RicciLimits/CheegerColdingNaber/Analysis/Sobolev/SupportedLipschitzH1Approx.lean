/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.CompactScalarH1Bounds
import CheegerColdingNaber.Analysis.Sobolev.LpNormalCompositionLimit
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic
import DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation
import CheegerColdingNaber.Analysis.Sobolev.ScalarGradientLp

/-! Bounded smooth approximants retaining a prescribed open support domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact intrinsically Lipschitz functions have actual compact smooth
scalar tensor approximants supported in any prescribed open neighborhood of
their closed support, with a common H1 bound and scalar L2 convergence. -/
theorem exists_bounded_supported_smooth_tensor_approx_of_compact_lipschitz
    [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) {U : Set M} (hU : IsOpen U) (hsupp : tsupport f ⊆ U) :
    ∃ (S : ℕ → SmoothCcTensorH1 g 0 0) (C : ℝ),
      (∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆ U) ∧
      (∀ n, ‖smoothToTensorH1Compl g 0 0 (S n)‖ ≤ C) ∧
      (∀ n x, |TensorRSField.scalar0 (S n).toCcTensor.toSection x - f x| <
        1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        TensorRSField.scalar0 (S n).toCcTensor.toSection x - f x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hfcont : Continuous f := Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hf
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : NormalSpace M := inferInstance
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hfK, hKU⟩ := exists_compact_between hc hU hsupp
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hfcont
  let C₀ : ℝ := max B 0 + L + 1
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  let Hf : M → ℝ := K.indicator (fun _ => C₀)
  have hH : MemLp Hf 2 μ := memLp_indicator_const 2 hK.measurableSet C₀
    (Or.inr hK.measure_lt_top.ne)
  have hε (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hεle (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  choose s hs hsc hsK herr hds using fun n : ℕ =>
    Geometry.exists_contMDiff_approximation_of_lipschitz_hasCompactSupport g hf hc
      isOpen_interior hfK (hε n)
  let S (n : ℕ) : SmoothCcTensorH1 g 0 0 :=
    ⟨SmoothCcTensor.ofScalar g ⟨⟨s n, hs n⟩, hsc n⟩⟩
  have hscalar (n : ℕ) : TensorRSField.scalar0 (S n).toCcTensor.toSection = s n :=
    SmoothCcTensor.scalar0_ofScalar g _
  have hsb (n : ℕ) (x : M) : |s n x| ≤ Hf x := by
    by_cases hx : x ∈ K
    · rw [show Hf x = C₀ from indicator_of_mem hx _]
      have hb : |f x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
      have hsabs : |s n x| ≤ |s n x - f x| + |f x| := by
        simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add (s n x) (f x)
      have he := (herr n x).le.trans (hεle n)
      dsimp only [C₀]
      linarith [le_max_left B 0]
    · have hz : s n x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hxS => hx (interior_subset (hsK n hxS)))
      simp only [Hf, indicator_of_notMem hx, hz, abs_zero, le_refl]
  have hdb (n : ℕ) (x : M) : Real.sqrt
      (g.inner x (gradFun g (s n) x) (gradFun g (s n) x)) ≤ Hf x := by
    by_cases hx : x ∈ K
    · rw [show Hf x = C₀ from indicator_of_mem hx _]
      have hh := hds n x (gradFun g (s n) x)
      rw [← inner_gradFun g (s n) x (gradFun g (s n) x)] at hh
      have hq := metric_inner_self_nonneg g x (gradFun g (s n) x)
      rw [abs_of_nonneg hq] at hh
      have hsq := Real.sq_sqrt hq
      have hsqrt := Real.sqrt_nonneg (g.inner x (gradFun g (s n) x) (gradFun g (s n) x))
      have hb : Real.sqrt (g.inner x (gradFun g (s n) x) (gradFun g (s n) x)) ≤
          (L : ℝ) + 1 / ((n : ℝ) + 1) := by nlinarith [L.coe_nonneg, hε n]
      dsimp only [C₀]
      linarith [le_max_right B 0, hεle n]
    · have hxs : x ∉ tsupport (s n) := fun hxS => hx (interior_subset (hsK n hxS))
      have heq : s n =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.mp hxs
      have hz : gradFun g (s n) x = 0 := by
        apply gradFun_eq_zero_of_mfderiv_eq_zero
        rw [heq.mfderiv_eq, mfderiv_const]
        rfl
      simp only [Hf, indicator_of_notMem hx, hz, map_zero, Real.sqrt_zero, le_refl]
  have hnorm (n : ℕ) : ‖smoothToTensorH1Compl g 0 0 (S n)‖ ≤ 2 * ‖hH.toLp Hf‖ := by
    apply smooth_scalar_h1_norm_le_of_domination g (S n) hH
    · simpa only [hscalar] using hsb n
    · simpa only [hscalar] using hdb n
  have hfbound (x : M) : |f x| ≤ Hf x := by
    by_cases hx : x ∈ K
    · rw [show Hf x = C₀ from indicator_of_mem hx _]
      have hb : |f x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
      dsimp only [C₀]
      linarith [le_max_left B 0, L.coe_nonneg]
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hxS => hx (interior_subset (hfK hxS)))
      simp only [Hf, indicator_of_notMem hx, hz, abs_zero, le_refl]
  have hlim : Tendsto (fun n => eLpNorm (fun x => s n x - f x) 2 μ) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_zero_of_L2_domination (hH.const_mul 2)
      (fun n => ((hs n).continuous.sub hfcont).aestronglyMeasurable)
    · intro n
      filter_upwards with x
      have hh : |s n x - f x| ≤ |s n x| + |f x| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (s n x) (f x)
      change |s n x - f x| ≤ 2 * Hf x
      linarith [hsb n x, hfbound x]
    · filter_upwards with x
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using (herr n x).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨S, 2 * ‖hH.toLp Hf‖, ?_, hnorm, ?_, ?_⟩
  · intro n
    rw [hscalar]
    exact (hsK n).trans (interior_subset.trans hKU)
  · simpa only [hscalar] using herr
  · simpa only [hscalar] using hlim
end DifferentialGeometry
