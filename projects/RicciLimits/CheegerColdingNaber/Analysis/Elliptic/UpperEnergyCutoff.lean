/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.ManifoldViscosity
import CheegerColdingNaber.Analysis.Integration.LipschitzGreen
import CheegerColdingNaber.Analysis.Elliptic.BochnerEnergy
import DifferentialGeometry.Analysis.Elliptic.WeakLaplacian

/-! One-sided distributional cutoff bounds paired with an actual upper energy bound. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A lower upper-test Laplacian bound on an actual compact Lipschitz cutoff
bounds its pairing with a smooth function from above by the upper-value deficit. -/
theorem integral_lipschitz_cutoff_laplacian_le_upper_deficit
    (g : SmoothRiemannianMetric I M) {e χ : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) {L : ℝ≥0}
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    (hχc : HasCompactSupport χ) {K : Set M} (hK : IsCompact K)
    (hχK : tsupport χ ⊆ interior K) {a D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ x ∈ K, e x ≤ a)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => χ y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x) :
    (∫ x, χ x * ΔG g ⟨e, he⟩ x ∂riemannianVolumeMeasure I M g) ≤
      D * ∫ x in K, (a - e x) ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨η, hη, hηc, hηone, hηK, hη01⟩ :=
    exists_mfd_bump (I := I) hχc isOpen_interior hχK
  let φ := fun x => η x * (a - e x)
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ := hη.mul (contMDiff_const.sub he)
  have hφc : HasCompactSupport φ := hηc.mul_right
  have hφ0 (x : M) : 0 ≤ φ x := by
    by_cases hx : x ∈ tsupport η
    · exact mul_nonneg (hη01 (mem_range_self x)).1
        (sub_nonneg.mpr (ha x (interior_subset (hηK hx))))
    · simp only [φ, image_eq_zero_of_notMem_tsupport hx, zero_mul, le_refl]
  have hb := integral_inner_gradFun_le_of_upper_tests g hχ hupper hφ hφc hφ0
  have hg := integral_inner_gradFun_eq_neg_integral_lipschitz_test_laplacian g he hχ hχc
  have hpair (x : M) : g.inner x (gradFun g χ x) (gradFun g φ x) =
      -g.inner x (gradFun g χ x) (gradFun g e x) := by
    by_cases hx : x ∈ tsupport χ
    · have heq : φ =ᶠ[𝓝 x] (fun y => a - e y) := by
        filter_upwards [hηone.filter_mono (nhds_le_nhdsSet hx)] with y hy
        simp only [φ, hy, Pi.one_apply, one_mul]
      have hd : (mfderiv I 𝓘(ℝ, ℝ) φ x : TangentSpace I x →L[ℝ] ℝ) =
          mfderiv I 𝓘(ℝ, ℝ) (fun y => a - e y) x := heq.mfderiv_eq
      rw [g.symm x, inner_gradFun, hd]
      change (mfderiv I 𝓘(ℝ, ℝ) ((fun _ : M => a) - e) x :
        TangentSpace I x →L[ℝ] ℝ) (gradFun g χ x) = _
      rw [mfderiv_sub mdifferentiableAt_const (he.mdifferentiableAt (by simp)), mfderiv_const]
      change (0 - (mfderiv I 𝓘(ℝ, ℝ) e x : TangentSpace I x →L[ℝ] ℝ))
        (gradFun g χ x) = _
      simp only [zero_sub, neg_apply]
      rw [← inner_gradFun, g.symm]
      rfl
    · have hz : gradFun g χ x = 0 := gradFun_eq_zero_of_eventuallyEq_zero g
        (notMem_tsupport_iff_eventuallyEq.mp hx)
      simp only [hz, map_zero, zero_apply, neg_zero]
  have hid : (∫ x, g.inner x (gradFun g χ x) (gradFun g φ x) ∂μ) =
      ∫ x, χ x * ΔG g ⟨e, he⟩ x ∂μ := by
    simp_rw [hpair]
    rw [integral_neg, hg.2, neg_neg]
  have hi : Integrable (K.indicator (fun x => a - e x)) μ :=
    ((continuous_const.sub he.continuous).continuousOn.integrableOn_compact hK).integrable_indicator
      hK.measurableSet
  have hφi : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hle : (∫ x, φ x ∂μ) ≤ ∫ x in K, a - e x ∂μ := by
    rw [← integral_indicator hK.measurableSet]
    apply integral_mono hφi hi
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (ha x hx)) (hη01 (mem_range_self x)).2
    · have hn : x ∉ tsupport η := fun h => hx (interior_subset (hηK h))
      simp only [φ, image_eq_zero_of_notMem_tsupport hn, zero_mul,
        indicator_of_notMem hx, le_refl]
  rw [hid] at hb
  exact hb.2.trans (mul_le_mul_of_nonneg_left hle hD)


/-- Compact intrinsic Lipschitz upper-test subsolutions determine the canonical
manifold distributional Laplacian inequality, with the sign written explicitly. -/
theorem neg_isLaplacianLEDistributionalOn_of_upper_tests
    (g : SmoothRiemannianMetric I M) {χ : M → ℝ} {L : ℝ≥0} {D : ℝ}
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    (hχc : HasCompactSupport χ)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => χ y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x) :
    IsLaplacianLEDistributionalOn g (fun x => -χ x) (fun _ => D) univ := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hc := Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hχ
  refine ⟨isOpen_univ, hc.neg.continuousOn.locallyIntegrableOn MeasurableSet.univ,
    continuousOn_const.locallyIntegrableOn MeasurableSet.univ, ?_⟩
  intro φ hφc _ hφ0
  have hb := integral_inner_gradFun_le_of_upper_tests g hχ hupper φ.contMDiff hφc hφ0
  have hg := integral_inner_gradFun_eq_neg_integral_lipschitz_test_laplacian g
    φ.contMDiff hχ hχc
  have heq : (∫ x, g.inner x (gradFun g χ x) (gradFun g (φ : M → ℝ) x) ∂μ) =
      -∫ x, χ x * ΔG g φ x ∂μ := hg.2
  rw [heq] at hb
  simpa only [neg_mul, integral_neg, integral_const_mul] using hb.2

end DifferentialGeometry
