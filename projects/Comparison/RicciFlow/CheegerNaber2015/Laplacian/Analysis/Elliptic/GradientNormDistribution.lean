/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientKato
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual harmonic-gradient norm satisfies its canonical weak Kato inequality. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison

/-- Square-root regularizations converge against actual compact continuous tests,
with a locally finite measure and no finite-total-mass assumption. -/
theorem tendsto_integral_sqrt_add_mul
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {e f : X → ℝ} (he : Continuous e) (hf : Continuous f) (hfc : HasCompactSupport f)
    {ε : ℕ → ℝ} (hε : ∀ i, ε i ≤ 1) (hεzero : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, Real.sqrt (ε i + e x) * f x ∂μ) atTop
      (𝓝 (∫ x, Real.sqrt (e x) * f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => Real.sqrt (1 + e x) * |f x|)
  · exact Eventually.of_forall fun i =>
      (((continuous_const.add he).sqrt).mul hf).aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hε i])) (abs_nonneg _)
  · exact (((continuous_const.add he).sqrt).mul hf.abs).integrable_of_hasCompactSupport
      hfc.abs.mul_left
  · exact Eventually.of_forall fun x => by
      have hh := (Real.continuous_sqrt.tendsto (0 + e x)).comp (hεzero.add_const (e x))
      simpa only [zero_add, Function.comp_apply] using hh.mul_const (f x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual gradient length of a locally harmonic smooth function has
Delta at least minus kappa times itself in the distributional sense. Critical
points are retained; no smoothness of the unregularized norm is asserted. -/
theorem neg_gradient_norm_isLaplacianLEDistributionalOn_of_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ)) :
    IsLaplacianLEDistributionalOn g (fun x => -Real.sqrt (normGradSqFun g u x))
      (fun x => κ * Real.sqrt (normGradSqFun g u x)) U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let e := normGradSqFun g u
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := normGradSqFun_contMDiff g hu
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hε1 (i : ℕ) : ε i ≤ 1 := by
    dsimp only [ε]
    exact inv_le_one_of_one_le₀ (by have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have hεzero : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let q := fun i x => Real.sqrt (ε i + e x)
  have hq (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q i) :=
    contMDiff_sqrt_pos_add e he (normGradSqFun_nonneg g u) (hε i)
  have hweak (i : ℕ) : IsLaplacianLEDistributionalOn g (fun x => -q i x)
      (fun x => κ * q i x) U := by
    apply IsLaplacianLEDistributionalOn.of_smooth g hU (hq i).neg
      ((continuous_const.mul (hq i).continuous).continuousOn.locallyIntegrableOn hU.measurableSet)
    intro x hx
    have hb := laplacian_regularized_gradient_norm_ge_of_harmonic g hu hU hharm hκ (hε i) hRic hx
    rw [Δ_g_neg (g := g) (hq i), ← laplacian_levi_eq g (hq i)]
    change -laplacian (LeviCivita g) g (q i) x ≤ κ * q i x
    change -κ * q i x ≤ laplacian (LeviCivita g) g (q i) x at hb
    linarith
  refine ⟨hU, he.continuous.sqrt.neg.continuousOn.locallyIntegrableOn hU.measurableSet,
    (continuous_const.mul he.continuous.sqrt).continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro φ hφc hφU hφ0
  have hleft := tendsto_integral_sqrt_add_mul (μ := μ) he.continuous
    (Δ_g_contMDiff g φ).continuous
    (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφc)) hε1 hεzero
  have hright := tendsto_integral_sqrt_add_mul (μ := μ) he.continuous
    φ.contMDiff.continuous hφc hε1 hεzero
  have hb (i : ℕ) := (hweak i).test_le φ hφc hφU hφ0
  simp only [neg_mul, integral_neg, mul_assoc, integral_const_mul] at hb ⊢
  exact le_of_tendsto_of_tendsto hleft.neg (hright.const_mul κ) (Eventually.of_forall hb)

/-- The weak Kato inequality requires smoothness only on the harmonic domain.
Every test is localized before smooth extension, so no extension of the original
function or its harmonicity is imposed outside that domain. -/
theorem neg_gradient_norm_isLaplacianLEDistributionalOn_of_contMDiffOn_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g U (-κ)) :
    IsLaplacianLEDistributionalOn g (fun x => -Real.sqrt (normGradSqFun g u x))
      (fun x => κ * Real.sqrt (normGradSqFun g u x)) U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have he : ContinuousOn (normGradSqFun g u) U :=
    (contMDiffOn_inner_gradFun g hU hu hu).continuousOn
  refine ⟨hU, he.sqrt.neg.locallyIntegrableOn hU.measurableSet,
    (continuousOn_const.mul he.sqrt).locallyIntegrableOn hU.measurableSet, ?_⟩
  intro φ hφc hφU hφ0
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport φ) hU hφU hu
  let V := U ∩ interior {x | F x = u x}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hKV : tsupport φ ⊆ V := fun x hx =>
    ⟨hφU hx, mem_interior_iff_mem_nhds.mpr (hFu x hx)⟩
  have hFV : ∀ x ∈ V, laplacian (LeviCivita g) g F x = 0 := by
    intro x hx
    have heq : F =ᶠ[𝓝 x] u := mem_interior_iff_mem_nhds.mp hx.2
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hu.contMDiffAt (hU.mem_nhds hx.1)) heq]
    exact hharm x hx.1
  have hweak := neg_gradient_norm_isLaplacianLEDistributionalOn_of_harmonic
    g hF hV hFV hκ (fun x hx v => hRic x hx.1 v)
  have hh := hweak.test_le φ hφc hKV hφ0
  have hEq (x : M) (hx : x ∈ tsupport φ) :
      normGradSqFun g F x = normGradSqFun g u x := by
    simp only [normGradSqFun_def, gradFun_def]
    rw [(hFu x hx).mfderiv_eq]
    rfl
  have hleft : (fun x => -Real.sqrt (normGradSqFun g F x) * ΔG g φ x) =
      (fun x => -Real.sqrt (normGradSqFun g u x) * ΔG g φ x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hEq x hx]
    · have hz : ΔG g φ x = 0 := by
        change ΔG g ⟨φ, φ.contMDiff⟩ x = 0
        rw [← laplacian_levi_eq g φ.contMDiff x,
          laplacian_congr_of_eventuallyEq (LeviCivita g) g φ.contMDiff.contMDiffAt
            contMDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp hx),
          laplacian_const]
      simp only [hz, mul_zero]
  have hright : (fun x => κ * Real.sqrt (normGradSqFun g F x) * φ x) =
      (fun x => κ * Real.sqrt (normGradSqFun g u x) * φ x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hEq x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp only [mul_zero]
  rwa [hleft, hright] at hh

end DifferentialGeometry
