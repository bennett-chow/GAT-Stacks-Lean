/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.LocalWeightedGreen

/-! Weighted local harmonic tests with a distinct smooth coordinate. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth local weight and a local harmonic function satisfy the exact
compact-test product identity, including integrability of both terms. -/
theorem integrable_weighted_cross_gradFun_and_local_harmonic_green
    (g : SmoothRiemannianMetric I M) {u w φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (hw : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => w x * g.inner x (gradFun g u x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => φ x * g.inner x (gradFun g u x) (gradFun g w x))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, w x * g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -∫ x, φ x * g.inner x (gradFun g u x) (gradFun g w x)
        ∂riemannianVolumeMeasure I M g := by
  obtain ⟨V, hV, hVeq⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport φ) hU hφU hu
  obtain ⟨W, hW, hWeq⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    (isClosed_tsupport φ) hU hφU hw
  have hVG (x : M) (hx : x ∈ tsupport φ) : gradFun g V x = gradFun g u x := by
    simp only [gradFun_def]
    rw [(hVeq x hx).mfderiv_eq]
    rfl
  have hWG (x : M) (hx : x ∈ tsupport φ) : gradFun g W x = gradFun g w x := by
    simp only [gradFun_def]
    rw [(hWeq x hx).mfderiv_eq]
    rfl
  have hφzero (x : M) (hx : x ∉ tsupport φ) : gradFun g φ x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hleft (x : M) : W x * g.inner x (gradFun g V x) (gradFun g φ x) =
      w x * g.inner x (gradFun g u x) (gradFun g φ x) := by
    by_cases hx : x ∈ tsupport φ
    · rw [(hWeq x hx).self_of_nhds, hVG x hx]
    · simp only [hφzero x hx, map_zero, mul_zero]
  have hright (x : M) : φ x * g.inner x (gradFun g V x) (gradFun g W x) =
      φ x * g.inner x (gradFun g u x) (gradFun g w x) := by
    by_cases hx : x ∈ tsupport φ
    · rw [hVG x hx, hWG x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hlc : HasCompactSupport (fun x =>
      W x * g.inner x (gradFun g V x) (gradFun g φ x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hφc
    intro x hx
    by_contra hxp
    exact hx (by dsimp only; rw [hφzero x hxp, map_zero, mul_zero])
  have hrc : HasCompactSupport (fun x =>
      φ x * g.inner x (gradFun g V x) (gradFun g W x)) := hφc.mul_right
  have hli : Integrable (fun x => W x * g.inner x (gradFun g V x) (gradFun g φ x)) μ :=
    Continuous.integrable_of_hasCompactSupport
      (hW.continuous.mul (contMDiffOn_univ.mp
        (contMDiffOn_inner_gradFun g isOpen_univ hV.contMDiffOn hφ.contMDiffOn)).continuous) hlc
  have hri : Integrable (fun x => φ x * g.inner x (gradFun g V x) (gradFun g W x)) μ :=
    Continuous.integrable_of_hasCompactSupport
      (hφ.continuous.mul (contMDiffOn_univ.mp
        (contMDiffOn_inner_gradFun g isOpen_univ hV.contMDiffOn hW.contMDiffOn)).continuous) hrc
  have hs : tsupport (fun x => W x * φ x) ⊆ U :=
    tsupport_mul_subset_right.trans hφU
  have hgreen := (integrable_inner_gradFun_and_local_green
    g hU hu (hW.mul hφ) hφc.mul_left hs).2
  have hprod (x : M) : g.inner x (gradFun g u x) (gradFun g (fun y => W y * φ y) x) =
      W x * g.inner x (gradFun g V x) (gradFun g φ x) +
        φ x * g.inner x (gradFun g V x) (gradFun g W x) := by
    have hd := gradientFun_mul g (hW.mdifferentiableAt (by simp) (x := x))
      (hφ.mdifferentiableAt (by simp) (x := x))
    simp only [gradient_eq_gradFun] at hd
    rw [hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [hVG x hx]
    · simp only [hφzero x hx, map_zero, image_eq_zero_of_notMem_tsupport hx,
        mul_zero, zero_mul]
  have hzero (x : M) : W x * φ x * laplacian (LeviCivita g) g u x = 0 := by
    by_cases hx : x ∈ tsupport φ
    · rw [hharm x (hφU hx), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul]
  change (∫ x, g.inner x (gradFun g u x) (gradFun g (fun y => W y * φ y) x) ∂μ) =
    -∫ x, W x * φ x * laplacian (LeviCivita g) g u x ∂μ at hgreen
  simp only [hprod, hzero, integral_zero, neg_zero] at hgreen
  rw [integral_add hli hri] at hgreen
  refine ⟨hli.congr (Eventually.of_forall hleft), hri.congr (Eventually.of_forall hright), ?_⟩
  have heq := eq_neg_of_add_eq_zero_left hgreen
  simpa only [hleft, hright] using heq

/-- A nonlinear weight of a second local coordinate tests a harmonic direction
against the actual cross-gradient coefficient. -/
theorem integral_nonlinear_cross_gradFun_eq_of_harmonic
    (g : SmoothRiemannianMetric I M) {u v φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, ψ (v x) * g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -∫ x, φ x * deriv ψ (v x) * g.inner x (gradFun g u x) (gradFun g v x)
        ∂riemannianVolumeMeasure I M g := by
  have heq := (integrable_weighted_cross_gradFun_and_local_harmonic_green
    g hU hu (hψ.contMDiff.comp_contMDiffOn hv) hharm hφ hφc hφU).2.2
  simp only [Function.comp_def] at heq
  rw [heq]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · have hd := gradientFun_comp g (hψ.differentiable (by simp) (v x))
        ((hv.contMDiffAt (hU.mem_nhds (hφU hx))).mdifferentiableAt (by simp))
      simp only [gradient_eq_gradFun] at hd
      rw [hd, map_smul, smul_eq_mul]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul, zero_mul]
end DifferentialGeometry
