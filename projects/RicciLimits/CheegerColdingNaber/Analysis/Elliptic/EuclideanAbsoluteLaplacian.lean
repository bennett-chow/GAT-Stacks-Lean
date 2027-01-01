/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.EuclideanSignDerivative
import CheegerColdingNaber.Analysis.Integration.LipschitzGreen
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The actual Euclidean Riemannian Laplacian of the absolute coordinate. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
  Analysis.Sobolev.IntrinsicLp Geometry.Riemannian
private abbrev P := EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every actual compact smooth test for the Euclidean Riemannian Laplacian
identifies the positive line mass in the absolute coordinate. -/
theorem integral_abs_coordinate_mul_euclidean_laplacian_eq_line
    (φ : C^∞⟮𝓘(ℝ, P), P; ℝ⟯) (hφ : HasCompactSupport (φ : P → ℝ)) :
    (∫ x : P, |x 0| * ΔG (euclideanMetric (E := P)) φ x
      ∂riemannianVolumeMeasure 𝓘(ℝ, P) P (euclideanMetric (E := P))) =
      2 * ∫ y : ℝ, φ (EuclideanSpace.single 1 y) := by
  have hB : WithLp.measurableSpace 2 (Fin 2 → ℝ) = borel P := BorelSpace.measurable_eq
  borelize P
  let g : SmoothRiemannianMetric 𝓘(ℝ, P) P := euclideanMetric
  let p : P →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e0 : P := EuclideanSpace.single 0 1
  have hmetric (x y : P) : riemannianEDistOf g x y = edist x y := by
    change riemannianEDistOf (Geometry.standardEuclideanMetric P) x y = edist x y
    exact Geometry.riemannianEDistOf_standardEuclideanMetric x y
  have hLip : LipschitzWith ‖p‖₊ (fun x : P => |x 0|) := by
    simpa [Function.comp_def, p] using lipschitzWith_one_norm.comp p.lipschitzWith
  have hLipG (x y : P) : edist (|x 0|) (|y 0|) ≤
      (‖p‖₊ : ℝ≥0∞) * riemannianEDistOf g x y := by
    rw [hmetric]
    exact hLip x y
  have hg :=
    integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
    g (gradG g φ) (hasCompactSupport_grad_g g φ hφ) hLipG
  have hzero : (volume : Measure P) {x : P | x 0 = 0} = 0 := by
    have hp : LinearMap.ker p.toLinearMap ≠ ⊤ := by
      intro h
      have hh : e0 ∈ LinearMap.ker p.toLinearMap := h.symm ▸ Submodule.mem_top
      change p e0 = 0 at hh
      norm_num [p, e0] at hh
    exact Measure.addHaar_submodule volume (LinearMap.ker p.toLinearMap) hp
  have hae : ∀ᵐ x : P, x 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using hzero
  have hact : tangentSectionAction (gradG g φ) (fun x : P => |x 0|) =ᵐ[volume]
      (fun x => (if x 0 ≤ 0 then (-1 : ℝ) else 1) * fderiv ℝ φ x e0) := by
    filter_upwards [hae] with x hx
    have hgrad : p (gradFun g φ x) = fderiv ℝ φ x e0 := by
      have hh := inner_gradFun g (φ : P → ℝ) x e0
      rw [mfderiv_eq_fderiv] at hh
      change inner ℝ (show P from gradFun g φ x) (show P from e0) =
        fderiv ℝ φ x e0 at hh
      have he : inner ℝ (show P from gradFun g φ x) (show P from e0) =
          p (gradFun g φ x) := by
        simpa only [e0, p, map_one, one_mul] using!
          EuclideanSpace.inner_single_right 0 (1 : ℝ) (show P from gradFun g φ x)
      exact he.symm.trans hh
    rw [tangentSectionAction_def, mfderiv_eq_fderiv]
    change fderiv ℝ (fun y : P => |p y|) x (gradFun g φ x) = _
    rw [(p.hasFDerivAt.abs hx).fderiv]
    change (SignType.sign (p x) : ℝ) * p (gradFun g φ x) = _
    rw [hgrad]
    rcases hx.lt_or_gt with hn | hp
    · simp [p, hn, hn.le]
    · simp [p, hp, not_le_of_gt hp]
  have hC : ContDiff ℝ 1 (φ : P → ℝ) :=
    (contMDiff_iff_contDiff.mp φ.contMDiff).of_le (by simp)
  have hline := EuclideanSpace.integral_stepSign_mul_fderiv_coord_eq_line φ hC hφ
  have hlineB : (∫ x : P, (if x 0 ≤ 0 then (-1 : ℝ) else 1) *
      fderiv ℝ φ x e0) = -2 * ∫ y : ℝ, φ (EuclideanSpace.single 1 y) := by
    convert! hline using 1
    congr! 3
    exact hB.symm
  have hgreen := hg.2
  change (∫ x, tangentSectionAction (gradG g φ) (fun x : P => |x 0|) x
    ∂riemannianVolumeMeasure 𝓘(ℝ, P) P g) =
    -∫ x, |x 0| * ΔG g φ x ∂riemannianVolumeMeasure 𝓘(ℝ, P) P g at hgreen
  rw [show g = euclideanMetric from rfl, riemannianVolumeMeasure_euclideanMetric] at hgreen
  change (∫ x, tangentSectionAction (gradG g φ) (fun x : P => |x 0|) x) =
    -∫ x, |x 0| * ΔG g φ x at hgreen
  rw [integral_congr_ae hact] at hgreen
  rw [riemannianVolumeMeasure_euclideanMetric]
  change (∫ x, |x 0| * ΔG g φ x) = _
  linarith
end DifferentialGeometry
