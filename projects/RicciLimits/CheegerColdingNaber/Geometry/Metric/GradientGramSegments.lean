/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientSegments
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.Geometry.Metric.GradientIntegrability
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-! Actual Hessian control of mixed gradient pairings along minimizing segments.
Sources: Chow GSM245 lecture04 `eq:metric compatibility LC`; lecture07
`eq: covar deriv of metric g is zero`; lecture08 `eq: Hess of fcn u`.
Application: CN15 published (3.108)--(3.110). -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry
open Geometry.Connection Tensor0SBundle Geometry.Operator Geometry.Riemannian
open Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison

section Segments
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- Actual mixed gradient pairings vary along minimizing segments by the
integral of the two invariant Hessian-gradient contractions. -/
theorem enorm_inner_gradFun_sub_le_lintegral_hessian_minJoin
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (x y : M) (hpath : ∀ t ∈ Icc (0 : ℝ) 1, minJoin g hEnorm x y t ∈ U) :
    ‖g.inner y (gradFun g f y) (gradFun g h y) -
      g.inner x (gradFun g f x) (gradFun g h x)‖ₑ ≤ riemannianEDist I x y *
      ∫⁻ t in Icc (0 : ℝ) 1,
        let z := minJoin g hEnorm x y t
        ENNReal.ofReal (Real.sqrt (Tensor0SBundle.normSq0S g z 2 (hessTensorAt g f z)) *
          Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
          Real.sqrt (Tensor0SBundle.normSq0S g z 2 (hessTensorAt g h z)) *
          Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z))) := by
  have hφ := contMDiffOn_inner_gradFun g hU hf hh
  apply (enorm_sub_le_lintegral_gradient_minJoin g hEnorm x y
    (fun t ht => (hφ.of_le (by simp)).contMDiffAt (hU.mem_nhds (hpath t ht)))).trans
  apply mul_le_mul' le_rfl
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  exact ENNReal.ofReal_le_ofReal
    (sqrt_inner_gradFun_pairing_le_of_contMDiffOn g hU (hpath t ht) hf hh)
/-- Actual mixed gradient pairings vary along minimizing segments by the
integral of the two invariant Hessian-gradient contractions. -/
theorem enorm_inner_gradFun_minJoin_sub_le_lintegral_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (x y : M) (hpath : ∀ t ∈ Icc (0 : ℝ) 1, minJoin g hEnorm x y t ∈ U) :
    ∀ t ∈ Icc (0 : ℝ) 1,
    ‖g.inner (minJoin g hEnorm x y t)
      (gradFun g f (minJoin g hEnorm x y t)) (gradFun g h (minJoin g hEnorm x y t)) -
      g.inner x (gradFun g f x) (gradFun g h x)‖ₑ ≤ riemannianEDist I x y *
      ∫⁻ t in Icc (0 : ℝ) 1,
        let z := minJoin g hEnorm x y t
        ENNReal.ofReal (Real.sqrt (Tensor0SBundle.normSq0S g z 2 (hessTensorAt g f z)) *
          Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
          Real.sqrt (Tensor0SBundle.normSq0S g z 2 (hessTensorAt g h z)) *
          Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z))) := by
  intro t ht
  have hφ := contMDiffOn_inner_gradFun g hU hf hh
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (minJoin g hEnorm x y) (Icc (0 : ℝ) t) :=
    (intrinsicGeodesic_contMDiffOn g hEnorm x (minimizingVec g hEnorm x y)).mono
      (subset_univ _)
  have hvar := enorm_sub_le_lintegral_gradient_mul_speed g ht.1 hc
    (fun s hs => (hφ.of_le (by simp)).contMDiffAt
      (hU.mem_nhds (hpath s ⟨hs.1, hs.2.trans ht.2⟩)))
  rw [minJoin_zero] at hvar
  apply hvar.trans
  calc
    _ ≤ ∫⁻ s in Icc (0 : ℝ) t,
        riemannianEDist I x y *
          ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x y s) 2
            (hessTensorAt g f (minJoin g hEnorm x y s))) *
            Real.sqrt (g.inner (minJoin g hEnorm x y s)
              (gradFun g h (minJoin g hEnorm x y s))
              (gradFun g h (minJoin g hEnorm x y s))) +
            Real.sqrt (normSq0S g (minJoin g hEnorm x y s) 2
              (hessTensorAt g h (minJoin g hEnorm x y s))) *
            Real.sqrt (g.inner (minJoin g hEnorm x y s)
              (gradFun g f (minJoin g hEnorm x y s))
              (gradFun g f (minJoin g hEnorm x y s)))) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      have hspeed := intrinsicGeodesic_speedSq_eq g hEnorm x (minimizingVec g hEnorm x y) s
      change g.inner (minJoin g hEnorm x y s)
        (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) s 1)
        (mfderiv 𝓘(ℝ, ℝ) I (minJoin g hEnorm x y) s 1) = _ at hspeed
      rw [hspeed, minimizingVec_len,
        ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y), mul_comm]
      apply mul_le_mul' le_rfl
      exact ENNReal.ofReal_le_ofReal (sqrt_inner_gradFun_pairing_le_of_contMDiffOn g hU
        (hpath s ⟨hs.1, hs.2.trans ht.2⟩) hf hh)
    _ = riemannianEDist I x y * _ :=
      lintegral_const_mul' _ _ (riemannianEDist_ne_top (I := I) x y)
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set (Icc_subset_Icc le_rfl ht.2))
end Segments
end DifferentialGeometry
