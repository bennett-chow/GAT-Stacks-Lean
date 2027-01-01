/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientCurveMean
import CheegerColdingNaber.Geometry.Metric.GradientGramSegments

/-! Actual endpoint mixed gradients from coordinate quotients and Hessian segment energy.
Source: CN15 published (3.108)--(3.110). -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry
open Geometry.Connection Tensor0SBundle Geometry.Operator Geometry.Riemannian
open Geometry.Riemannian.Exponential Geometry.Riemannian.VolumeComparison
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

/-- An actual mixed gradient at one endpoint is controlled by endpoint coordinate
quotients, the longitudinal gradient defect and genuine Hessian segment energy. -/
theorem enorm_inner_gradFun_le_endpoint_quotients_add_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (x y : M) (hpath : ∀ t ∈ Icc (0 : ℝ) 1, minJoin g hEnorm x y t ∈ U)
    (hd : 0 < (riemannianEDist I x y).toReal) {A B : ℝ} (hB : 0 ≤ B)
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1,
      let z := minJoin g hEnorm x y t
      g.inner z (gradFun g f z) (gradFun g f z) ≤ A ^ 2)
    (hhg : ∀ t ∈ Icc (0 : ℝ) 1,
      let z := minJoin g hEnorm x y t
      Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) ≤ B) :
    ‖g.inner x (gradFun g f x) (gradFun g h x)‖ₑ ≤
      ENNReal.ofReal (|h y - h x| / (riemannianEDist I x y).toReal +
        B * Real.sqrt (A ^ 2 + 1 - 2 * |f y - f x| / (riemannianEDist I x y).toReal)) +
      riemannianEDist I x y * ∫⁻ t in Icc (0 : ℝ) 1,
        let z := minJoin g hEnorm x y t
        ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
          Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
          Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
          Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z))) := by
  let γ := minJoin g hEnorm x y
  let φ := fun z => g.inner z (gradFun g f z) (gradFun g h z)
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := contMDiffOn_univ.mp
    (intrinsicGeodesic_contMDiffOn g hEnorm x (minimizingVec g hEnorm x y))
  have hspeed (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) =
        (riemannianEDist I x y).toReal ^ 2 := by
    have hs := intrinsicGeodesic_speedSq_eq g hEnorm x (minimizingVec g hEnorm x y) t
    have hl := minimizingVec_len g hEnorm x y
    have hp := metric_inner_self_nonneg g x (minimizingVec g hEnorm x y)
    change g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = _ at hs
    rw [hs]
    nlinarith [Real.sq_sqrt hp]
  have hmean := abs_integral_inner_gradFun_le_endpoint_quotients g hγ
    (fun t ht => (hf.of_le (by simp)).contMDiffAt (hU.mem_nhds (hpath t ht)))
    (fun t ht => (hh.of_le (by simp)).contMDiffAt (hU.mem_nhds (hpath t ht)))
    hd hB hspeed hfg hhg
  change |∫ t, φ (γ t) ∂μ| ≤ _ at hmean
  dsimp only [γ] at hmean
  rw [minJoin_one, minJoin_zero] at hmean
  have hφ := contMDiffOn_inner_gradFun g hU hf hh
  have hc : ContinuousOn (φ ∘ γ) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((hφ.continuousOn.continuousAt (hU.mem_nhds (hpath t ht))).comp
      hγ.continuous.continuousAt).continuousWithinAt
  have hi : Integrable (φ ∘ γ) μ := hc.integrableOn_Icc
  have H := enorm_sub_integral_le_lintegral_enorm_sub hi (φ x)
  have hvar := enorm_inner_gradFun_minJoin_sub_le_lintegral_hessian g hEnorm hU hf hh x y hpath
  let energy := riemannianEDist I x y * ∫⁻ t in Icc (0 : ℝ) 1,
        let z := γ t
        ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
          Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
          Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
          Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z)))
  have hvarmean : (∫⁻ t, ‖φ x - φ (γ t)‖ₑ ∂μ) ≤ energy := by
    calc
      _ ≤ ∫⁻ _t : ℝ, energy ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [enorm_sub_rev]
        exact hvar t ht
      _ = energy := by rw [lintegral_const, measure_univ, mul_one]
  have hnormmean : ‖∫ t, φ (γ t) ∂μ‖ₑ ≤
      ENNReal.ofReal (|h y - h x| / (riemannianEDist I x y).toReal +
        B * Real.sqrt (A ^ 2 + 1 - 2 * |f y - f x| / (riemannianEDist I x y).toReal)) := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hmean
  have htri := enorm_add_le (φ x - ∫ t, φ (γ t) ∂μ) (∫ t, φ (γ t) ∂μ)
  rw [sub_add_cancel] at htri
  exact htri.trans ((add_le_add (H.trans hvarmean) hnormmean).trans_eq (add_comm _ _))
end DifferentialGeometry
