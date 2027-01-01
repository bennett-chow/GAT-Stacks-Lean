/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.MixedGradientAverage
import CheegerColdingNaber.Geometry.Comparison.NormalizedLocalizedSegment

/-! Actual local mixed-gradient estimate with relative strips and localized Hessian energy.
Source: CN15 published (3.107)--(3.113); the displayed estimate avoids absolute noncollapse. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal NNReal ProbabilityTheory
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
  [PseudoMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open Integral.Measure

/-- A local mixed-gradient estimate on actual source volume: relative strip mass,
explicit approximation error and localized Hessian energy, without absolute noncollapse. -/
theorem lintegral_cond_inner_gradFun_le_strip_error_add_localized_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R : ℝ} (hq : 0 ≤ q)
    {f h : M → ℝ} {U S V W : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hS : MeasurableSet S) (hV : MeasurableSet V) (hVU : V ⊆ U)
    (hS0 : riemannianVolumeMeasure I M g S ≠ 0)
    (hSfin : riemannianVolumeMeasure I M g S ≠ ⊤)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, riemannianEDist I x y < ENNReal.ofReal R)
    (hballs : ∀ x ∈ S, {y : M | riemannianEDist I x y < ENNReal.ofReal R} ⊆ W)
    (hRic : ricciBoundedBelowOn g W
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hpath : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, minJoin g hEnorm x y t ∈ V)
    {L B : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hfg : ∀ z ∈ U, g.inner z (gradFun g f z) (gradFun g f z) ≤ L ^ 2)
    (hhg : ∀ z ∈ U, Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) ≤ B)
    {Y : Type*} [PseudoMetricSpace Y] (F : M → WithLp 2 (ℝ × Y))
    (hF : Measurable (fun y => (F y).fst)) (v : Y → ℝ)
    (C : ℝ≥0) (hv : LipschitzWith C v) {ε δ D : ℝ}
    (hε : 0 ≤ ε) (hεδ : ε < δ) (hD : 0 ≤ D)
    (hdist : ∀ x ∈ S, ∀ y ∈ S, |dist x y - dist (F x) (F y)| ≤ ε)
    (hfc : ∀ y ∈ S, |f y - (F y).fst| ≤ ε)
    (hhc : ∀ y ∈ S, |h y - v (F y).snd| ≤ ε)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, dist (F x).snd (F y).snd ≤ D)
    {α : ℝ≥0∞} (hstrip : ∀ x ∈ S,
      (riemannianVolumeMeasure I M g)[|S] {y | |(F y).fst - (F x).fst| ≤ δ} ≤ α) :
    (∫⁻ x, ‖g.inner x (gradFun g f x) (gradFun g h x)‖ₑ
      ∂(riemannianVolumeMeasure I M g)[|S]) ≤ ENNReal.ofReal (L * B) * α +
      ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε) +
        B * (Real.sqrt (L ^ 2 - 1) + Real.sqrt 2 *
          (D / δ + Real.sqrt (3 * ε / (δ - ε))))) +
      2 * ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
        (riemannianVolumeMeasure I M g S)⁻¹ *
      ∫⁻ z in V, ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
          Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
          Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
          Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z)))
        ∂riemannianVolumeMeasure I M g := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let ν := μ[|S]
  let : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS0 hSfin
  have hνS : ∀ᵐ y ∂ν, y ∈ S := ProbabilityTheory.ae_cond_mem hS
  let H := fun z => ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
    Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
    Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
    Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z)))
  let e := U.indicator H
  have he : Measurable e := by
    have hc : ContinuousOn H U := by
      intro z hz
      have hsf := Real.continuous_sqrt.continuousAt.comp
        (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf hz)
      have hsh := Real.continuous_sqrt.continuousAt.comp
        (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hh hz)
      have hgf := Real.continuous_sqrt.continuousAt.comp
        (continuousAt_inner_gradFun g ((hf.of_le (by simp)).contMDiffAt (hU.mem_nhds hz))
          ((hf.of_le (by simp)).contMDiffAt (hU.mem_nhds hz)))
      have hgh := Real.continuous_sqrt.continuousAt.comp
        (continuousAt_inner_gradFun g ((hh.of_le (by simp)).contMDiffAt (hU.mem_nhds hz))
          ((hh.of_le (by simp)).contMDiffAt (hU.mem_nhds hz)))
      exact (ENNReal.continuous_ofReal.continuousAt.comp
        ((hsf.mul hgh).add (hsh.mul hgf))).continuousWithinAt
    exact hc.measurable_piecewise continuous_const.continuousOn hU.measurableSet
  let err := ENNReal.ofReal (L * B) * α +
    ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε) +
      B * (Real.sqrt (L ^ 2 - 1) + Real.sqrt 2 * (D / δ + Real.sqrt (3 * ε / (δ - ε)))))
  let energy := fun x y => riemannianEDist I x y * (∫⁻ t in Icc (0 : ℝ) 1,
    e (minJoin g hEnorm x y t))
  have hpoint : ∀ᵐ x ∂ν,
      ‖g.inner x (gradFun g f x) (gradFun g h x)‖ₑ ≤ err + ∫⁻ y, energy x y ∂ν := by
    filter_upwards [hνS] with x hx
    have Hx := enorm_inner_gradFun_le_strip_mass_add_segment_energy g hEnorm hU hf hh ν hνS x hx
      (fun y hy t ht => hVU (hpath x hx y hy t ht)) hL hB
      (fun y hy t ht => hfg _ (hVU (hpath x hx y hy t ht)))
      (fun y hy t ht => hhg _ (hVU (hpath x hx y hy t ht))) F hF v C hv hε hεδ hD
      (hdist x hx) hfc hhc (htrans x hx) (hstrip x hx)
    apply Hx.trans_eq
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hνS] with y hy
    dsimp only [energy]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact (indicator_of_mem (hVU (hpath x hx y hy t ht)) H).symm
  have hs := lintegral_cond_pair_minJoin_le_of_containment g hEnorm hn hq hS hV hS0 hSfin
    hcross hballs hRic hpath e he
  have hVe : (∫⁻ z in V, e z ∂μ) = ∫⁻ z in V, H z ∂μ := by
    apply setLIntegral_congr_fun hV
    intro z hz
    exact indicator_of_mem (hVU hz) H
  rw [hVe] at hs
  calc
    _ ≤ ∫⁻ x, err + ∫⁻ y, energy x y ∂ν ∂ν := lintegral_mono_ae hpoint
    _ = err + ∫⁻ x, ∫⁻ y, energy x y ∂ν ∂ν := by
      rw [lintegral_add_left (f := fun _ => err) measurable_const,
        lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add le_rfl hs
end DifferentialGeometry
