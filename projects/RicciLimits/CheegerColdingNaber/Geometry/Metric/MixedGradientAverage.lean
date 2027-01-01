/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.MixedGradientApproximation

/-! Relative-strip averaging of actual source mixed gradients and segment Hessian energy.
Source: CN15 published (3.107)--(3.112); no absolute noncollapse hypothesis. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal NNReal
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
  [MeasurableSpace M]

/-- Relative strip mass controls an actual mixed gradient, with an explicit
coordinate/distortion error and genuine averaged minimizing-segment Hessian energy. -/
theorem enorm_inner_gradFun_le_strip_mass_add_segment_energy
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {f h : M → ℝ} {U S : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (μ : Measure M) [IsProbabilityMeasure μ] (hS : ∀ᵐ y ∂μ, y ∈ S)
    (x : M) (hx : x ∈ S)
    (hpath : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, minJoin g hEnorm x y t ∈ U)
    {L B : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hfg : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      let z := minJoin g hEnorm x y t
      g.inner z (gradFun g f z) (gradFun g f z) ≤ L ^ 2)
    (hhg : ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      let z := minJoin g hEnorm x y t
      Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) ≤ B)
    {Y : Type*} [PseudoMetricSpace Y] (F : M → WithLp 2 (ℝ × Y))
    (hF : Measurable (fun y => (F y).fst)) (V : Y → ℝ)
    (C : ℝ≥0) (hV : LipschitzWith C V) {ε δ D : ℝ}
    (hε : 0 ≤ ε) (hεδ : ε < δ) (hD : 0 ≤ D)
    (hdist : ∀ y ∈ S, |dist x y - dist (F x) (F y)| ≤ ε)
    (hfc : ∀ y ∈ S, |f y - (F y).fst| ≤ ε)
    (hhc : ∀ y ∈ S, |h y - V (F y).snd| ≤ ε)
    (htrans : ∀ y ∈ S, dist (F x).snd (F y).snd ≤ D)
    {α : ℝ≥0∞} (hstrip : μ {y | |(F y).fst - (F x).fst| ≤ δ} ≤ α) :
    ‖g.inner x (gradFun g f x) (gradFun g h x)‖ₑ ≤
      ENNReal.ofReal (L * B) * α +
      ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε) +
        B * (Real.sqrt (L ^ 2 - 1) + Real.sqrt 2 *
          (D / δ + Real.sqrt (3 * ε / (δ - ε))))) +
      ∫⁻ y, riemannianEDist I x y * (∫⁻ t in Icc (0 : ℝ) 1,
        let z := minJoin g hEnorm x y t
        ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
          Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
          Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
          Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z)))) ∂μ := by
  classical
  let bad := {y | |(F y).fst - (F x).fst| ≤ δ}
  have hbad : MeasurableSet bad := by
    dsimp only [bad]
    simp_rw [abs_le]
    exact (measurableSet_le measurable_const (hF.sub measurable_const)).inter
      (measurableSet_le (hF.sub measurable_const) measurable_const)
  let err := ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε) +
    B * (Real.sqrt (L ^ 2 - 1) + Real.sqrt 2 * (D / δ + Real.sqrt (3 * ε / (δ - ε)))))
  let energy := fun y => riemannianEDist I x y * (∫⁻ t in Icc (0 : ℝ) 1,
    let z := minJoin g hEnorm x y t
    ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
      Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
      Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
      Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z))))
  let c := ‖g.inner x (gradFun g f x) (gradFun g h x)‖ₑ
  have hbound : c ≤ ENNReal.ofReal (L * B) := by
    have hgf := hfg x hx 0 ⟨le_rfl, zero_le_one⟩
    have hgh := hhg x hx 0 ⟨le_rfl, zero_le_one⟩
    dsimp only at hgf hgh
    rw [minJoin_zero] at hgf hgh
    have hroot : Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L :=
      (Real.sqrt_le_left (zero_le_one.trans hL)).mpr hgf
    dsimp only [c]
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((abs_inner_le_sqrt_mul_sqrt g x _ _).trans
      (mul_le_mul hroot hgh (Real.sqrt_nonneg _) (zero_le_one.trans hL)))
  have hpoint : ∀ᵐ y ∂μ,
      c ≤ bad.indicator (fun _ => ENNReal.ofReal (L * B)) y + err + energy y := by
    filter_upwards [hS] with y hy
    by_cases hb : y ∈ bad
    · rw [indicator_of_mem hb]
      exact hbound.trans (le_self_add.trans le_self_add)
    · rw [indicator_of_notMem hb, zero_add]
      exact enorm_inner_gradFun_le_of_product_approximation g hEnorm hU hf hh x y
        (hpath y hy) hL hB (hfg y hy) (hhg y hy) F V C hV hε hεδ hD
        (hdist y hy) (hfc x hx) (hfc y hy) (hhc x hx) (hhc y hy) (htrans y hy) (by
          have H : δ < |(F y).fst - (F x).fst| := lt_of_not_ge hb
          simpa only [abs_sub_comm (F y).fst (F x).fst] using H.le)
  calc
    c = ∫⁻ _y : M, c ∂μ := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ y, bad.indicator (fun _ => ENNReal.ofReal (L * B)) y + err + energy y ∂μ :=
      lintegral_mono_ae hpoint
    _ = ENNReal.ofReal (L * B) * μ bad + err + ∫⁻ y, energy y ∂μ := by
      rw [lintegral_add_left
        (f := fun y => bad.indicator (fun _ => ENNReal.ofReal (L * B)) y + err)
        (g := energy) ((measurable_const.indicator hbad).add measurable_const),
        lintegral_add_left (f := bad.indicator (fun _ => ENNReal.ofReal (L * B)))
          (g := fun _ => err) (measurable_const.indicator hbad), lintegral_indicator hbad,
        lintegral_const, lintegral_const, Measure.restrict_apply_univ, measure_univ, mul_one]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul' le_rfl hstrip) le_rfl) le_rfl
end DifferentialGeometry
