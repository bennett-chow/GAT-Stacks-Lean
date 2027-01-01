/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.LocalizedMixedGradient
import CheegerColdingNaber.Geometry.Metric.HessianContraction

/-! Local actual mixed-gradient bounds with genuine Hessian L² control.
Source: CN15 published (3.112)--(3.113), using only relative volume. -/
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

/-- The local actual mixed-gradient bound with relative enlarged-region volume
and genuine normalized Hessian L² energies. -/
theorem lintegral_cond_inner_gradFun_le_strip_error_add_hessian_L2
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R : ℝ} (hq : 0 ≤ q)
    {f h : M → ℝ} {U K S V W : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hVK : V ⊆ K)
    (hS : MeasurableSet S) (hV : MeasurableSet V)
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
      (riemannianVolumeMeasure I M g)[|S] {y | |(F y).fst - (F x).fst| ≤ δ} ≤ α)
    {Dvol : ℝ≥0∞} (hmass : riemannianVolumeMeasure I M g V ≤
      Dvol * riemannianVolumeMeasure I M g S)
    {εf εh : ℝ} (hεf : 0 ≤ εf) (hεh : 0 ≤ εh)
    (hEf : (∫ z, normSq0S g z 2 (hessTensorAt g f z)
      ∂(riemannianVolumeMeasure I M g)[|V]) ≤ εf ^ 2)
    (hEh : (∫ z, normSq0S g z 2 (hessTensorAt g h z)
      ∂(riemannianVolumeMeasure I M g)[|V]) ≤ εh ^ 2) :
    (∫⁻ x, ‖g.inner x (gradFun g f x) (gradFun g h x)‖ₑ
      ∂(riemannianVolumeMeasure I M g)[|S]) ≤ ENNReal.ofReal (L * B) * α +
      ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε) +
        B * (Real.sqrt (L ^ 2 - 1) + Real.sqrt 2 *
          (D / δ + Real.sqrt (3 * ε / (δ - ε))))) +
      2 * ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
        Dvol * ENNReal.ofReal (B * εf + L * εh) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hVU : V ⊆ U := hVK.trans hKU
  have hSV : S ⊆ V := by
    intro x hx
    simpa only [minJoin_zero] using hpath x hx x hx 0 (by simp)
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have he := inv_mass_mul_lintegral_hessian_contraction_le_of_energy g (μ := μ)
    hU hK hKU hVK hV hSV hS0 hSfin hmass hf hh hL0 hB hεf hεh
    (fun z hz => (Real.sqrt_le_iff).mpr ⟨hL0, hfg z (hVU hz)⟩)
    (fun z hz => hhg z (hVU hz)) hEf hEh
  have hb := lintegral_cond_inner_gradFun_le_strip_error_add_localized_hessian g hEnorm hn hq
    hU hf hh hS hV hVU hS0 hSfin hcross hballs hRic hpath hL hB hfg hhg
    F hF v C hv hε hεδ hD hdist hfc hhc htrans hstrip
  apply hb.trans
  apply add_le_add le_rfl
  have hs := mul_le_mul' (show
    2 * ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R ≤
    2 * ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R from le_rfl) he
  simpa only [mul_assoc, μ] using hs
end DifferentialGeometry
