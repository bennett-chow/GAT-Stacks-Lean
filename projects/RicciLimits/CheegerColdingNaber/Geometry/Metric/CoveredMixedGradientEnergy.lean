/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.LocalizedMixedGradient
import CheegerColdingNaber.Geometry.Metric.HessianContraction
import CheegerColdingNaber.MeasureTheory.FiniteOverlap

/-! Actual finite-cover mixed-gradient bounds with normalized Hessian L² control.
Source: CN15 published (3.113)--(3.116), retaining overlap and relative volume. -/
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

open Classical in
/-- Actual local source estimates on a finite cover imply a global mixed-gradient
bound with relative volume and normalized Hessian L² control on a compact buffer. -/
theorem lintegral_cond_inner_gradFun_le_of_cover_and_hessian_L2
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R : ℝ} (hq : 0 ≤ q)
    {f h : M → ℝ} {U K T W : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {ι : Type*} (s : Finset ι) (A V : ι → Set M)
    (hcover : T ⊆ ⋃ i ∈ s, A i)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hV : ∀ i ∈ s, MeasurableSet (V i))
    (hVK : ∀ i ∈ s, V i ⊆ K)
    (hA0 : ∀ i ∈ s, riemannianVolumeMeasure I M g (A i) ≠ 0)
    (hAfin : ∀ i ∈ s, riemannianVolumeMeasure I M g (A i) ≠ ⊤)
    (hT0 : riemannianVolumeMeasure I M g T ≠ 0)
    (hTfin : riemannianVolumeMeasure I M g T ≠ ⊤)
    (hcross : ∀ i ∈ s, ∀ x ∈ A i, ∀ y ∈ A i,
      riemannianEDist I x y < ENNReal.ofReal R)
    (hballs : ∀ i ∈ s, ∀ x ∈ A i,
      {y : M | riemannianEDist I x y < ENNReal.ofReal R} ⊆ W)
    (hRic : ricciBoundedBelowOn g W
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hpath : ∀ i ∈ s, ∀ x ∈ A i, ∀ y ∈ A i, ∀ t ∈ Icc (0 : ℝ) 1,
      minJoin g hEnorm x y t ∈ V i)
    {L B : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hfg : ∀ z ∈ U, g.inner z (gradFun g f z) (gradFun g f z) ≤ L ^ 2)
    (hhg : ∀ z ∈ U, Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) ≤ B)
    {Y : Type*} [PseudoMetricSpace Y] (F : M → WithLp 2 (ℝ × Y))
    (hF : Measurable (fun y => (F y).fst)) (v : Y → ℝ)
    (C : ℝ≥0) (hv : LipschitzWith C v) {ε δ D : ℝ}
    (hε : 0 ≤ ε) (hεδ : ε < δ) (hD : 0 ≤ D)
    (hdist : ∀ i ∈ s, ∀ x ∈ A i, ∀ y ∈ A i, |dist x y - dist (F x) (F y)| ≤ ε)
    (hfc : ∀ i ∈ s, ∀ y ∈ A i, |f y - (F y).fst| ≤ ε)
    (hhc : ∀ i ∈ s, ∀ y ∈ A i, |h y - v (F y).snd| ≤ ε)
    (htrans : ∀ i ∈ s, ∀ x ∈ A i, ∀ y ∈ A i, dist (F x).snd (F y).snd ≤ D)
    {α : ℝ≥0∞} (hstrip : ∀ i ∈ s, ∀ x ∈ A i,
      (riemannianVolumeMeasure I M g)[|A i] {y | |(F y).fst - (F x).fst| ≤ δ} ≤ α)
    {N Dvol : ℝ≥0∞}
    (hover : ∀ x, ((s.filter (fun i => x ∈ V i)).card : ℝ≥0∞) ≤ N)
    (hmass : riemannianVolumeMeasure I M g K ≤ Dvol * riemannianVolumeMeasure I M g T)
    {εf εh : ℝ} (hεf : 0 ≤ εf) (hεh : 0 ≤ εh)
    (hEf : (∫ z, normSq0S g z 2 (hessTensorAt g f z)
      ∂(riemannianVolumeMeasure I M g)[|K]) ≤ εf ^ 2)
    (hEh : (∫ z, normSq0S g z 2 (hessTensorAt g h z)
      ∂(riemannianVolumeMeasure I M g)[|K]) ≤ εh ^ 2) :
    (∫⁻ x, ‖g.inner x (gradFun g f x) (gradFun g h x)‖ₑ
      ∂(riemannianVolumeMeasure I M g)[|T]) ≤
      (ENNReal.ofReal (L * B) * α +
        ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε) +
          B * (Real.sqrt (L ^ 2 - 1) + Real.sqrt 2 *
            (D / δ + Real.sqrt (3 * ε / (δ - ε)))))) * N * Dvol +
      2 * ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
        N * Dvol * ENNReal.ofReal (B * εf + L * εh) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let φ := fun x => ‖g.inner x (gradFun g f x) (gradFun g h x)‖ₑ
  let H := fun z => ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
    Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
    Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
    Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z)))
  let e := U.indicator H
  let err := ENNReal.ofReal (L * B) * α +
    ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε) +
      B * (Real.sqrt (L ^ 2 - 1) + Real.sqrt 2 * (D / δ + Real.sqrt (3 * ε / (δ - ε)))))
  let c := 2 * ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R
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
  have hAV (i : ι) (hi : i ∈ s) : A i ⊆ V i := by
    intro x hx
    simpa only [minJoin_zero] using hpath i hi x hx x hx 0 (by simp)
  have hTK : T ⊆ K := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcover hx)
    exact hVK i hi (hAV i hi hx)
  have hlocal (i : ι) (hi : i ∈ s) :
      (∫⁻ x in A i, φ x ∂μ) ≤ err * μ (A i) + c * ∫⁻ z in V i, e z ∂μ := by
    have hb := lintegral_cond_inner_gradFun_le_strip_error_add_localized_hessian g hEnorm hn hq
      hU hf hh (hA i hi) (hV i hi) ((hVK i hi).trans hKU) (hA0 i hi) (hAfin i hi)
      (hcross i hi) (hballs i hi) hRic (hpath i hi) hL hB hfg hhg
      F hF v C hv hε hεδ hD (hdist i hi) (hfc i hi) (hhc i hi) (htrans i hi) (hstrip i hi)
    change (∫⁻ x, φ x ∂μ[|A i]) ≤ err + c * (μ (A i))⁻¹ * ∫⁻ z in V i, H z ∂μ at hb
    have hiH : (∫⁻ z in V i, H z ∂μ) = ∫⁻ z in V i, e z ∂μ := by
      apply setLIntegral_congr_fun (hV i hi)
      intro z hz
      exact (indicator_of_mem (hKU (hVK i hi hz)) H).symm
    rw [hiH] at hb
    calc
      _ = μ (A i) * ∫⁻ x, φ x ∂μ[|A i] := by
        simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
        rw [← mul_assoc, ENNReal.mul_inv_cancel (hA0 i hi) (hAfin i hi), one_mul]
      _ ≤ μ (A i) * (err + c * (μ (A i))⁻¹ * ∫⁻ z in V i, e z ∂μ) :=
        mul_le_mul' le_rfl hb
      _ = _ := by
        rw [mul_add, mul_comm (μ (A i)) err]
        congr 1
        calc
          _ = c * (μ (A i) * (μ (A i))⁻¹) * ∫⁻ z in V i, e z ∂μ := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel (hA0 i hi) (hAfin i hi), mul_one]
  have hg := setLIntegral_le_of_local_estimates_and_bounded_overlap μ s A V hV hcover
    hAV hVK φ e he hover hlocal
  have hKH : (∫⁻ z in K, e z ∂μ) = ∫⁻ z in K, H z ∂μ := by
    apply setLIntegral_congr_fun hK.measurableSet
    intro z hz
    exact indicator_of_mem (hKU hz) H
  rw [hKH] at hg
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have henergy := inv_mass_mul_lintegral_hessian_contraction_le_of_energy g (μ := μ)
    hU hK hKU (Subset.rfl) hK.measurableSet hTK hT0 hTfin hmass hf hh hL0 hB hεf hεh
    (fun z hz => (Real.sqrt_le_iff).mpr ⟨hL0, hfg z (hKU hz)⟩)
    (fun z hz => hhg z (hKU hz)) hEf hEh
  have hratio : (μ T)⁻¹ * μ K ≤ Dvol := by
    calc
      _ ≤ (μ T)⁻¹ * (Dvol * μ T) := mul_le_mul' le_rfl hmass
      _ = Dvol := by rw [mul_left_comm, ENNReal.inv_mul_cancel hT0 hTfin, mul_one]
  change (∫⁻ x, φ x ∂μ[|T]) ≤ err * N * Dvol + c * N * Dvol * _
  calc
    _ = (μ T)⁻¹ * ∫⁻ x in T, φ x ∂μ := by
      simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    _ ≤ (μ T)⁻¹ * (err * N * μ K + c * N * ∫⁻ z in K, H z ∂μ) :=
      mul_le_mul' le_rfl hg
    _ = err * N * ((μ T)⁻¹ * μ K) + c * N * ((μ T)⁻¹ * ∫⁻ z in K, H z ∂μ) := by
      rw [mul_add]
      congr 1 <;> ac_rfl
    _ ≤ err * N * Dvol + c * N * (Dvol * ENNReal.ofReal (B * εf + L * εh)) :=
      add_le_add (mul_le_mul' le_rfl hratio) (mul_le_mul' le_rfl henergy)
    _ = _ := by rw [mul_assoc (c * N)]
end DifferentialGeometry
