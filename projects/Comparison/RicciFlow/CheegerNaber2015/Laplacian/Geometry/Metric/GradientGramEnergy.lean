/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientIntegrability
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ConditionalProbability


/-! Averaged gradient-Gram bounds from invariant Hessian energy.
Source: CN15 published Section 3.2, the analytic input preceding (3.57). -/
noncomputable section
open MeasureTheory ProbabilityTheory

private theorem mean_sqrt_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Integrable (fun x => Real.sqrt (f x)) μ ∧
      (∫ x, Real.sqrt (f x) ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) := by
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (f x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hsquare : (fun x => Real.sqrt (f x) ^ 2) =ᵐ[μ] f :=
    hf0.mono fun x hx => Real.sq_sqrt hx
  have hsqint : Integrable (fun x => Real.sqrt (f x) ^ 2) μ := hf.congr hsquare.symm
  have hmem := (memLp_two_iff_integrable_sq hmeas).mpr hsqint
  refine ⟨hmem.integrable (by norm_num), ?_⟩
  have hv := variance_nonneg (fun x => Real.sqrt (f x)) μ
  rw [variance_eq_sub hmem] at hv
  change 0 ≤ (∫ x, Real.sqrt (f x) ^ 2 ∂μ) - (∫ x, Real.sqrt (f x) ∂μ) ^ 2 at hv
  rw [integral_congr_ae hsquare] at hv
  have hi0 : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae hf0
  have hroot := Real.sq_sqrt hi0
  have hleft : 0 ≤ ∫ x, Real.sqrt (f x) ∂μ := integral_nonneg (fun x => Real.sqrt_nonneg _)
  nlinarith [Real.sqrt_nonneg (∫ x, f x ∂μ)]

namespace DifferentialGeometry
open Bundle Manifold Set Filter Finset
open Geometry.Operator Geometry.Connection Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ]
open scoped ProbabilityTheory

/-- Small normalized Hessian energies and bounded actual gradients control the
normalized L¹ gradient of a Gram entry, with local smoothness supplying integrability. -/
theorem integral_cond_gradient_pairing_le_of_hessian_energy
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U K S : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hSK : S ⊆ K)
    (hS : MeasurableSet S) (hS0 : μ S ≠ 0)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {L ε : ℝ} (hε : 0 ≤ ε)
    (hLf : ∀ x ∈ S, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L)
    (hLh : ∀ x ∈ S, Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ L)
    (hEf : (∫ x, normSq0S g x 2 (hessTensorAt g f x) ∂μ[|S]) ≤ ε ^ 2)
    (hEh : (∫ x, normSq0S g x 2 (hessTensorAt g h x) ∂μ[|S]) ≤ ε ^ 2) :
    let φ := fun y => g.inner y (gradFun g f y) (gradFun g h y)
    (∫ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ∂μ[|S]) ≤ 2 * L * ε := by
  have hSfin : μ S ≠ ⊤ := (measure_mono hSK).trans_lt hK.measure_lt_top |>.ne
  let : IsProbabilityMeasure μ[|S] := cond_isProbabilityMeasure_of_finite hS0 hSfin
  have hL0 : 0 ≤ L := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hS0
    exact (Real.sqrt_nonneg _).trans (hLf x hx)
  have hint {F : M → ℝ} (hF : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F U) :
      Integrable (fun x => normSq0S g x 2 (hessTensorAt g F x)) μ[|S] := by
    have hi := integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hSK hF (μ := μ)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  have hcf := mean_sqrt_bound (hint hf)
    (Filter.Eventually.of_forall fun x => normSq0S_nonneg g x 2 _)
  have hch := mean_sqrt_bound (hint hh)
    (Filter.Eventually.of_forall fun x => normSq0S_nonneg g x 2 _)
  have hfmean : (∫ x, Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) ∂μ[|S]) ≤ ε :=
    hcf.2.trans ((Real.sqrt_le_iff).mpr ⟨hε, hEf⟩)
  have hhmean : (∫ x, Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) ∂μ[|S]) ≤ ε :=
    hch.2.trans ((Real.sqrt_le_iff).mpr ⟨hε, hEh⟩)
  let φ := fun y => g.inner y (gradFun g f y) (gradFun g h y)
  have hφ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U := contMDiffOn_inner_gradFun g hU hf hh
  have hiφ : Integrable (fun x => Real.sqrt
      (g.inner x (gradFun g φ x) (gradFun g φ x))) μ[|S] := by
    have hc : ContinuousOn (fun x => Real.sqrt
        (g.inner x (gradFun g φ x) (gradFun g φ x))) K := by
      intro x hx
      have hp : ContMDiffAt I 𝓘(ℝ, ℝ) 1 φ x :=
        (hφ.contMDiffAt (hU.mem_nhds (hKU hx))).of_le (by simp)
      exact (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_inner_gradFun g hp hp)).continuousWithinAt
    have hi := (hc.integrableOn_compact hK (μ := μ)).mono_set hSK
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  calc
    _ ≤ ∫ x, L * (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) +
        Real.sqrt (normSq0S g x 2 (hessTensorAt g h x))) ∂μ[|S] := by
      apply integral_mono_ae hiφ ((hcf.1.add hch.1).const_mul L)
      filter_upwards [ae_cond_mem hS] with x hx
      apply (sqrt_inner_gradFun_pairing_le_of_contMDiffOn g hU (hKU (hSK hx)) hf hh).trans
      calc
        _ ≤ Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) * L +
            Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) * L :=
          add_le_add (mul_le_mul_of_nonneg_left (hLh x hx) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (hLf x hx) (Real.sqrt_nonneg _))
        _ = _ := by simp only [Pi.add_apply]; ring
    _ = L * ((∫ x, Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) ∂μ[|S]) +
        (∫ x, Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) ∂μ[|S])) := by
      rw [integral_const_mul, integral_add hcf.1 hch.1]
    _ ≤ L * (ε + ε) := mul_le_mul_of_nonneg_left (add_le_add hfmean hhmean) hL0
    _ = _ := by ring
/-- The normalized squared gradient of an actual Gram entry is controlled by
the two Hessian energies. No positivity or nonzero-mass hypothesis is needed. -/
theorem integral_cond_gradient_pairing_sq_le_of_hessian_energy
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U K S : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hSK : S ⊆ K)
    (hS : MeasurableSet S)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    {L ε : ℝ}
    (hLf : ∀ x ∈ S, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L)
    (hLh : ∀ x ∈ S, Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ L)
    (hEf : (∫ x, normSq0S g x 2 (hessTensorAt g f x) ∂μ[|S]) ≤ ε ^ 2)
    (hEh : (∫ x, normSq0S g x 2 (hessTensorAt g h x) ∂μ[|S]) ≤ ε ^ 2) :
    let φ := fun y => g.inner y (gradFun g f y) (gradFun g h y)
    (∫ x, g.inner x (gradFun g φ x) (gradFun g φ x) ∂μ[|S]) ≤ 4 * L ^ 2 * ε ^ 2 := by
  have hint {F : M → ℝ} (hF : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F U) :
      Integrable (fun x => normSq0S g x 2 (hessTensorAt g F x)) μ[|S] := by
    have hi := integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hSK hF (μ := μ)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  let φ := fun y => g.inner y (gradFun g f y) (gradFun g h y)
  have hφ : ContMDiffOn I 𝓘(ℝ, ℝ) 1 φ U :=
    (contMDiffOn_inner_gradFun g hU hf hh).of_le (by simp)
  have hiφ : Integrable (fun x => g.inner x (gradFun g φ x) (gradFun g φ x)) μ[|S] := by
    have hi := integrableOn_inner_gradFun_of_contMDiffOn g hU hK hKU hSK hφ hφ (μ := μ)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  have hpoint (x : M) (hx : x ∈ S) :
      g.inner x (gradFun g φ x) (gradFun g φ x) ≤
        2 * L ^ 2 * (normSq0S g x 2 (hessTensorAt g f x) +
          normSq0S g x 2 (hessTensorAt g h x)) := by
    have hp := sqrt_inner_gradFun_pairing_le_of_contMDiffOn g hU (hKU (hSK hx)) hf hh
    have hb : Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤
        L * (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) +
          Real.sqrt (normSq0S g x 2 (hessTensorAt g h x))) := by
      apply hp.trans
      calc
        _ ≤ Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) * L +
            Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) * L :=
          add_le_add (mul_le_mul_of_nonneg_left (hLh x hx) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (hLf x hx) (Real.sqrt_nonneg _))
        _ = _ := by ring
    have hs := mul_self_le_mul_self (Real.sqrt_nonneg _) hb
    have hfroot := Real.sq_sqrt (normSq0S_nonneg g x 2 (hessTensorAt g f x))
    have hhroot := Real.sq_sqrt (normSq0S_nonneg g x 2 (hessTensorAt g h x))
    have hφroot := Real.sq_sqrt (metric_inner_self_nonneg g x (gradFun g φ x))
    have hsum : (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) +
        Real.sqrt (normSq0S g x 2 (hessTensorAt g h x))) ^ 2 ≤
        2 * (normSq0S g x 2 (hessTensorAt g f x) +
          normSq0S g x 2 (hessTensorAt g h x)) := by
      nlinarith [sq_nonneg (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) -
        Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)))]
    have hscaled := mul_le_mul_of_nonneg_left hsum (sq_nonneg L)
    nlinarith
  calc
    _ ≤ ∫ x, 2 * L ^ 2 * (normSq0S g x 2 (hessTensorAt g f x) +
        normSq0S g x 2 (hessTensorAt g h x)) ∂μ[|S] := by
      apply integral_mono_ae hiφ (((hint hf).add (hint hh)).const_mul (2 * L ^ 2))
      exact (ae_cond_mem hS).mono fun x hx => hpoint x hx
    _ = 2 * L ^ 2 * ((∫ x, normSq0S g x 2 (hessTensorAt g f x) ∂μ[|S]) +
        (∫ x, normSq0S g x 2 (hessTensorAt g h x) ∂μ[|S])) := by
      rw [integral_const_mul, integral_add (hint hf) (hint hh)]
    _ ≤ 2 * L ^ 2 * (ε ^ 2 + ε ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hEf hEh) (by positivity)
    _ = _ := by ring
end DifferentialGeometry
