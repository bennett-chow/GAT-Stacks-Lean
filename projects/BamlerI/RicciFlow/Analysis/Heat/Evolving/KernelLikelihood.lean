/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AveragedHarnack
import RicciFlow.Analysis.Heat.Evolving.KernelRelativeEntropy
import RicciFlow.MeasureTheory.Information.LikelihoodHolder
/-!
# Actual kernel likelihood moments and Borel comparison

EntropyRevision iteration136 prop:kernel-likelihood-moments. The ratio uses
the same supplied K and one reference slice. All real q>1, arbitrary
nonnegative Borel tests, and the terminal Dirac coefficient are retained.
Kernel existence and pseudolocality remain separate.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Likelihood of the earlier pole's kernel measure against the terminal pole's measure. -/
def kernelLikelihoodRatio (K : KernelFunction M) (s t b : ℝ) (x z : M) (y : M) : ℝ :=
  K z t y s / K x b y s
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb
omit [I.Boundaryless] [ConnectedSpace M] in
/-- The actual ratio is smooth and strictly positive on the reference slice. -/
theorem kernelLikelihoodRatio_regular (x z : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelLikelihoodRatio K s t b x z) ∧
      ∀ y, 0 < kernelLikelihoodRatio K s t b x z y := by
  have hnum : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K z t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp (contMDiff_const.prodMk contMDiff_id)
  have hden : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => K x b y s) :=
    (hK.smooth.contMDiff_spatial has (hst.trans_le htb) le_rfl).comp
      (contMDiff_const.prodMk contMDiff_id)
  exact ⟨hnum.div₀ hden (fun y => (hK.positive s b has (hst.trans_le htb) le_rfl x y).ne'),
    fun y => div_pos (hK.positive s t has hst htb z y)
      (hK.positive s b has (hst.trans_le htb) le_rfl x y)⟩

omit [I.Boundaryless] [ConnectedSpace M] in
/-- Genuine change of measure for the two actual kernel columns at the same reference slice. -/
theorem conjugateKernelMeasure_change_likelihood (x z : M) :
    conjugateKernelMeasure g K t z s = (conjugateKernelMeasure g K b x s).withDensity
      (fun y => ENNReal.ofReal (kernelLikelihoodRatio K s t b x z y)) := by
  simp only [conjugateKernelMeasure,ite_eq_right hst.ne,
    ite_eq_right (hst.trans_le htb).ne,kernelLikelihoodRatio]
  exact withDensity_change_density_of_positive (sliceVolume g s) _ _
    ((hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id))
    ((hK.smooth.contMDiff_spatial has (hst.trans_le htb) le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id))
    (fun y => hK.positive s b has (hst.trans_le htb) le_rfl x y)

omit [I.Boundaryless] [ConnectedSpace M] in
/-- The actual likelihood has mean one under the terminal-pole reference measure. -/
theorem kernelLikelihoodRatio_integral_one (x z : M) :
    (∫ y, kernelLikelihoodRatio K s t b x z y ∂conjugateKernelMeasure g K b x s) = 1 := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb z
  have hr := kernelLikelihoodRatio_regular hK has hst htb x z
  let : IsProbabilityMeasure ((conjugateKernelMeasure g K b x s).withDensity
      (fun y => ENNReal.ofReal (kernelLikelihoodRatio K s t b x z y))) := by
    rw [← conjugateKernelMeasure_change_likelihood hK has hst htb x z]
    infer_instance
  exact integral_density_eq_one hr.1.continuous.measurable.aemeasurable
    (ae_of_all _ (fun y => (hr.2 y).le))

/-- All real moments of the genuine likelihood have the sharp averaged geometric cost. -/
theorem kernelLikelihoodRatio_moment_bound
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    {q : ℝ} (hq : 1 < q) (x z : M) :
    (∫ y, (kernelLikelihoodRatio K s t b x z y) ^ q ∂conjugateKernelMeasure g K b x s) ≤
      Real.exp (((∫ w, (riemannianEDistOf (g t) z w).toReal ^ 2
        ∂conjugateKernelMeasure g K b x t)/(4 * (t-s))) * q * (q-1)) := by
  let μ := conjugateKernelMeasure g K b x s
  let ν := conjugateKernelMeasure g K t z s
  let ρ := kernelLikelihoodRatio K s t b x z
  let A := (∫ w, (riemannianEDistOf (g t) z w).toReal ^ 2
    ∂conjugateKernelMeasure g K b x t)/(4 * (t-s))
  let p := q/(q-1)
  let Iq := ∫ y, (ρ y) ^ q ∂μ
  let := hK.isProbabilityMeasure_conjugate has (hst.trans_le htb).le le_rfl x
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hr := kernelLikelihoodRatio_regular hK has hst htb x z
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hp : 1 < p := by dsimp [p]; exact (lt_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith)
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (ρ y) ^ (q-1)) :=
    (contMDiff_rpow_parameter ρ hr.1 hr.2).comp (contMDiff_const.prodMk contMDiff_id)
  have hi : 0 < Iq := by
    apply (integral_pos_iff_support_of_nonneg (fun y => (Real.rpow_pos_of_pos (hr.2 y) q).le)
      ((hr.1.continuous.rpow_const (fun y => Or.inl (hr.2 y).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mpr
    have hs : Function.support (fun y => (ρ y) ^ q) = univ := by
      ext y
      change (ρ y) ^ q ≠ 0 ↔ True
      exact iff_true_intro (Real.rpow_pos_of_pos (hr.2 y) q).ne'
    change 0 < μ (Function.support (fun y => (ρ y) ^ q))
    rw [hs, measure_univ]
    exact zero_lt_one
  have hchange : (∫ y, (ρ y) ^ (q-1) ∂ν) = Iq := by
    rw [show ν = μ.withDensity (fun y => ENNReal.ofReal (ρ y)) from
      conjugateKernelMeasure_change_likelihood hK has hst htb x z,
      integral_withDensity_ofReal hr.1.continuous.measurable.aemeasurable
        (ae_of_all _ (fun y => (hr.2 y).le))]
    apply integral_congr_ae
    filter_upwards with y
    calc
      ρ y * (ρ y) ^ (q-1) = (ρ y) ^ (1 : ℝ) * (ρ y) ^ (q-1) := by rw [Real.rpow_one]
      _ = (ρ y) ^ (1+(q-1)) := (Real.rpow_add (hr.2 y) _ _).symm
      _ = (ρ y) ^ q := by congr 1; ring
  have hpow : (fun y => ((ρ y) ^ (q-1)) ^ p) = (fun y => (ρ y) ^ q) := by
    funext y
    rw [← Real.rpow_mul (hr.2 y).le]
    congr 1
    dsimp [p]
    field_simp [hq1]
  have hh := kernelEvolution_averaged_power_harnack hK hg has hst htb
    (fun y => (ρ y) ^ (q-1)) hφ (fun y => (Real.rpow_pos_of_pos (hr.2 y) _).le) hSR hp x z
  rw [hpow,hK.kernelEvolution_eq_integral has hst.le htb,
    hK.kernelEvolution_eq_integral has (hst.trans_le htb).le le_rfl] at hh
  change (∫ y, (ρ y) ^ (q-1) ∂ν) ≤ _ at hh
  rw [hchange] at hh
  have he : (∫ w, (riemannianEDistOf (g t) z w).toReal ^ 2
      ∂conjugateKernelMeasure g K b x t)/(4 * (t-s) * (p-1)) = A/(p-1) := by
    dsimp [A]
    field_simp
  rw [he] at hh
  have hl := Real.log_le_log hi hh
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hi _).ne',
    Real.log_exp,Real.log_rpow hi] at hl
  have hc : A/(p-1) = A * (q-1) := by
    dsimp [p]
    field_simp [hq1]
    ring
  have hcoeff : q * (1/p) = q-1 := by dsimp [p]; field_simp [hq0.ne']
  rw [hc] at hl
  have hhq := mul_le_mul_of_nonneg_left hl hq0.le
  rw [mul_add,← mul_assoc q (1/p),hcoeff] at hhq
  have hlog : Real.log Iq ≤ A * q * (q-1) := by nlinarith
  have hout := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hi] at hout
  exact hout
end RicciFlow.Analysis.Heat.Evolving

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb
variable (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
include hg hSR
/-- Extended comparison for arbitrary nonnegative measurable tests and actual kernel measures. -/
theorem conjugateKernelMeasure_lintegral_power_comparison {p : ℝ} (hp : 1 < p)
    (x z : M) {f : M → ENNReal} (hf : Measurable f) :
    (∫⁻ y, f y ∂conjugateKernelMeasure g K t z s) ≤
      ENNReal.ofReal (Real.exp
        (((∫ w, (riemannianEDistOf (g t) z w).toReal ^ 2
          ∂conjugateKernelMeasure g K b x t)/(4 * (t-s)))/(p-1))) *
        (∫⁻ y, (f y) ^ p ∂conjugateKernelMeasure g K b x s) ^ (1/p) := by
  rw [conjugateKernelMeasure_change_likelihood hK has hst htb x z]
  let := hK.isProbabilityMeasure_conjugate has (hst.trans_le htb).le le_rfl x
  have hr := kernelLikelihoodRatio_regular hK has hst htb x z
  apply lintegral_withDensity_le_of_moments hr.1.continuous.measurable.aemeasurable
    (fun y => (hr.2 y).le) _ hp hf.aemeasurable
  intro q hq
  exact ⟨(hr.1.continuous.rpow_const (fun y => Or.inl (hr.2 y).ne')).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), kernelLikelihoodRatio_moment_bound hK has hst htb hg
      hSR hq x z⟩

/-- Finite reference power integral proves both ordinary integrability and sharp comparison. -/
theorem conjugateKernelMeasure_integrable_and_power_comparison {p : ℝ} (hp : 1 < p)
    (x z : M) {f : M → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hfinite : (∫⁻ y, ENNReal.ofReal ((f y) ^ p)
      ∂conjugateKernelMeasure g K b x s) < (⊤ : ENNReal)) :
    Integrable f (conjugateKernelMeasure g K t z s) ∧
      (∫ y, f y ∂conjugateKernelMeasure g K t z s) ≤
        Real.exp (((∫ w, (riemannianEDistOf (g t) z w).toReal ^ 2
          ∂conjugateKernelMeasure g K b x t)/(4 * (t-s)))/(p-1)) *
          (∫ y, (f y) ^ p ∂conjugateKernelMeasure g K b x s) ^ (1/p) := by
  rw [conjugateKernelMeasure_change_likelihood hK has hst htb x z]
  let := hK.isProbabilityMeasure_conjugate has (hst.trans_le htb).le le_rfl x
  have hr := kernelLikelihoodRatio_regular hK has hst htb x z
  apply integrable_withDensity_and_integral_le_of_moments
    hr.1.continuous.measurable.aemeasurable (fun y => (hr.2 y).le) _ hp hf hf0 hfinite
  intro q hq
  exact ⟨(hr.1.continuous.rpow_const (fun y => Or.inl (hr.2 y).ne')).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), kernelLikelihoodRatio_moment_bound hK has hst htb hg
      hSR hq x z⟩

omit hg hSR hK has hst htb [I.Boundaryless] [ConnectedSpace M] in
/-- The terminal intermediate transition is Dirac, with the pole order used by the blueprint. -/
theorem kernelLikelihood_terminal_cost (x z : M) :
    (∫ w, (riemannianEDistOf (g b) z w).toReal ^ 2
      ∂conjugateKernelMeasure g K b x b)/(4 * (b-s)) =
      (riemannianEDistOf (g b) x z).toReal ^ 2/(4 * (b-s)) := by
  simp only [conjugateKernelMeasure,ite_true,integral_dirac]
  rw [riemannianEDistOf_comm (g b) z x]
end RicciFlow.Analysis.Heat.Evolving
