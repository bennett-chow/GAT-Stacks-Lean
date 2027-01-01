/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.GaussianTail
import RicciFlow.Bamler.Variance.Centers
import RicciFlow.Analysis.Heat.Evolving.Concentration
import DifferentialGeometry.Geometry.Metric.Distance.Lipschitz

/-!
# Gaussian concentration around Hn-centers

The actual Riemannian distance and same conjugate kernel give the sharper
iteration136 tail, explicit epsilon bound, mean and centered MGF estimates.
The original arXiv:2008.07093v3 Thm_Gaussian_integral_bound is a corollary.
All estimates remain conditional on the specified evolving kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual distance to a center has mean at most sqrt(Hn times the time gap). -/
theorem IsHnCenter.mean_distance_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z : M} (hz : IsHnCenter g K x t s z) :
    (∫ y, (riemannianEDistOf (g s) z y).toReal ∂conjugateKernelMeasure g K t x s) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (t-s)) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let := hK.isProbabilityMeasure_conjugate has hz.1 htb x
  have hcont : Continuous (fun y => dist z y) := continuous_const.dist continuous_id
  exact (ProbabilityTheory.integral_le_sqrt_integral_sq _ hcont.aestronglyMeasurable
    ((hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans
      (Real.sqrt_le_sqrt hz.2)

variable [I.Boundaryless]
/-- The actual distance from a center satisfies the sharp centered exponential bound.
This estimate holds for every point z; the center condition is needed only for its mean. -/
theorem conjugateKernel_distance_centered_exp_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x z : M) (ℓ : ℝ) :
    (∫ y, Real.exp (ℓ * ((riemannianEDistOf (g s) z y).toReal -
        ∫ w, (riemannianEDistOf (g s) z w).toReal ∂conjugateKernelMeasure g K t x s))
      ∂conjugateKernelMeasure g K t x s) ≤ Real.exp ((t-s)*ℓ^2) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  have hd : ∀ y w, edist ((riemannianEDistOf (g s) z y).toReal)
      ((riemannianEDistOf (g s) z w).toReal) ≤ (1 : ℝ≥0∞) * riemannianEDistOf (g s) y w := by
    intro y w
    simpa only [one_mul] using
      DifferentialGeometry.Geometry.Metric.riemannianDistance_toReal_lipschitz (g s) z y w
  simpa only [NNReal.coe_one,one_pow,mul_one] using
    conjugateKernel_centered_exp_le_of_lipschitz hK hg has hst htb hSR
      (fun y => (riemannianEDistOf (g s) z y).toReal) (L := 1) hd x ℓ

/-- Sharp Gaussian concentration around the actual Hn-center. -/
theorem IsHnCenter.gaussian_tail
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {x z : M} (hz : IsHnCenter g K x t s z) (r : ℝ) :
    (conjugateKernelMeasure g K t x s).real (riemannianBallOf (g s) z r)ᶜ ≤
      Real.exp (-(max (r - Real.sqrt (Hn (Module.finrank ℝ E) * (t-s))) 0)^2/(4*(t-s))) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let ν := conjugateKernelMeasure g K t x s
  let D : M → ℝ := fun y => (riemannianEDistOf (g s) z y).toReal
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hDc : Continuous D := continuous_const.dist continuous_id
  have he (ℓ : ℝ) : Integrable (fun y => Real.exp (ℓ*(D y-∫ w, D w ∂ν))) ν :=
    (Real.continuous_exp.comp (continuous_const.mul
      (hDc.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh := ProbabilityTheory.real_measure_ge_le_of_centered_mgf_bound ν D he
    (sub_pos.mpr hst) (conjugateKernel_distance_centered_exp_le hK hg has hst htb hSR x z) r
  have hset : (riemannianBallOf (g s) z r)ᶜ = {y | r ≤ D y} := by
    ext y
    change ¬edist z y < ENNReal.ofReal r ↔ r ≤ dist z y
    rw [edist_lt_ofReal,not_lt]
  rw [hset]
  apply hh.trans
  apply Real.exp_le_exp.mpr
  have hm := hz.mean_distance_le hK has htb
  have hmax := max_le_max_right 0 (sub_le_sub_left hm r)
  have hs := pow_le_pow_left₀ (le_max_right _ _) hmax 2
  have hdiv := div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 4*(t-s))
  simp only [neg_div]
  exact neg_le_neg hdiv
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The sharp center tail yields the explicit unshifted epsilon estimate. -/
theorem IsHnCenter.gaussian_tail_epsilon
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {x z : M} (hz : IsHnCenter g K x t s z) (hr : 0 ≤ r) (hε : 0 < ε) :
    (conjugateKernelMeasure g K t x s).real (riemannianBallOf (g s) z r)ᶜ ≤
      Real.exp (Hn (Module.finrank ℝ E) / ε) * Real.exp (-r^2/((4+ε)*(t-s))) := by
  have ht : 0 < t-s := sub_pos.mpr hst
  have hh := (hz.gaussian_tail hK hg has hst htb hSR r).trans
    (ProbabilityTheory.gaussian_shift_exp_le hr (Real.sqrt_nonneg _) ht hε)
  have hs : (Real.sqrt (Hn (Module.finrank ℝ E) * (t-s)))^2 / (ε*(t-s)) =
      Hn (Module.finrank ℝ E) / ε := by
    rw [Real.sq_sqrt (mul_pos (Hn_pos _) ht).le]
    field_simp
  rwa [hs] at hh

/-- The original arXiv Gaussian tail follows from the sharper blueprint bound. -/
theorem IsHnCenter.gaussian_tail_arxiv
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {x z : M} (hz : IsHnCenter g K x t s z) (r : ℝ) :
    (conjugateKernelMeasure g K t x s).real (riemannianBallOf (g s) z r)ᶜ ≤
      2 * Real.exp (-(max (r - Real.sqrt (2 * Hn (Module.finrank ℝ E) * (t-s))) 0)^2/
        (8*(t-s))) := by
  have ht : 0 < t-s := sub_pos.mpr hst
  have hH := Hn_pos (Module.finrank ℝ E)
  have hroot : Real.sqrt (Hn (Module.finrank ℝ E) * (t-s)) ≤
      Real.sqrt (2 * Hn (Module.finrank ℝ E) * (t-s)) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hm := max_le_max_right 0 (sub_le_sub_left hroot r)
  have hsq := pow_le_pow_left₀ (le_max_right _ _) hm 2
  have hexp : -(max (r - Real.sqrt (Hn (Module.finrank ℝ E) * (t-s))) 0)^2/(4*(t-s)) ≤
      -(max (r - Real.sqrt (2 * Hn (Module.finrank ℝ E) * (t-s))) 0)^2/(8*(t-s)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg (max (r - Real.sqrt (Hn (Module.finrank ℝ E) * (t-s))) 0)]
  apply (hz.gaussian_tail hK hg has hst htb hSR r).trans
  apply (Real.exp_le_exp.mpr hexp).trans
  have hp := Real.exp_pos
    (-(max (r - Real.sqrt (2 * Hn (Module.finrank ℝ E) * (t-s))) 0)^2/(8*(t-s)))
  linarith
end RicciFlow.Analysis.Heat.Evolving
