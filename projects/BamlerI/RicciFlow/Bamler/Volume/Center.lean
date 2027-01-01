/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.Lower
import RicciFlow.Bamler.Entropy.PointedEnergyBounds
import RicciFlow.Bamler.Variance.Centers
/-! # Improved volume lower bound at an actual Hn-center

Bamler arXiv:2008.07093v3 Thm_lower_volume_H_center, with the improved
constant in EntropyRevision iteration136 cor:center-volume. The same explicit
kernel supplies the probability, potential and Nash entropy. Target energy is
derived from actual Ricci flow; existence and pseudolocality remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold ProbabilityTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
namespace RicciFlow.Bamler
/-- Exact mass/variance refinement at mass at least 1-1/A. -/
private theorem gaussian_entropy_lower_of_mass_variance {m V W C N A : ℝ}
    (hA : 1 < A) (hm : 1 - A⁻¹ ≤ m)
    (hW : 0 ≤ W) (hWV : W ≤ V) (hC : 0 ≤ C) :
    (1 - A⁻¹) * C * Real.exp (N - Real.sqrt (V / (A - 1))) ≤
      m * C * Real.exp (N - Real.sqrt ((1 - m) / m * W)) := by
  have hAp : 0 < A := lt_trans zero_lt_one hA
  have he : 1 - A⁻¹ = (A - 1) / A := by field_simp
  have hm0 : 0 < 1 - A⁻¹ := by rw [he]; exact div_pos (sub_pos.mpr hA) hAp
  have hmp : 0 < m := hm0.trans_le hm
  have hrat : (1 - m) / m ≤ 1 / (A - 1) := by
    apply (div_le_div_iff₀ hmp (sub_pos.mpr hA)).mpr
    have hh : A - 1 ≤ m * A := (div_le_iff₀ hAp).mp (he ▸ hm)
    nlinarith
  have hprod : (1 - m) / m * W ≤ V / (A - 1) := by
    calc
      _ ≤ (1 / (A - 1)) * V :=
        mul_le_mul hrat hWV hW (by positivity)
      _ = _ := by ring
  have hexp := Real.exp_le_exp.mpr (sub_le_sub_left (Real.sqrt_le_sqrt hprod) N)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hm hC) hexp
    (Real.exp_pos _).le (mul_nonneg hmp.le hC)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Exact Gaussian density representation for the canonical kernel potential. -/
theorem conjugateKernelMeasure_eq_gaussianPotential
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    conjugateKernelMeasure g K t x s = (riemannianVolumeMeasure I M (g s)).withDensity
      (fun y => ENNReal.ofReal ((4 * Real.pi * (t - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-kernelPotential g K s t x y))) := by
  rw [conjugateKernelMeasure_of_lt g K hst]
  have hd := density_potential (Module.finrank ℝ E) (fun y => K x t y s)
    (sub_pos.mpr hst) (hK.positive s t has hst htb x)
  rw [perelmanPotential_eq_kernelPotential hK has hst htb x] at hd
  congr 1
  funext y
  exact congrArg ENNReal.ofReal (congrFun hd y).symm

/-- The conditional entropy-volume bound for the actual kernel probability,
potential, entropy and geometric volume; no surrogate density is supplied. -/
theorem kernelPotential_volume_lower_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) {Ω : Set M} (hΩ : MeasurableSet Ω)
    (hm : 0 < (conjugateKernelMeasure g K t x s).real Ω) :
    (conjugateKernelMeasure g K t x s).real Ω *
      (4 * Real.pi * Real.exp 1 * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (pointedNashEntropy g K s t x - Real.sqrt
        ((1 - (conjugateKernelMeasure g K t x s).real Ω) /
          (conjugateKernelMeasure g K t x s).real Ω *
          variance (kernelPotential g K s t x) (conjugateKernelMeasure g K t x s))) ≤
      (riemannianVolumeMeasure I M (g s)).real Ω := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hf := kernelPotential_contMDiff hK has hst htb x
  have hlp : MemLp (kernelPotential g K s t x) 2 (conjugateKernelMeasure g K t x s) :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [pointedNashEntropy_eq_integral_potential hK has hst htb x]
  exact mass_gaussian_entropy_le_volume_real (Module.finrank ℝ E) (sub_pos.mpr hst)
    hf.continuous.measurable (conjugateKernelMeasure_eq_gaussianPotential hK has hst htb x)
    hlp hΩ hm (measure_ne_top _ _)

variable [I.Boundaryless] [PreconnectedSpace M]
/-- The blueprint's improved Hn-center volume bound with its exact Gaussian
normalization and square-root loss. Scalar curvature is bounded only at s. -/
theorem _root_.RicciFlow.Analysis.Heat.Evolving.IsHnCenter.volume_lower_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b s t A : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hflow : Ioo a t ⊆ D.regular) (hcarrier : Icc a t ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) {x z : M}
    (hz : IsHnCenter S.family.metric K x t s z) (hA : 1 < A)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) :
    (1 - A⁻¹) * (4 * Real.pi * Real.exp 1 * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (pointedNashEntropy S.family.metric K s t x -
        Real.sqrt (((Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin) / (A - 1))) ≤
      (riemannianVolumeMeasure I M (S.family.metric s)).real
        (riemannianBallOf (S.family.metric s) z
          (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - s))))) := by
  let g := S.family.metric
  let ν := conjugateKernelMeasure g K t x s
  let Ω := riemannianBallOf (g s) z (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - s))))
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  have he (r : ℝ) : riemannianBallOf (g s) z r = Metric.ball z r := by
    ext y
    change edist z y < ENNReal.ofReal r ↔ dist y z < r
    rw [edist_lt_ofReal,dist_comm]
  have hΩ : MeasurableSet Ω := by dsimp [Ω]; rw [he]; exact measurableSet_ball
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hm := hz.one_sub_inv_le_ball hK has hst htb (lt_trans zero_lt_one hA)
  have hm0 : 0 < ν.real Ω := by
    have heA : 1 - A⁻¹ = (A - 1) / A := by field_simp
    have hp : 0 < 1 - A⁻¹ := by
      rw [heA]
      exact div_pos (sub_pos.mpr hA) (lt_trans zero_lt_one hA)
    exact hp.trans_le hm
  have hv := kernelPotential_variance_le S hS hK hg has hst htb hflow hcarrier hn x Rmin hR
  have hc := gaussian_entropy_lower_of_mass_variance hA hm
    (variance_nonneg _ _) hv
    (show 0 ≤ (4 * Real.pi * Real.exp 1 * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) by
      positivity) (N := pointedNashEntropy g K s t x)
  exact hc.trans (kernelPotential_volume_lower_bound hK has hst htb x hΩ hm0)
/-- The radius sqrt(2 Hn tau) specialization has the exact square-root loss
sqrt(n-2 tau Rmin) and the explicit one-half mass factor. -/
theorem _root_.RicciFlow.Analysis.Heat.Evolving.IsHnCenter.volume_lower_bound_two
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hflow : Ioo a t ⊆ D.regular) (hcarrier : Icc a t ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) {x z : M}
    (hz : IsHnCenter S.family.metric K x t s z)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) :
    (1 / 2 : ℝ) *
      (4 * Real.pi * Real.exp 1 * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (pointedNashEntropy S.family.metric K s t x -
        Real.sqrt ((Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin)) ≤
      (riemannianVolumeMeasure I M (S.family.metric s)).real
        (riemannianBallOf (S.family.metric s) z
          (Real.sqrt (2 * (Hn (Module.finrank ℝ E) * (t - s))))) := by
  have h := IsHnCenter.volume_lower_bound S hS hK hg has hst htb hflow hcarrier hn hz
    (show (1 : ℝ) < 2 by norm_num) Rmin hR
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num,div_one,
    show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at h
  exact h

end RicciFlow.Bamler
