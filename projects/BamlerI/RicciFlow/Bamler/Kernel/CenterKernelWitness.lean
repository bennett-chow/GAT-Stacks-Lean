/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedEnergyBounds
import RicciFlow.Bamler.Variance.Centers
import Mathlib.MeasureTheory.Integral.Average

/-!
# An entropy-normalized kernel witness in an actual center ball

The actual potential variance and the positive mass of an `Hn`-center ball
produce a point at which the same kernel has an explicit lower bound.
The first-moment method selects the point in the open ball; no minimum
attainment or closed-ball replacement is required.

This is the witness used in the proof of `Lem_Gaussian_estimate`,
Bamler I, arXiv:2008.07093v3, lines 1573–1576. The source uses `A = 2`;
the theorem retains every `A > 1` and the original entropy reference.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every actual `Hn`-center ball with mass parameter `A > 1` contains a
point with the displayed entropy-normalized lower kernel value. The
variance, mass and potential normalization are produced from the same
kernel and actual Ricci flow; scalar curvature is bounded only at `s`. -/
theorem IsHnCenter.exists_kernel_ge
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t A : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hflow : Ioo a t ⊆ D.regular) (hcarrier : Icc a t ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) {x z : M}
    (hz : IsHnCenter S.family.metric K x t s z) (hA : 1 < A)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) :
    ∃ y ∈ riemannianBallOf (S.family.metric s) z
        (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - s)))),
      (4 * Real.pi * (t - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x -
          (Module.finrank ℝ E : ℝ) / 2 -
          Real.sqrt (((Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin) *
            A / (A - 1))) ≤ K x t y s := by
  let ν := conjugateKernelMeasure S.family.metric K t x s
  let Ω := riemannianBallOf (S.family.metric s) z
    (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - s))))
  let f := kernelPotential S.family.metric K s t x
  let F := fun y => (f y - ∫ w, f w ∂ν) ^ 2
  let V := (Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hAp : 0 < A := zero_lt_one.trans hA
  have hm : 1 - A⁻¹ ≤ ν.real Ω := hz.one_sub_inv_le_ball hK has hst htb hAp
  have heA : 1 - A⁻¹ = (A - 1) / A := by field_simp
  have hm0 : 0 < ν.real Ω :=
    (show 0 < 1 - A⁻¹ by rw [heA]; exact div_pos (sub_pos.mpr hA) hAp).trans_le hm
  have hf : Continuous f := (kernelPotential_contMDiff hK has hst htb x).continuous
  have hF : Integrable F ν :=
    ((hf.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv := kernelPotential_variance_le S hS hK hg has hst htb
    hflow hcarrier hn x Rmin hR
  rw [ProbabilityTheory.variance_eq_integral hf.aemeasurable] at hv
  change (∫ y, F y ∂ν) ≤ V at hv
  have hV : 0 ≤ V := (integral_nonneg (fun y => sq_nonneg (f y - ∫ w, f w ∂ν))).trans hv
  have hrestrict : (∫ y in Ω, F y ∂ν) ≤ V :=
    (setIntegral_le_integral hF (Filter.Eventually.of_forall
      (fun y => sq_nonneg (f y - ∫ w, f w ∂ν)))).trans hv
  have hratio : 1 / ν.real Ω ≤ A / (A - 1) := by
    apply (div_le_div_iff₀ hm0 (sub_pos.mpr hA)).mpr
    have hmA : (A - 1) / A ≤ ν.real Ω := heA ▸ hm
    have hh := (div_le_iff₀ hAp).mp hmA
    nlinarith only [hh]
  have havg : (⨍ y in Ω, F y ∂ν) ≤ V * A / (A - 1) := by
    rw [average_eq, measureReal_restrict_apply_univ, smul_eq_mul]
    calc
      _ = (∫ y in Ω, F y ∂ν) / ν.real Ω := by ring
      _ ≤ V / ν.real Ω := div_le_div_of_nonneg_right hrestrict hm0.le
      _ ≤ V * A / (A - 1) := by
        simpa only [mul_one_div, mul_div_assoc] using
          mul_le_mul_of_nonneg_left hratio hV
  obtain ⟨y, hyΩ, hy⟩ := exists_le_setAverage
    ((measureReal_ne_zero_iff (measure_ne_top ν Ω)).mp hm0.ne')
    (measure_ne_top ν Ω) hF.integrableOn
  have hsq : (f y - ∫ w, f w ∂ν) ^ 2 ≤ V * A / (A - 1) := hy.trans havg
  have hdev := Real.le_sqrt_of_sq_le hsq
  have hmean := pointedNashEntropy_eq_integral_potential hK has hst htb x
  change pointedNashEntropy S.family.metric K s t x =
    (∫ w, f w ∂ν) - (Module.finrank ℝ E : ℝ) / 2 at hmean
  have hpot : f y ≤ pointedNashEntropy S.family.metric K s t x +
      (Module.finrank ℝ E : ℝ) / 2 + Real.sqrt (V * A / (A - 1)) := by
    linarith only [hdev, hmean]
  have hd := density_potential (Module.finrank ℝ E) (fun w => K x t w s)
    (sub_pos.mpr hst) (hK.positive s t has hst htb x)
  rw [perelmanPotential_eq_kernelPotential hK has hst htb x] at hd
  refine ⟨y, hyΩ, ?_⟩
  calc
    _ ≤ (4 * Real.pi * (t - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-f y) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (prefactor_pos (Module.finrank ℝ E) (sub_pos.mpr hst)).le
      change -pointedNashEntropy S.family.metric K s t x -
        (Module.finrank ℝ E : ℝ) / 2 - Real.sqrt (V * A / (A - 1)) ≤ -f y
      linarith only [hpot]
    _ = K x t y s := congrFun hd y

end RicciFlow.Analysis.Heat.Evolving
