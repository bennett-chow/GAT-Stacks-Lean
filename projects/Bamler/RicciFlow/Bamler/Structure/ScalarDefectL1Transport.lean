/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.HeatTestTransport
import RicciFlow.Analysis.Heat.Evolving.HeatTestVariance
import RicciFlow.Analysis.Integration.SmoothL1Duality
import RicciFlow.MeasureTheory.Integral.CenteredPairing

/-! # Scalar soliton L1 control from a later square bound -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Transport, Poincare and smooth duality turn a later actual scalar
defect square bound into an earlier L1 bound, including the initial slice. -/
theorem integral_abs_scalar_defect_le_of_later_square_bound
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s t T W δ C : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hTb : T ≤ b) (has : a ≤ s) (hst : s < t) (htT : t < T) (p : M)
    (hEs : |densityWEntropy (S.base.metric s) (T - s) (fun x => K p T x s) - W| ≤ δ)
    (hEt : |densityWEntropy (S.base.metric t) (T - t) (fun x => K p T x t) - W| ≤ δ)
    (hsquare : (∫ x, (perelmanDifferentialBracket (S.base.metric t) (T - t)
      (kernelPotential S.base.metric K t T p) x - W) ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ C) :
    (∫ x, |perelmanDifferentialBracket (S.base.metric s) (T - s)
      (kernelPotential S.base.metric K s T p) x - W|
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
        3 * δ + Real.sqrt ((T - t) / (t - s)) * Real.sqrt C := by
  let v := fun r x => perelmanDifferentialBracket (S.base.metric r) (T - r)
    (kernelPotential S.base.metric K r T p) x - W
  let ν := fun r => conjugateKernelMeasure S.base.metric K T p r
  have hsT := hst.trans htT
  let : IsProbabilityMeasure (ν s) := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  let : IsProbabilityMeasure (ν t) :=
    hK.isProbabilityMeasure_conjugate (has.trans hst.le) htT.le hTb p
  have hv (r : ℝ) (har : a ≤ r) (hrT : r < T) : ContMDiff I 𝓘(ℝ) ∞ (v r) :=
    (perelmanDifferentialBracket_contMDiff (S.base.metric r) (T - r)
      (kernelPotential_contMDiff hK har hrT hTb p)).sub contMDiff_const
  have hvt := hv t (has.trans hst.le) htT
  have hi {u : M → ℝ} (hu : Continuous u) : Integrable u (ν t) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmeanv : |∫ x, v t x ∂ν t| ≤ δ := by
    have hw := (perelmanDifferentialBracket_contMDiff (S.base.metric t) (T - t)
      (kernelPotential_contMDiff hK (has.trans hst.le) htT hTb p)).continuous
    dsimp only [v]
    erw [integral_sub (hi hw) (integrable_const W), integral_const]
    simp only [probReal_univ, one_smul]
    rw [integral_kernel_perelmanDifferentialBracket hK (has.trans hst.le) htT hTb p]
    exact hEt
  have hSR (q : ℝ) (hq : q ∈ Ioo s T) (y : M) (V : TangentSpace I y) :
      -2 * ricciTensor (S.base.metric q) y V V ≤
        deriv (fun u => (S.base.metric u).inner y V V) q := by
    have hh := metricDerivAt S hS ⟨q, hflow ⟨has.trans_lt hq.1, hq.2⟩⟩ y V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric q) y (vec2 V V)) q at hh
    simpa only [SolutionOn.family_metric,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  apply RicciFlow.Analysis.Integration.integral_abs_le_of_bounded_smooth_tests (ν s)
    (hv s has hsT)
  intro φ hφ hφbound
  let h := kernelEvolution S.base.metric K s φ t
  have hh : ContMDiff I 𝓘(ℝ) ∞ h :=
    (hK.smoothInitial s ⟨has, hsT.trans_le hTb⟩ φ hφ).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨⟨hst.le, htT.le.trans hTb⟩, mem_univ x⟩)
  have hbound (x : M) : |h x| ≤ 1 :=
    kernelEvolution_abs_le_one hK has hst.le (htT.le.trans hTb) hφ.continuous hφbound x
  have hmean : |∫ x, h x ∂ν t| ≤ 1 := by
    apply abs_integral_le_integral_abs.trans
    have he := integral_mono (hi hh.continuous.abs) (integrable_const 1) hbound
    simpa using he
  have hvariance := kernelEvolution_variance_le_time_ratio hK hg has hst htT hTb
    hφ.continuous hφbound hSR p
  have hpair := abs_integral_mul_le_mean_add_sqrt_variance
    (μ := ν t) (hh.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hvt.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hmeanterm : |∫ x, h x ∂ν t| * |∫ x, v t x ∂ν t| ≤ δ := by
    exact (mul_le_mul_of_nonneg_right hmean (abs_nonneg _)).trans (by simpa using hmeanv)
  have herror := mul_le_mul (Real.sqrt_le_sqrt hvariance) (Real.sqrt_le_sqrt hsquare)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have htransport := heat_test_scalar_defect_le_later_add_entropy_error
    S hS hflow hg hK hTb ⟨has, hsT⟩ ⟨hst.le, htT⟩ p hφ
    (fun x => (abs_le.mp (hφbound x)).1) hEs hEt
  change (∫ x, φ x * v s x ∂ν s) ≤ (∫ x, h x * v t x ∂ν t) + 2 * δ at htransport
  have habs := le_abs_self (∫ x, h x * v t x ∂ν t)
  change (∫ x, φ x * v s x ∂ν s) ≤ _
  linarith only [htransport, habs, hpair, hmeanterm, herror]

end RicciFlow.Bamler.Structure
