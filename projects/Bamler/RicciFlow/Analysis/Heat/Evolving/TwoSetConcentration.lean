/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Concentration
import RicciFlow.Geometry.Metric.SetDistance
import RicciFlow.MeasureTheory.Information.TwoSetConcentration

/-!
# Two - set concentration for the conjugate heat - kernel measure

Conditional on the same explicit canonical kernel. Both zero - mass cases are
included, and set separation uses the actual initial Riemannian metric.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two - set concentration for the actual initial metric separation and canonical kernel.
Zero - mass sets are included. The first set need not be measurable. -/
theorem conjugateKernel_two_set_concentration
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (A B : Set M) (hB : MeasurableSet B) :
    (conjugateKernelMeasure g K t x s).real A *
      (conjugateKernelMeasure g K t x s).real B ≤
        Real.exp (-(riemannianSetDist (g s) A B)^2 / (8 * (t - s))) := by
  let ν := conjugateKernelMeasure g K t x s
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  change ν.real A * ν.real B ≤ _
  by_cases ha : ν.real A = 0
  · rw [ha, zero_mul]
    exact (Real.exp_pos _).le
  by_cases hb : ν.real B = 0
  · rw [hb,mul_zero]
    exact (Real.exp_pos _).le
  have hap : 0 < ν.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
  have hbp : 0 < ν.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hb)
  have hAn : A.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, measureReal_empty] at ha
    exact ha rfl
  let f := fun y => riemannianInfDist (g s) y A
  have hfl : ∀ y z, edist (f y) (f z) ≤ riemannianEDistOf (g s) y z :=
    riemannianInfDist_lipschitz (g s) A
  have hfc := continuous_of_riemannianEDistOf_lipschitz (g s) (L := 1)
    (by simpa using hfl)
  have hfi : Integrable f ν := hfc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hia : (∫ y in A,f y ∂ν) = 0 := setIntegral_eq_zero_of_forall_eq_zero
    (fun y hy => riemannianInfDist_zero_of_mem (g s) hy)
  have hlow : riemannianSetDist (g s) A B ≤ (∫ y in B,f y ∂ν) / ν.real B := by
    apply (le_div_iff₀ hbp).mpr
    have hi := setIntegral_mono_on (integrable_const _).integrableOn hfi.integrableOn
      hB (fun y hy => riemannianSetDist_le_infDist (g s) hAn hy)
    simpa only [integral_const, measureReal_restrict_apply_univ,smul_eq_mul,mul_comm] using hi
  have hca := conjugateKernel_conditional_mean_le hK hg has hst htb hSR f hfl x hap
  have hcb := conjugateKernel_conditional_mean_le hK hg has hst htb hSR f hfl x hbp
  change |(∫ y in A,f y ∂ν)/ν.real A - ∫ y,f y ∂ν| ≤ _ at hca
  rw [hia, zero_div, zero_sub,abs_neg] at hca
  have hmean := (le_abs_self (∫ y,f y ∂ν)).trans hca
  have hdiff := (le_abs_self ((∫ y in B,f y ∂ν)/ν.real B - ∫ y,f y ∂ν)).trans hcb
  apply ProbabilityTheory.mul_le_exp_neg_sq_of_sqrt_log_bound hap hbp
    measureReal_le_one measureReal_le_one (sub_pos.mpr hst)
    (riemannianSetDist_nonneg (g s) A B)
  linarith
end RicciFlow.Analysis.Heat.Evolving
