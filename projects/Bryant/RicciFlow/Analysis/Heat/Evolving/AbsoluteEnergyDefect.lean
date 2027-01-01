/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Recovering an absolute moment from gradient energy and its defect

The actual nonnegative squared gradient and the signed scalar field remain
on their original closed time band. Compactness and moving-kernel continuity
supply every spatial and time integrability premise.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The absolute moment of a jointly smooth signed field is integrable and
controlled by its actual gradient energy and defect for any positive coefficient. -/
theorem abs_time_integrable_and_le_gradient_energy_defect
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hc : 0 < c) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let Q := fun t x => normGradSqFun (g t) (u t) x
    let F := fun t => ∫ x, |u t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ c⁻¹ *
        ((∫ t in s..d, ∫ x, |Q t x - c * u t x| ∂ν t) +
          ∫ t in s..d, ∫ x, Q t x ∂ν t) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q := fun t x => normGradSqFun (g t) (u t) x
  let D := fun t x => |Q t x - c * u t x|
  let F := fun t => ∫ x, |u t x| ∂ν t
  let B := fun t => ∫ x, D t x ∂ν t
  let G := fun t => ∫ x, Q t x ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQ : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := u) hm hu).continuousOn
  have hD : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (hQ.sub (continuousOn_const.mul hu.continuousOn)).abs
  have hmov (f : ℝ → M → ℝ)
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime f hf
  have hFc : ContinuousOn F (Icc s d) := hmov (fun t x => |u t x|) hu.continuousOn.abs
  have hBc : ContinuousOn B (Icc s d) := hmov D hD
  have hGc : ContinuousOn G (Icc s d) := hmov Q hQ
  have hscalar (t : ℝ) (x : M) : |u t x| ≤ c⁻¹ * (D t x + Q t x) := by
    have hQ0 : 0 ≤ Q t x := normGradSqFun_nonneg _ _ _
    have hh := abs_add_le (c * u t x - Q t x) (Q t x)
    rw [sub_add_cancel, abs_sub_comm, abs_of_nonneg hQ0, abs_mul, abs_of_pos hc] at hh
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    exact hh
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ c⁻¹ * (B t + G t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (f : ℝ → M → ℝ)
        (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) : Integrable (f t) (ν t) :=
      (continuousOn_univ.mp (hf.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hFi : Integrable (fun x => |u t x|) (ν t) :=
      hi (fun t x => |u t x|) hu.continuousOn.abs
    have hBi : Integrable (D t) (ν t) := hi D hD
    have hGi : Integrable (Q t) (ν t) := hi Q hQ
    have hsum : Integrable (fun x => c⁻¹ * (D t x + Q t x)) (ν t) :=
      (hBi.add hGi).const_mul c⁻¹
    calc
      F t ≤ ∫ x, c⁻¹ * (D t x + Q t x) ∂ν t :=
        integral_mono hFi hsum (hscalar t)
      _ = c⁻¹ * (B t + G t) := by
        rw [integral_const_mul, integral_add hBi hGi]
  have hFi : IntervalIntegrable F volume s d := hFc.intervalIntegrable_of_Icc hsd
  have hBi : IntervalIntegrable B volume s d := hBc.intervalIntegrable_of_Icc hsd
  have hGi : IntervalIntegrable G volume s d := hGc.intervalIntegrable_of_Icc hsd
  have hsum : IntervalIntegrable (fun t => c⁻¹ * (B t + G t)) volume s d :=
    (hBi.add hGi).const_mul c⁻¹
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  calc
    (∫ t in s..d, F t) ≤ ∫ t in s..d, c⁻¹ * (B t + G t) :=
      intervalIntegral.integral_mono_on hsd hFi hsum hp
    _ = c⁻¹ * ((∫ t in s..d, B t) + ∫ t in s..d, G t) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hBi hGi]

end RicciFlow.Analysis.Heat.Evolving
