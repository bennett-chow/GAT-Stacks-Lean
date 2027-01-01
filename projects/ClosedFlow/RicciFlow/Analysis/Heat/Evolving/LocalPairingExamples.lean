/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalPairing
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesExamples
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import DifferentialGeometry.Geometry.Metric.Euclidean

/-!
# Non-vacuity of the local pairing lemma

Instances of `RicciFlow.Analysis.Heat.Evolving.LocalPairing`.

* `isConjugateHeatOn_one`: along a static metric the constant `v = 1` solves the conjugate heat
  equation (the volume rate vanishes).
* On the static flat circle `(ℝ/ℤ, dθ²)` (`AddCircle.flatMetric`): the non-constant function
  `u(t, θ) = (e^{-4π² t} + e^{-4π² t} cos 2πθ) / 2 ≥ 0`, built from the decaying Fourier mode
  `coolingSolution`, is a smooth heat subsolution, `□ u = -2π² e^{-4π² t} < 0`
  (`heatOperator_circleSub`). With `v = 1`:
  - `circle_antitoneOn`: the smooth pairing lemma (P) applies, with all hypotheses discharged;
  - `circle_chain`: the chain of the Claim of Lemma 9.19 (P + C) for `s = 0 ≤ t`, `A` the whole
    circle and `B = {cos 2πθ ≥ 0}`, `c = e^{-4π² t} / 2`;
  - `isBarrierHeatSubsolutionOn_circleSub`: `u` is a barrier subsolution, so the hypotheses of
    the barrier results other than K are satisfiable (`circle_antitoneOn_of_K`).
* On the flat plane `ℂ` (not compact): the hypotheses of P, including the compact-support
  condition, are satisfiable on a non-compact manifold (`plane_antitoneOn`, with `u = 0`). This is
  only a typeclass and hypothesis check; a non-zero compactly supported smooth subsolution on the
  plane needs Laplacian computations not available here. On the non-compact punctured circle
  `S¹ ∖ {1/2}` such a subsolution is built in `LocalPairingCircleExamples`.
-/

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature hiding heatOperator
open DifferentialGeometry.Tensor.Coordinates (chartGramMatrix)
open DifferentialGeometry.Geometry.Connection (LeviCivita)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic (heatOperator IsBarrierHeatSubsolutionOn)
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open Bamler.StdParabolic.Circle (coolingSolution coolingSolution_coe contDiff_coolingProfile
  coolingProfile_periodic contMDiff_coolingSolution deriv_deriv_cos_mode)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Analysis.Heat.Evolving.LocalPairingExamples

/-- Along a static metric the constant function `1` solves the conjugate heat equation on every
closed interval. -/
theorem isConjugateHeatOn_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (a b : ℝ) :
    IsConjugateHeatOn (fun _ => g) a b (fun _ _ => (1 : ℝ)) where
  jointSmooth := contMDiffOn_const
  jointCont := continuousOn_const
  sliceSmooth _ _ := contMDiff_const
  equation t _ x := by
    have htrace : traceTimeDerivMetric I (fun _ => g) t x = 0 := by
      simp only [traceTimeDerivMetric, deriv_const]
      change ((chartGramMatrix g x x)⁻¹ * (0 : Matrix _ _ ℝ)).trace = 0
      simp
    have hlap : sliceLaplacian (fun _ => g) t (fun _ => (1 : ℝ)) x = 0 :=
      laplacian_const _ _ 1 x
    rw [htrace, hlap, neg_zero, zero_sub, mul_zero, zero_mul, neg_zero]
    exact hasDerivAt_const t 1

section Circle

/-- The static flat circle. -/
abbrev circleMetric : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) :=
  fun _ => AddCircle.flatMetric

/-- The subsolution `u(t, θ) = (e^{-4π² t} + e^{-4π² t} cos 2πθ) / 2` on the circle. -/
def circleSub (t : ℝ) (z : AddCircle (1 : ℝ)) : ℝ :=
  (Real.exp (-(4 * Real.pi ^ 2) * t) + coolingSolution t z) / 2

theorem circleSub_coe (t x : ℝ) :
    circleSub t (x : AddCircle (1 : ℝ)) =
      (Real.exp (-(4 * Real.pi ^ 2) * t) +
        Real.exp (-(4 * Real.pi ^ 2) * t) * Real.cos (2 * Real.pi * x)) / 2 :=
  rfl

/-- `circleSub` is jointly smooth on `ℝ × S¹`. -/
theorem contMDiff_circleSub :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × AddCircle (1 : ℝ) => circleSub p.1 p.2) := by
  have hc := AddCircle.contMDiff_periodic_lift_family contDiff_coolingProfile
    coolingProfile_periodic
  have he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × AddCircle (1 : ℝ) => Real.exp (-(4 * Real.pi ^ 2) * p.1)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst
  exact (he.add hc).div_const 2

/-- The slices of `circleSub` are smooth. -/
theorem contMDiff_circleSub_slice (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (circleSub t) :=
  (contMDiff_const.add (contMDiff_coolingSolution t)).div_const 2

/-- `0 ≤ circleSub t θ`. -/
theorem circleSub_nonneg (t : ℝ) (z : AddCircle (1 : ℝ)) : 0 ≤ circleSub t z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [circleSub_coe]
  have he := Real.exp_pos (-(4 * Real.pi ^ 2) * t)
  have hc := Real.neg_one_le_cos (2 * Real.pi * x)
  nlinarith

/-- `circleSub t θ ≤ 1` for `t ≥ 0`. -/
theorem circleSub_le_one {t : ℝ} (ht : 0 ≤ t) (z : AddCircle (1 : ℝ)) : circleSub t z ≤ 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [circleSub_coe]
  have he : Real.exp (-(4 * Real.pi ^ 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have he0 := Real.exp_pos (-(4 * Real.pi ^ 2) * t)
  have hc := Real.cos_le_one (2 * Real.pi * x)
  nlinarith

/-- **`circleSub` is a strict heat subsolution:** `□ u = -2π² e^{-4π² t}`. -/
theorem heatOperator_circleSub (t : ℝ) (z : AddCircle (1 : ℝ)) :
    heatOperator circleMetric circleSub t z = -(2 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2) * t)
    := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  set e := Real.exp (-(4 * Real.pi ^ 2) * t) with he
  have hlap : laplacian (LeviCivita AddCircle.flatMetric) AddCircle.flatMetric (circleSub t)
      (x : AddCircle (1 : ℝ)) = -(4 * Real.pi ^ 2) * (e * Real.cos (2 * Real.pi * x)) / 2 := by
    rw [AddCircle.laplacian_flatMetric_coe ((contMDiff_circleSub_slice t).of_le (by simp))]
    have hfun : (fun y : ℝ => circleSub t (y : AddCircle (1 : ℝ))) =
        fun y => e / 2 + (e / 2) * Real.cos (2 * Real.pi * y) := by
      funext y
      rw [circleSub_coe]
      ring
    have hd1 : deriv (fun y : ℝ => e / 2 + (e / 2) * Real.cos (2 * Real.pi * y)) =
        deriv (fun y : ℝ => (e / 2) * Real.cos (2 * Real.pi * y)) := by
      funext y
      exact deriv_const_add _
    rw [hfun, hd1, deriv_deriv_cos_mode]
    ring
  have htime : HasDerivAt (fun s => circleSub s (x : AddCircle (1 : ℝ)))
      (-(4 * Real.pi ^ 2) * e * (1 + Real.cos (2 * Real.pi * x)) / 2) t := by
    have h := ((((hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2))).exp).mul_const
      (1 + Real.cos (2 * Real.pi * x))).div_const 2
    simp only [id, mul_one] at h
    have hfun : (fun s => circleSub s (x : AddCircle (1 : ℝ))) =
        fun s => Real.exp (-(4 * Real.pi ^ 2) * s) * (1 + Real.cos (2 * Real.pi * x)) / 2 := by
      funext s
      rw [circleSub_coe]
      ring
    rw [hfun]
    exact h.congr_deriv (by rw [he]; ring)
  unfold DifferentialGeometry.Analysis.Parabolic.heatOperator
  rw [htime.deriv, hlap]
  ring

/-- `circleSub` satisfies `□ u ≤ 0` everywhere. -/
theorem heatOperator_circleSub_nonpos (t : ℝ) (z : AddCircle (1 : ℝ)) :
    heatOperator circleMetric circleSub t z ≤ 0 := by
  rw [heatOperator_circleSub]
  have := Real.exp_pos (-(4 * Real.pi ^ 2) * t)
  have := Real.pi_pos
  nlinarith

/-- **Non-vacuity of P.** On the static flat circle, `t ↦ ∫ u_t · 1 dθ` is antitone on every
`[a, b]` for the non-constant subsolution `u = circleSub`. -/
theorem circle_antitoneOn {a b : ℝ} (hab : a ≤ b) :
    AntitoneOn (fun t => ∫ x, circleSub t x * (fun _ _ => (1 : ℝ)) t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (circleMetric t)) (Icc a b) :=
  antitoneOn_integral_mul_of_heatOperator_nonpos hab
    (metricFamilySmoothOn_stationary AddCircle.flatMetric _) isCompact_univ
    ((contMDiff_circleSub.of_le (by simp)).contMDiffOn) (fun t _ => contMDiff_circleSub_slice t)
    contMDiff_circleSub.continuous.continuousOn (fun _ _ x hx => absurd (mem_univ x) hx)
    (fun t _ z => heatOperator_circleSub_nonpos t z) (isConjugateHeatOn_one _ a b)
    (fun _ _ _ _ => zero_le_one)

/-- **Non-vacuity of P + C.** The chain of the Claim of Lemma 9.19 on the static flat circle for
`u = circleSub`, `v = 1`, `s = 0 ≤ t`, `A` the whole circle and `B = {cos 2πθ ≥ 0}`, with
`c = e^{-4π² t} / 2`. -/
theorem circle_chain {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-(4 * Real.pi ^ 2) * t) / 2) *
        (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (circleMetric t)).withDensity
          (fun x => ENNReal.ofReal ((fun _ _ => (1 : ℝ)) t x)) {z | 0 ≤ coolingSolution t z} ≤
      ∫⁻ x, ENNReal.ofReal (circleSub t x)
        ∂(riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (circleMetric t)).withDensity
          (fun x => ENNReal.ofReal ((fun _ _ => (1 : ℝ)) t x)) ∧
    ∫⁻ x, ENNReal.ofReal (circleSub t x)
        ∂(riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (circleMetric t)).withDensity
          (fun x => ENNReal.ofReal ((fun _ _ => (1 : ℝ)) t x)) ≤
      ∫⁻ x, ENNReal.ofReal (circleSub 0 x)
        ∂(riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (circleMetric 0)).withDensity
          (fun x => ENNReal.ofReal ((fun _ _ => (1 : ℝ)) 0 x)) ∧
    ∫⁻ x, ENNReal.ofReal (circleSub 0 x)
        ∂(riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (circleMetric 0)).withDensity
          (fun x => ENNReal.ofReal ((fun _ _ => (1 : ℝ)) 0 x)) ≤
      (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (circleMetric 0)).withDensity
          (fun x => ENNReal.ofReal ((fun _ _ => (1 : ℝ)) 0 x)) univ := by
  let : MeasurableSpace (AddCircle (1 : ℝ)) := borelOf _
  have : BorelSpace (AddCircle (1 : ℝ)) := borelSpace_borelOf _
  have hB : MeasurableSet {z : AddCircle (1 : ℝ) | 0 ≤ coolingSolution t z} :=
    (isClosed_le continuous_const (contMDiff_coolingSolution t).continuous).measurableSet
  exact withDensity_chain_of_heatOperator_nonpos ht
    (metricFamilySmoothOn_stationary AddCircle.flatMetric _) isCompact_univ
    ((contMDiff_circleSub.of_le (by simp)).contMDiffOn) (fun r _ => contMDiff_circleSub_slice r)
    contMDiff_circleSub.continuous.continuousOn (fun _ _ x hx => absurd (mem_univ x) hx)
    (fun r _ z => heatOperator_circleSub_nonpos r z) (fun r _ z => circleSub_nonneg r z)
    (isConjugateHeatOn_one _ 0 t) (fun _ _ _ _ => zero_le_one)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht MeasurableSet.univ hB
    (fun z => circleSub_le_one le_rfl z) (fun x hx => absurd (mem_univ x) hx)
    (fun z hz => by
      change _ ≤ (Real.exp (-(4 * Real.pi ^ 2) * t) + coolingSolution t z) / 2
      have hz' : 0 ≤ coolingSolution t z := hz
      linarith)

/-- **The barrier hypothesis is satisfiable.** `circleSub` is a heat subsolution in the barrier
sense on every `[a, b]` (it is its own lower barrier). -/
theorem isBarrierHeatSubsolutionOn_circleSub (a b : ℝ) :
    IsBarrierHeatSubsolutionOn circleMetric circleSub a b :=
  isBarrierHeatSubsolutionOn_of_contMDiffOn circleMetric isOpen_univ (subset_univ _)
    ((contMDiff_circleSub.of_le (by simp)).contMDiffOn)
    (fun t _ z => heatOperator_circleSub_nonpos t z)

/-- **The barrier result under K, on the circle.** All hypotheses of
`antitoneOn_integral_mul_of_isBarrierHeatSubsolutionOn` other than K are discharged. -/
theorem circle_antitoneOn_of_K (hK : LocalViscosityPairing 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {a b : ℝ} (hab : a ≤ b) :
    AntitoneOn (fun t => ∫ x, circleSub t x * (fun _ _ => (1 : ℝ)) t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) (circleMetric t)) (Icc a b) :=
  antitoneOn_integral_mul_of_isBarrierHeatSubsolutionOn hK hab
    (metricFamilySmoothOn_stationary AddCircle.flatMetric _) isCompact_univ
    contMDiff_circleSub.continuous.continuousOn (fun _ _ x hx => absurd (mem_univ x) hx)
    (isBarrierHeatSubsolutionOn_circleSub a b) (isConjugateHeatOn_one _ a b)
    (fun _ _ _ _ => zero_le_one)

end Circle

section Plane

/-- **The hypotheses of P on a non-compact manifold.** On the static flat plane `ℂ`, the zero
subsolution with empty support and `v = 1` satisfy every hypothesis of
`antitoneOn_integral_mul_of_heatOperator_nonpos`; no compactness of the plane is used. -/
theorem plane_antitoneOn {a b : ℝ} (hab : a ≤ b) :
    AntitoneOn (fun t => ∫ x, (fun _ _ => (0 : ℝ)) t x * (fun _ _ => (1 : ℝ)) t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ ((fun _ => euclideanMetric) t)) (Icc a b) :=
  antitoneOn_integral_mul_of_heatOperator_nonpos (K := ∅) hab
    (metricFamilySmoothOn_stationary euclideanMetric _) isCompact_empty contMDiffOn_const
    (fun _ _ => contMDiff_const) continuousOn_const (fun _ _ _ _ => rfl)
    (fun t _ x => by
      unfold DifferentialGeometry.Analysis.Parabolic.heatOperator
      rw [deriv_const, laplacian_const, sub_zero])
    (isConjugateHeatOn_one _ a b) (fun _ _ x hx => absurd hx (notMem_empty x))

end Plane

end RicciFlow.Analysis.Heat.Evolving.LocalPairingExamples
