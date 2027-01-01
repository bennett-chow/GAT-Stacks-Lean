/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Derivatives
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
import DifferentialGeometry.Geometry.Metric.AddCircle
import DifferentialGeometry.Geometry.Operator.Laplacian.AddCircle
import DifferentialGeometry.Topology.Manifold.AddCircle.VectorField
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimates

/-!
# Lemma 9.15(b) on the static flat circle

Consumers of the proved cases of journal Lemma 9.15(b) (`Bamler.StdParabolic`) on an actual
Ricci flow: the static flat circle `S¹ = ℝ/ℤ` with DifferentialGeometry's flat metric
`AddCircle.flatMetric`, constant in time on all of `ℝ` (`circleFlow`). It is a Ricci flow
(`isSolutionOn_circleFlow`: one-dimensional metrics are flat), its curvature vanishes and its time
slices are complete (the circle is compact).

* `circle_hypB`: every solution of the heat equation on the static circle with `|u| ≤ A` on
  `[t - r², t] × S¹` satisfies the hypotheses `HypB` of Lemma 9.15(b) with `τ = r²` (and `α = 0`).
* `circle_conclB_order_one`: for every such solution, at every interior time window,
  `|∇u| ≤ C₁(1) A / r` on `P(x; r/2, -r²/4)`: the proved order-one case applies with all of its
  extra hypotheses discharged.
* `circle_conclB_order_zero`: the order-zero case, for every `τ ∈ (0, r²]`.
* `isHeatOn_const_circleFlow` and `circle_hypB_const`: the hypotheses are satisfied by the
  constant solutions, so the consumers are not vacuous.
* `isHeatOn_coolingSolution`, `circle_hypB_cooling` and `circle_conclB_cooling`: the decaying
  Fourier mode `u(t, θ) = e^{-4π² t} cos(2πθ)` is a non-constant solution of the heat equation of
  the static circle satisfying `HypB` with `A = e^{-4π²(t - r²)}`, and the order-one estimate holds
  for it.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `isSolutionOn_circleFlow` from
`isSolutionOn_const_euclidean_real` in `Geometry/Flow/RicciFlow/Solution/Stationary.lean`. Changes:
the static flat circle `AddCircle 1` in place of the static real line.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic.Circle

/-- The static flat circle `(ℝ/ℤ, dθ²)` as a Ricci flow on the whole time line. -/
def circleFlow :
    SolutionOn (I := 𝓘(ℝ, ℝ)) (M := AddCircle (1 : ℝ)) (RealTimeInterval.univ 0) :=
  SolutionOn.const AddCircle.flatMetric _

@[simp] theorem circleFlow_metric (s : ℝ) : circleFlow.base.metric s = AddCircle.flatMetric :=
  rfl

/-- The static flat circle is a Ricci flow. -/
theorem isSolutionOn_circleFlow : IsSolutionOn circleFlow := by
  apply isSolutionOn_const_of_ricciTensor_eq_zero
  intro x v w
  rw [ricciTensor_apply]
  have hz : ricciEndo AddCircle.flatMetric x v w = 0 := by
    apply LinearMap.ext
    intro z
    exact riemannOp_eq_zero_of_finrank_le_one
      (Geometry.Connection.LeviCivita AddCircle.flatMetric) (by simp) x z v w
  rw [hz, map_zero]

/-- The curvature of the static flat circle vanishes. -/
theorem curvDerivNorm_circleFlow (s : ℝ) (z : AddCircle (1 : ℝ)) :
    curvDerivNorm 0 (circleFlow.base.metric s) z = 0 :=
  curvDerivNorm_eq_zero_of_finrank_le_one _ (by simp) 0 z

/-- The time slices of the static flat circle are complete (the circle is compact). -/
theorem riemannianMetricComplete_circleFlow (s : ℝ) :
    RiemannianMetricComplete (circleFlow.base.metric s) where
  complete := by
    refine @complete_of_compact _ ?_ ?_
    exact (inferInstance : CompactSpace (AddCircle (1 : ℝ)))

/-- Every bounded solution of the heat equation on the static flat circle satisfies the
hypotheses of Lemma 9.15(b) with `τ = r²` and `α = 0`. -/
theorem circle_hypB {Du : RealTimeInterval} {u : ℝ → AddCircle (1 : ℝ) → ℝ}
    (hu : IsHeatOn Du (flowG circleFlow) u) {t r A : ℝ} (hr : 0 < r)
    (hcar : Icc (t - r ^ 2) t ⊆ Du.carrier) (hreg : Ioo (t - r ^ 2) t ⊆ Du.regular)
    (hA : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y, |u s y| ≤ A) (x : AddCircle (1 : ℝ)) :
    HypB circleFlow Du u x t r (r ^ 2) A 0 where
  r_pos := hr
  tau_pos := pow_pos hr 2
  tau_le := le_rfl
  isCompact_closure := isClosed_closure.isCompact
  volume_ge := by simp
  carrier := subset_univ _
  regular := subset_univ _
  curvature p _ := by
    rw [curvDerivNorm_circleFlow]
    positivity
  heat := hu
  heat_carrier := hcar
  heat_regular := hreg
  bound p hp := by
    have h1 := hp.1
    rw [uIcc_of_ge (by nlinarith [sq_nonneg r])] at h1
    exact hA p.1 ⟨by linarith [h1.1], h1.2⟩ p.2

/-- **Consumer of Lemma 9.15(b) at order `(1, 0)`** on the static flat circle: every solution of
the heat equation with `|u| ≤ A` on `[t - r², t] × S¹`, regular on `(t - r², t]`, satisfies
`|∇u| ≤ C₁(1) A / r` on `P(x; r/2, -r²/4)` for every centre `x`. -/
theorem circle_conclB_order_one {Du : RealTimeInterval} {u : ℝ → AddCircle (1 : ℝ) → ℝ}
    (hu : IsHeatOn Du (flowG circleFlow) u) {t r A : ℝ} (hr : 0 < r)
    (hcar : Icc (t - r ^ 2) t ⊆ Du.carrier) (hreg : Ioc (t - r ^ 2) t ⊆ Du.regular)
    (hA : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y, |u s y| ≤ A) (x : AddCircle (1 : ℝ)) :
    ConclB circleFlow u x t r (r ^ 2) A (gradConstB 1) 1 0 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  have h := conclB_order_one_of_complete isSolutionOn_circleFlow
    (circle_hypB hu hr hcar (Ioo_subset_Ioc_self.trans hreg) hA x)
    (fun s _ => riemannianMetricComplete_circleFlow s) (fun s _ => trivial) hreg
  rwa [Module.finrank_self] at h

/-- **Consumer of Lemma 9.15(b) at order zero** on the static flat circle. -/
theorem circle_conclB_order_zero {Du : RealTimeInterval} {u : ℝ → AddCircle (1 : ℝ) → ℝ}
    (hu : IsHeatOn Du (flowG circleFlow) u) {t r A : ℝ} (hr : 0 < r)
    (hcar : Icc (t - r ^ 2) t ⊆ Du.carrier) (hreg : Ioo (t - r ^ 2) t ⊆ Du.regular)
    (hA : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y, |u s y| ≤ A) (x : AddCircle (1 : ℝ)) :
    ConclB circleFlow u x t r (r ^ 2) A 1 0 0 :=
  conclB_order_zero (circle_hypB hu hr hcar hreg hA x)

/-- Constants solve the heat equation of the static flat circle. -/
theorem isHeatOn_const_circleFlow (c : ℝ) :
    IsHeatOn (RealTimeInterval.univ 0) (flowG circleFlow) (fun _ _ => c) where
  jointSmooth := contMDiffOn_const
  jointCont := continuousOn_const
  sliceSmooth _ _ := contMDiff_const
  equation t _ x := by
    have h : laplacianAt (flowG circleFlow) t (fun _ => c) x = 0 :=
      laplacian_const _ _ c x
    rw [h, zero_mul, add_zero]
    exact hasDerivAt_const t c

/-- **Non-vacuity**: the constant solution `u ≡ c` satisfies `HypB` on the static flat circle,
for every centre, time and scale, with `A = |c|`. -/
theorem circle_hypB_const (c : ℝ) (x : AddCircle (1 : ℝ)) {t r : ℝ} (hr : 0 < r) :
    HypB circleFlow (RealTimeInterval.univ 0) (fun _ _ => c) x t r (r ^ 2) |c| 0 :=
  circle_hypB (isHeatOn_const_circleFlow c) hr (subset_univ _) (subset_univ _)
    (fun _ _ _ => le_rfl) x

/-- The profile `β(t, x) = e^{-4π² t} cos(2π x)` of a decaying Fourier mode. -/
def coolingProfile (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(4 * Real.pi ^ 2) * p.1) * Real.cos (2 * Real.pi * p.2)

theorem contDiff_coolingProfile : ContDiff ℝ ∞ coolingProfile := by
  unfold coolingProfile
  fun_prop

theorem coolingProfile_periodic (t : ℝ) :
    Function.Periodic (fun x => coolingProfile (t, x)) 1 := by
  intro x
  simp only [coolingProfile, mul_add, mul_one, Real.cos_add_two_pi]

/-- The decaying first Fourier mode `u(t, θ) = e^{-4π² t} cos(2πθ)` on the circle. -/
def coolingSolution (t : ℝ) (z : AddCircle (1 : ℝ)) : ℝ := (coolingProfile_periodic t).lift z

theorem coolingSolution_coe (t x : ℝ) :
    coolingSolution t (x : AddCircle (1 : ℝ)) =
      Real.exp (-(4 * Real.pi ^ 2) * t) * Real.cos (2 * Real.pi * x) :=
  rfl

theorem contMDiff_coolingSolution (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (coolingSolution t) :=
  AddCircle.contMDiff_periodic_lift
    (contDiff_coolingProfile.comp (contDiff_const.prodMk contDiff_id)) (coolingProfile_periodic t)

theorem deriv_deriv_cos_mode (c : ℝ) (x : ℝ) :
    deriv (deriv fun y : ℝ => c * Real.cos (2 * Real.pi * y)) x =
      -(4 * Real.pi ^ 2) * (c * Real.cos (2 * Real.pi * x)) := by
  have h1 : deriv (fun y : ℝ => c * Real.cos (2 * Real.pi * y)) =
      fun y => -(c * (2 * Real.pi) * Real.sin (2 * Real.pi * y)) := by
    funext y
    have h := (((hasDerivAt_id y).const_mul (2 * Real.pi)).cos).const_mul c
    simp only [id, mul_one] at h
    rw [h.deriv]
    ring
  have h2' := (((hasDerivAt_id x).const_mul (2 * Real.pi)).sin).const_mul (c * (2 * Real.pi))
  simp only [id, mul_one] at h2'
  have h2 : HasDerivAt (fun y => -(c * (2 * Real.pi) * Real.sin (2 * Real.pi * y)))
      (-(c * (2 * Real.pi) * (Real.cos (2 * Real.pi * x) * (2 * Real.pi)))) x := h2'.neg
  rw [h1, h2.deriv]
  ring

/-- The decaying Fourier mode solves the heat equation of the static flat circle. -/
theorem isHeatOn_coolingSolution :
    IsHeatOn (RealTimeInterval.univ 0) (flowG circleFlow) coolingSolution where
  jointSmooth :=
    (AddCircle.contMDiff_periodic_lift_family contDiff_coolingProfile
      coolingProfile_periodic).contMDiffOn
  jointCont :=
    (AddCircle.contMDiff_periodic_lift_family contDiff_coolingProfile
      coolingProfile_periodic).continuous.continuousOn
  sliceSmooth t _ := contMDiff_coolingSolution t
  equation t _ z := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hlap : laplacianAt (flowG circleFlow) t (coolingSolution t) (x : AddCircle (1 : ℝ)) =
        -(4 * Real.pi ^ 2) * (Real.exp (-(4 * Real.pi ^ 2) * t) * Real.cos (2 * Real.pi * x)) := by
      change laplacian (Geometry.Connection.LeviCivita AddCircle.flatMetric) AddCircle.flatMetric
        (coolingSolution t) (x : AddCircle (1 : ℝ)) = _
      rw [AddCircle.laplacian_flatMetric_coe ((contMDiff_coolingSolution t).of_le (by simp))]
      exact deriv_deriv_cos_mode (Real.exp (-(4 * Real.pi ^ 2) * t)) x
    rw [hlap, zero_mul, add_zero]
    have h := ((hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2))).exp.mul_const
      (Real.cos (2 * Real.pi * x))
    simp only [id, mul_one] at h
    have h' : HasDerivAt (fun s => coolingSolution s (x : AddCircle (1 : ℝ)))
        (Real.exp (-(4 * Real.pi ^ 2) * t) * -(4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * x)) t :=
      h
    exact h'.congr_deriv (by ring)

/-- The decaying Fourier mode is bounded by `e^{-4π²(t - r²)}` at times `s ≥ t - r²`. -/
theorem abs_coolingSolution_le {t r s : ℝ} (hs : s ∈ Icc (t - r ^ 2) t)
    (z : AddCircle (1 : ℝ)) :
    |coolingSolution s z| ≤ Real.exp (-(4 * Real.pi ^ 2) * (t - r ^ 2)) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [coolingSolution_coe, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(4 * Real.pi ^ 2) * s) * |Real.cos (2 * Real.pi * y)|
      ≤ Real.exp (-(4 * Real.pi ^ 2) * s) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ ≤ Real.exp (-(4 * Real.pi ^ 2) * (t - r ^ 2)) := by
        rw [mul_one]
        apply Real.exp_le_exp.mpr
        have hπ : 0 ≤ 4 * Real.pi ^ 2 := by positivity
        nlinarith [hs.1]

/-- **Non-vacuity with a non-constant solution**: the decaying Fourier mode satisfies `HypB` on
the static flat circle with `A = e^{-4π²(t - r²)}`. -/
theorem circle_hypB_cooling (x : AddCircle (1 : ℝ)) {t r : ℝ} (hr : 0 < r) :
    HypB circleFlow (RealTimeInterval.univ 0) coolingSolution x t r (r ^ 2)
      (Real.exp (-(4 * Real.pi ^ 2) * (t - r ^ 2))) 0 :=
  circle_hypB isHeatOn_coolingSolution hr (subset_univ _) (subset_univ _)
    (fun _ hs z => abs_coolingSolution_le hs z) x

/-- **Consumer with a non-constant solution**: Lemma 9.15(b) at order `(1, 0)` for the decaying
Fourier mode on the static flat circle. -/
theorem circle_conclB_cooling (x : AddCircle (1 : ℝ)) {t r : ℝ} (hr : 0 < r) :
    ConclB circleFlow coolingSolution x t r (r ^ 2)
      (Real.exp (-(4 * Real.pi ^ 2) * (t - r ^ 2))) (gradConstB 1) 1 0 :=
  circle_conclB_order_one isHeatOn_coolingSolution hr (subset_univ _) (fun _ _ => trivial)
    (fun _ hs z => abs_coolingSolution_le hs z) x

end Bamler.StdParabolic.Circle
