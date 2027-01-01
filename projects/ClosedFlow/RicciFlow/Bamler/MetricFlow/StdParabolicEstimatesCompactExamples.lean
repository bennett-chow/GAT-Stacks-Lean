/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ShrinkingSolitonRoundSphere
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesCompact
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesExamples

/-!
# Consumers of the bridge and of the order-one estimate without completeness

Smooth Ricci flows given by the repository's predicate `RicciFlow.Geometry.IsRicciFlowOn` (the
predicate of Bamler's regular charts), not as DifferentialGeometry solutions, fed through the
bridge `IsRicciFlowOn.isSolutionOn_closed` into Lemma 9.15(b) at order `(1, 0)`
(`Bamler.StdParabolic.conclB_order_one_of_isRicciFlowOn`).

## The static flat circle

`staticCircle` is the constant family `g_t = dθ²` on `S¹ = ℝ/ℤ`, a plain function
`ℝ → SmoothRiemannianMetric`.
* `isRicciFlowOn_staticCircle`: it is a smooth Ricci flow on all times (one-dimensional metrics
  are flat).
* `isSolutionOn_staticCircle`: through the bridge, it is a DifferentialGeometry solution on every
  closed slab `[c, d]`, `c < d`.
* `staticCircle_hypB`: every solution of the heat equation with `|u| ≤ A` on `[t - r², t] × S¹`
  satisfies `HypB` for the slab solution, when `c ≤ t - r²` and `t < d`.
* `staticCircle_conclB_order_one`: for every such solution, `|∇u| ≤ C₁(1) A / r` on
  `P(x; r/2, -r²/4)`, with `C₁ = gradConstBCompact`; no completeness hypothesis is used.
* `staticCircle_conclB_cooling`: the same for the non-constant decaying Fourier mode
  `e^{-4π² t} cos(2πθ)` (`Bamler.StdParabolic.Circle.coolingSolution`).

## The shrinking round sphere

`isSolutionOn_shrinkingSphere`: the shrinking round 2-sphere `g_t = |t| g₀`, `t < 0`, of
`Bamler.SmoothFlow.ShrinkingRoundSphere`, given only through `isRicciFlowOn_flow`, is a
DifferentialGeometry solution on every closed slab `[c, d] ⊆ (-∞, 0)`, `c < d`. Its curvature
is not computed here, so the order-one estimate is not instantiated for it.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic.StaticCircle

/-- The static flat circle `(ℝ/ℤ, dθ²)` as a plain family of metrics. -/
def staticCircle : ℝ → SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) :=
  fun _ => AddCircle.flatMetric

/-- The flat metric of the circle is Ricci flat (one-dimensional metrics are flat). -/
theorem ricciTensor_flatMetric (x : AddCircle (1 : ℝ)) (v w : TangentSpace 𝓘(ℝ, ℝ) x) :
    ricciTensor AddCircle.flatMetric x v w = 0 := by
  rw [ricciTensor_apply]
  have hz : ricciEndo AddCircle.flatMetric x v w = 0 := by
    apply LinearMap.ext
    intro z
    exact riemannOp_eq_zero_of_finrank_le_one
      (Geometry.Connection.LeviCivita AddCircle.flatMetric) (by simp) x z v w
  rw [hz, map_zero]

/-- **The static flat circle is a smooth Ricci flow** (`IsRicciFlowOn`) on all times. -/
theorem isRicciFlowOn_staticCircle : IsRicciFlowOn staticCircle univ :=
  isRicciFlowOn_of_isOpen isOpen_univ ordConnected_univ
    (fun _ _ _ _ _ => metricFamilySmoothOn_stationary AddCircle.flatMetric _)
    (fun t _ x v w => by
      change HasDerivAt (fun _ => AddCircle.flatMetric.inner x v w)
        (-2 * ricciTensor AddCircle.flatMetric x v w) t
      rw [ricciTensor_flatMetric, mul_zero]
      exact hasDerivAt_const t _)

/-- **Through the bridge**, the static flat circle is a DifferentialGeometry solution on every
closed slab. -/
theorem isSolutionOn_staticCircle {c d : ℝ} (hcd : c < d) :
    IsSolutionOn (toSolutionOn staticCircle (RealTimeInterval.closed c d hcd.le)) :=
  isRicciFlowOn_staticCircle.isSolutionOn_closed hcd (subset_univ _)

/-- The curvature of the static flat circle vanishes. -/
theorem curvDerivNorm_staticCircle (s : ℝ) (z : AddCircle (1 : ℝ)) :
    curvDerivNorm 0 (staticCircle s) z = 0 :=
  curvDerivNorm_eq_zero_of_finrank_le_one _ (by simp) 0 z

/-- Every bounded solution of the heat equation of the static flat circle satisfies the
hypotheses of Lemma 9.15(b), with `τ = r²` and `α = 0`, for the slab solution over `[c, d]`
when `c ≤ t - r²` and `t < d`. -/
theorem staticCircle_hypB {c d : ℝ} (hcd : c < d) {Du : RealTimeInterval}
    {u : ℝ → AddCircle (1 : ℝ) → ℝ}
    (hu : IsHeatOn Du (flowG (toSolutionOn staticCircle (RealTimeInterval.closed c d hcd.le))) u)
    {t r A : ℝ} (hr : 0 < r) (hc : c ≤ t - r ^ 2) (hd : t < d)
    (hcar : Icc (t - r ^ 2) t ⊆ Du.carrier) (hreg : Ioo (t - r ^ 2) t ⊆ Du.regular)
    (hA : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y, |u s y| ≤ A) (x : AddCircle (1 : ℝ)) :
    HypB (toSolutionOn staticCircle (RealTimeInterval.closed c d hcd.le)) Du u x t r (r ^ 2)
      A 0 where
  r_pos := hr
  tau_pos := pow_pos hr 2
  tau_le := le_rfl
  isCompact_closure := isClosed_closure.isCompact
  volume_ge := by simp
  carrier := fun _ hs => ⟨hc.trans hs.1, hs.2.trans hd.le⟩
  regular := fun _ hs => ⟨hc.trans_lt hs.1, hs.2.trans hd⟩
  curvature p _ := by
    change curvDerivNorm 0 (staticCircle p.1) p.2 ≤ _
    rw [curvDerivNorm_staticCircle]
    positivity
  heat := hu
  heat_carrier := hcar
  heat_regular := hreg
  bound p hp := by
    have h1 := hp.1
    rw [uIcc_of_ge (by nlinarith [sq_nonneg r])] at h1
    exact hA p.1 ⟨by linarith [h1.1], h1.2⟩ p.2

/-- **Consumer of Lemma 9.15(b) at order `(1, 0)` through the bridge**: every solution of the
heat equation of the static flat circle with `|u| ≤ A` on `[t - r², t] × S¹`, regular on
`(t - r², t]`, satisfies `|∇u| ≤ C₁(1) A / r` on `P(x; r/2, -r²/4)`, for the slab solution over
any `[c, d]` with `c ≤ t - r²` and `t < d`. The flow enters only as `IsRicciFlowOn`; no
completeness is used. -/
theorem staticCircle_conclB_order_one {c d : ℝ} (hcd : c < d) {Du : RealTimeInterval}
    {u : ℝ → AddCircle (1 : ℝ) → ℝ}
    (hu : IsHeatOn Du (flowG (toSolutionOn staticCircle (RealTimeInterval.closed c d hcd.le))) u)
    {t r A : ℝ} (hr : 0 < r) (hc : c ≤ t - r ^ 2) (hd : t < d)
    (hcar : Icc (t - r ^ 2) t ⊆ Du.carrier) (hreg : Ioc (t - r ^ 2) t ⊆ Du.regular)
    (hA : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y, |u s y| ≤ A) (x : AddCircle (1 : ℝ)) :
    ConclB (toSolutionOn staticCircle (RealTimeInterval.closed c d hcd.le)) u x t r (r ^ 2) A
      (gradConstBCompact 1) 1 0 := by
  have h := conclB_order_one_of_isRicciFlowOn isRicciFlowOn_staticCircle hcd (subset_univ _)
    (staticCircle_hypB hcd hu hr hc hd hcar (Ioo_subset_Ioc_self.trans hreg) hA x) hc hd hreg
  rwa [Module.finrank_self] at h

/-- The decaying Fourier mode `e^{-4π² t} cos(2πθ)` solves the heat equation of the slab
solution of the static flat circle. -/
theorem isHeatOn_coolingSolution_staticCircle {c d : ℝ} (hcd : c < d) :
    IsHeatOn (RealTimeInterval.closed c d hcd.le)
      (flowG (toSolutionOn staticCircle (RealTimeInterval.closed c d hcd.le)))
      Circle.coolingSolution :=
  Circle.isHeatOn_coolingSolution.mono (subset_univ _) (subset_univ _)

/-- **Consumer with a non-constant solution**: Lemma 9.15(b) at order `(1, 0)`, through the
bridge, for the decaying Fourier mode on the static flat circle, on every slab `[c, d]` with
`c ≤ t - r²` and `t < d`. -/
theorem staticCircle_conclB_cooling (x : AddCircle (1 : ℝ)) {c d t r : ℝ} (hcd : c < d)
    (hr : 0 < r) (hc : c ≤ t - r ^ 2) (hd : t < d) :
    ConclB (toSolutionOn staticCircle (RealTimeInterval.closed c d hcd.le))
      Circle.coolingSolution x t r (r ^ 2) (Real.exp (-(4 * Real.pi ^ 2) * (t - r ^ 2)))
      (gradConstBCompact 1) 1 0 :=
  staticCircle_conclB_order_one hcd (isHeatOn_coolingSolution_staticCircle hcd) hr hc hd
    (fun _ hs => ⟨hc.trans hs.1, hs.2.trans hd.le⟩)
    (fun _ hs => ⟨hc.trans_lt hs.1, hs.2.trans_lt hd⟩)
    (fun _ hs z => Circle.abs_coolingSolution_le hs z) x

end Bamler.StdParabolic.StaticCircle

namespace Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **Through the bridge**, the shrinking round 2-sphere `g_t = |t| g₀` is a DifferentialGeometry
solution on every closed slab `[c, d] ⊆ (-∞, 0)`, `c < d`. -/
theorem isSolutionOn_shrinkingSphere {c d : ℝ} (hcd : c < d) (hd : d < 0) :
    IsSolutionOn (toSolutionOn flow (RealTimeInterval.closed c d hcd.le)) :=
  isRicciFlowOn_flow.isSolutionOn_closed hcd fun _ hs => hs.2.trans_lt hd

end Bamler.SmoothFlow.ShrinkingRoundSphere
