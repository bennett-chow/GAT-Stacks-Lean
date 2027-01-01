/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SliceMetric
import RicciFlow.Bamler.MetricFlow.SliceManifoldExamples

/-!
# Checks of the slice metric

Companion of `RicciFlow.Bamler.MetricFlow.SliceMetric`.

- **Dimension `2`.** On the shrinking round sphere (`sphereFlow`), for every `t < 0` the slice
  manifold `SliceManifold sphereFlow t 2` is nonempty and carries a positive definite metric; the
  pullback identity and the local isometry are instantiated for the identity chart `sphereChart`.
- **Dimension `0`.** On the one-point flow, the local isometry is instantiated for the
  `0`-dimensional chart `onePointChart`.
- **Abstract consumers** on an arbitrary metric flow: positivity of pulled-back vectors; the
  Riemannian distance `riemannianEDistOf` of the slice metric, compared with chart distances near
  a chart point; the factorization lemma for FB-5b applied to a slice map.
-/

open Set Filter Topology Manifold Bundle
open DifferentialGeometry RicciFlow.Geometry Bamler.MetricFlow
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow.SliceMetricExamples

universe u

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **Non-vacuity in dimension `2`, the pullback identity applied**: on the shrinking round
sphere, the slice metric at time `t < 0` pulled back by the slice map of the identity chart is
the chart metric at time `t`. -/
example (t : Iio (0 : ℝ)) (p : sphereChart.Carrier) (v w : TangentSpace (𝓡 sphereChart.dim) p) :
    (SliceManifold.metric sphereFlow t 2).inner
      (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl p)
      (mfderiv (𝓡 sphereChart.dim) (𝓡 2)
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl) p v)
      (mfderiv (𝓡 sphereChart.dim) (𝓡 2)
        (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl) p w) =
      (sphereChart.metric t).inner p v w :=
  sphereChart.inner_sliceMetric_toSliceManifold _ _ p v w

/-- On the shrinking round sphere, the slice map of the identity chart is a local isometry from
the chart metric to the slice metric. -/
example (t : Iio (0 : ℝ)) :
    localPullMetric (SliceManifold.metric sphereFlow t 2)
      (sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl)
      (sphereChart.isLocalDiffeomorph_toSliceManifold _ _) = sphereChart.metric t :=
  sphereChart.localPullMetric_sliceMetric _ _

/-- **The slice metric of the shrinking round sphere is not vacuous**: at every time `t < 0` there
are a point of `SliceManifold sphereFlow t 2` and a tangent vector of positive length. -/
example (t : Iio (0 : ℝ)) : ∃ (z : SliceManifold sphereFlow t 2) (u : TangentSpace (𝓡 2) z),
    0 < (SliceManifold.metric sphereFlow t 2).inner z u u := by
  obtain ⟨p, hp⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).2 zero_le_one
  have hu : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
  exact ⟨sphereChart.toSliceManifold (n := 2) (mem_openTimes_sphereChart t) rfl ⟨p, hp⟩, _,
    (SliceManifold.metric sphereFlow t 2).pos _ _ hu⟩

end Sphere

section OnePoint

open SliceManifoldExamples

/-- **Dimension `0`**: the slice map of `onePointChart` is a local isometry onto the
`0`-dimensional slice manifold of the one-point flow. -/
example (t : ℝ) :
    localPullMetric (SliceManifold.metric (onePoint (univ : Set ℝ)) t 0)
      (onePointChart.toSliceManifold (n := 0) (mem_openTimes_onePointChart t) rfl)
      (onePointChart.isLocalDiffeomorph_toSliceManifold _ _) = onePointChart.metric t :=
  onePointChart.localPullMetric_sliceMetric _ _

end OnePoint

section Abstract

variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : ℝ} {n : ℕ}

/-- **Consumer: pulled-back vectors have positive length.** -/
example (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier)
    (v : TangentSpace (𝓡 φ.dim) a) (hv : v ≠ 0) :
    0 < (SliceManifold.metric F t n).inner (φ.toSliceManifold ht hn a)
      (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a v)
      (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a v) := by
  rw [φ.inner_sliceMetric_toSliceManifold ht hn a v v]
  exact (φ.metric t).pos a v hv

/-- **Consumer: Riemannian distance of the slice metric.** The slice-metric distance from a
chart point to a point of a slice-metric ball inside the chart image bounds the chart distance to
its preimage (here with equality, `exists_riemannianEDistOf_sliceMetric_eq`). -/
example (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier) {ρ : ℝ}
    (hball : riemannianBallOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a) ρ ⊆
      range (φ.toSliceManifold ht hn))
    {p : SliceManifold F t n}
    (hp : riemannianEDistOf (SliceManifold.metric F t n) (φ.toSliceManifold ht hn a) p <
      ENNReal.ofReal ρ) :
    ∃ w : φ.Carrier, φ.toSliceManifold ht hn w = p ∧
      riemannianEDistOf (φ.metric t) a w < ENNReal.ofReal ρ := by
  obtain ⟨w, hw, hd⟩ := φ.exists_riemannianEDistOf_sliceMetric_eq ht hn a hball hp
  exact ⟨w, hw, hd ▸ hp⟩

/-- **Consumer: the distance of the slice metric from a point to itself vanishes.** -/
example (z : SliceManifold F t n) : riemannianEDistOf (SliceManifold.metric F t n) z z = 0 :=
  riemannianEDistOf_self _ z

/-- **Consumer: the factorization lemma for FB-5b**, applied to a slice map composed with the
identity: the pullback of the slice metric by `ι_φ` is `g'_{φ,t}`. -/
example (φ : F.RegularChart) (ht : t ∈ φ.openTimes) (hn : φ.dim = n) (a : φ.Carrier)
    (v w : TangentSpace (𝓡 φ.dim) a) :
    (localPullMetric (SliceManifold.metric F t n) (φ.toSliceManifold ht hn)
      (φ.isLocalDiffeomorph_toSliceManifold ht hn)).inner a v w =
        (φ.metric t).inner a v w := by
  have h := φ.inner_localPullMetric_sliceMetric_of_eventuallyEq ht hn
    (φ.isLocalDiffeomorph_toSliceManifold ht hn) (θ := id) (x := a) (EventuallyEq.refl _ _)
    mdifferentiableAt_id v w
  simpa only [id, mfderiv_id, ContinuousLinearMap.id_apply] using h

end Abstract

end Bamler.MetricFlow.SliceMetricExamples

end
