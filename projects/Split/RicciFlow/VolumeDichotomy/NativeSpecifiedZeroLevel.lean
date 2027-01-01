/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalNativeSliceGeometry
import RicciFlow.VolumeDichotomy.ProductZeroSectionDistance
import RicciFlow.VolumeDichotomy.MetricProductBusemann

/-! # Native product zero sections realize the specified Gaussian factor

No auxiliary metric or distance identification on the smooth factor is assumed.
The distance law follows from the actual native slice and the product metric.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The zero section of an actual native product is the specified factor,
with its actual intrinsic q-distance and the explicit first-coordinate map. -/
theorem InteriorGaussianSplit.exists_native_specified_zero_level_equiv
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial) (t : Iio h) (p : F.Slice t)
    (hdim : ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : F.IsIntrinsicAt t)
    {E H : Type*} {N : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (q : SmoothRiemannianMetric I N)
    (Φ : (N × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), 𝓡 4⟯ SliceManifold F t 4)
    (hprod : Diffeomorph.pullbackMetricCross (SliceManifold.metric F t 4) Φ =
      q.prod (euclideanMetric (E := ℝ)))
    (hcoordinate : ∀ (n : N) (z : ℝ), L.nativeSliceCoordinate t (Φ (n, z)) = z) :
    ∃ e : N ≃ L.factor.Slice t,
      (∀ n, e n = ((L.identify t).symm
        (SliceManifold.toSlice t.2 (Φ (n, 0)))).ofLp.1) ∧
      ∀ x y, edist (e x) (e y) = riemannianEDistOf q x y := by
  let R := goodSliceRealization F ordConnected_Iio hin t.2 4 p hdim hint
  let j := R.identify
  let f : N → L.factor.Slice t := fun n => ((L.identify t).symm (j (Φ (n, 0)))).ofLp.1
  have hc (n : N) (z : ℝ) : ((L.identify t).symm (j (Φ (n, z)))).ofLp.2 = z :=
    hcoordinate n z
  have hi : Function.Injective f := by
    intro n m hnm
    have he : (L.identify t).symm (j (Φ (n, 0))) =
        (L.identify t).symm (j (Φ (m, 0))) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext hnm ((hc n 0).trans (hc m 0).symm)
    exact congrArg Prod.fst (Φ.injective (j.injective ((L.identify t).symm.injective he)))
  have hs : Function.Surjective f := by
    intro y
    let w := Φ.symm (j.symm ((L.identify t) (WithLp.toLp 2 (y, 0))))
    have hw : j (Φ (w.1, w.2)) = (L.identify t) (WithLp.toLp 2 (y, 0)) := by
      change j (Φ (Φ.symm (j.symm ((L.identify t) (WithLp.toLp 2 (y, 0)))))) = _
      exact (congrArg j (Φ.apply_symm_apply _)).trans (j.apply_symm_apply _)
    have hw0 : w.2 = 0 := by
      have he := hc w.1 w.2
      rw [hw, (L.identify t).symm_apply_apply] at he
      exact he.symm
    refine ⟨w.1, ?_⟩
    change ((L.identify t).symm (j (Φ (w.1, 0)))).ofLp.1 = y
    rw [← hw0, hw, (L.identify t).symm_apply_apply]
  let e := Equiv.ofBijective f ⟨hi, hs⟩
  refine ⟨e, fun _ => rfl, ?_⟩
  intro x y
  have hp := withLp_prod_dist_sq
    ((L.identify t).symm (j (Φ (x, 0)))) ((L.identify t).symm (j (Φ (y, 0))))
  rw [hc x 0, hc y 0, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    (L.identify t).symm.isometry.dist_eq] at hp
  have hd : dist (f x) (f y) = dist (j (Φ (x, 0))) (j (Φ (y, 0))) := by
    nlinarith [dist_nonneg (x := f x) (y := f y),
      dist_nonneg (x := j (Φ (x, 0))) (y := j (Φ (y, 0)))]
  calc
    edist (e x) (e y) = edist (j (Φ (x, 0))) (j (Φ (y, 0))) := by
      change edist (f x) (f y) = _
      rw [edist_dist, edist_dist, hd]
    _ = riemannianEDistOf (SliceManifold.metric F t 4) (Φ (x, 0)) (Φ (y, 0)) :=
      R.edist_eq _ _
    _ = riemannianEDistOf (Diffeomorph.pullbackMetricCross
        (SliceManifold.metric F t 4) Φ) (x, 0) (y, 0) :=
      (edistOf_pullbackMetricCross (SliceManifold.metric F t 4) Φ (x, 0) (y, 0)).symm
    _ = riemannianEDistOf q x y := by
      rw [hprod, riemannianEDistOf_prod_same_snd]

end RicciFlow.VolumeDichotomy
