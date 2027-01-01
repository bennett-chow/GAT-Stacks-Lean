/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleObservation
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # A three-point pattern on plane factors and their reflected quotients

On the cover take a fixed link point and the Euclidean half-plane whose
first coordinate is nonnegative. Even after a simultaneous twist of the
link and a reflection in the first Euclidean coordinate this half-plane
embeds isometrically. The lower bound follows by lifting paths under the
Riemannian covering and projecting to the Euclidean factor.
-/
open Set Metric Real MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
noncomputable section
private abbrev V₂ := EuclideanSpace ℝ (Fin 2)
private abbrev v₂ (x y : ℝ) : V₂ := WithLp.toLp 2 ![x, y]

private theorem plane_dist (x y : V₂) :
    dist x y = √((x 0 - y 0)^2 + (x 1 - y 1)^2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- Every full-support metric probability containing an isometric Euclidean
half-plane sees the three-point window for every positive choice of width. -/
theorem measured_halfPlane_triangleWindow_positive
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : ProbabilityMeasure X) (hs : μ.toMeasure.support = univ) (D : ℝ≥0) (hD : 0 < D)
    (P : V₂ → X)
    (hd : ∀ u v : V₂, 0 ≤ u 0 → 0 ≤ v 0 → dist (P u) (P v) = dist u v) :
    0 < tripleDistanceProbe (triangleWindowTest D) 1 μ := by
  let s : ℝ := 4 * D / 3
  let p := v₂ 0 0
  let q := v₂ s 0
  let r := v₂ (s / 2) (√3 * s / 2)
  have hspos : 0 < s := by dsimp [s]; positivity
  have hp : 0 ≤ p 0 := le_rfl
  have hq : 0 ≤ q 0 := hspos.le
  have hr : 0 ≤ r 0 := div_nonneg hspos.le (by norm_num)
  have hv (a b c d : ℝ) : dist (v₂ a b) (v₂ c d) = √((a-c)^2+(b-d)^2) := plane_dist _ _
  have hdist : dist p q = s ∧ dist q r = s ∧ dist p r = s := by
    dsimp only [p, q, r]
    simp only [hv]
    have he : √(3 : ℝ) ^ 2 = 3 := by norm_num
    refine ⟨?_, ?_, ?_⟩ <;> apply (Real.sqrt_eq_iff_eq_sq (by positivity) hspos.le).mpr <;>
      ring_nf <;> rw [he] <;> ring
  apply tripleDistanceProbe_pos_of_pattern D 1 μ hs (P p, P q, P r)
  apply (triangleWindowTest_pos_iff ..).mpr
  simp only [tripleDistances, one_mul, hd _ _ hp hq, hd _ _ hq hr, hd _ _ hp hr,
    hdist.1, hdist.2.1, hdist.2.2, and_self]
  change 5 * (D : ℝ) / 4 < s ∧ s < 3 * (D : ℝ) / 2
  dsimp [s]
  constructor <;> linarith [show 0 < (D : ℝ) from hD]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₂ M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem plane_edistOf (u v : V₂) :
    riemannianEDistOf (euclideanMetric (E := V₂)) u v = edist u v :=
  (IsRiemannianManifold.out (I := 𝓘(ℝ, V₂)) u v).symm

/-- A Riemannian covering of a link times the Euclidean plane whose
deck maps preserve the second coordinate and the absolute first coordinate
preserves distances on a half-plane through any fixed link point. This
includes both the untwisted and the diagonally reflected two-sphere cylinders. -/
theorem folded_plane_cover_edist
    (g : SmoothRiemannianMetric (𝓡 2) M) (h : SmoothRiemannianMetric (𝓡 4) N)
    (p : M × V₂ → N) (hp : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, V₂)) (𝓡 4) ∞ p)
    (hcover : IsCoveringMap p)
    (hpull : localPullMetric h p hp = g.prod (euclideanMetric (E := V₂)))
    (hf : ∀ z w, p z = p w → |z.2 0| = |w.2 0| ∧ z.2 1 = w.2 1)
    (x : M) (u v : V₂) (hu : 0 ≤ u 0) (hv : 0 ≤ v 0) :
    riemannianEDistOf h (p (x,u)) (p (x,v)) = edist u v := by
  let G := g.prod (euclideanMetric (E := V₂))
  apply le_antisymm
  · have hh := Metric.edistOf_le_of_quad_of_localDiffeomorph G h p hp (c := 1) zero_lt_one (by
      intro z w
      rw [one_mul, ← localPullMetric_inner h p hp, hpull]) (x,u) (x,v)
    simpa only [G, Real.sqrt_one, ENNReal.ofReal_one, one_mul, riemannianEDistOf_prod_right,
      plane_edistOf] using hh
  · apply le_edistOf_of_coveringMap_localPullMetric G h hp hcover hpull (x,u) (p (x,v))
    intro w hw
    have hfin : edist u v ≤ edist u w.2 := by
      rw [edist_dist, edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [plane_dist, plane_dist]
      obtain ⟨hs, ht⟩ := hf w (x,v) hw
      change |w.2 0| = |v 0| at hs
      change w.2 1 = v 1 at ht
      rw [ht]
      apply Real.sqrt_le_sqrt
      apply add_le_add _ le_rfl
      have h₀ := abs_abs_sub_abs_le (u 0) (w.2 0)
      rw [hs, abs_of_nonneg hu, abs_of_nonneg hv] at h₀
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₀ 2
    rw [← plane_edistOf u w.2] at hfin
    exact hfin.trans (riemannianEDistOf_snd_le_prod g (euclideanMetric (E := V₂)) (x,u) w)

/-- Positive mass of the three-point window on a measured realization
of either product or folded cylindrical model with Euclidean rank two. -/
theorem measured_folded_plane_triangleWindow_positive
    (g : SmoothRiemannianMetric (𝓡 2) M) (h : SmoothRiemannianMetric (𝓡 4) N)
    (p : M × V₂ → N) (hp : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, V₂)) (𝓡 4) ∞ p)
    (hcover : IsCoveringMap p)
    (hpull : localPullMetric h p hp = g.prod (euclideanMetric (E := V₂)))
    (hf : ∀ z w, p z = p w → |z.2 0| = |w.2 0| ∧ z.2 1 = w.2 1) (x : M)
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (e : N → X) (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf h x y)
    (μ : ProbabilityMeasure X) (hs : μ.toMeasure.support = univ) (D : ℝ≥0) (hD : 0 < D) :
    0 < tripleDistanceProbe (triangleWindowTest D) 1 μ := by
  apply measured_halfPlane_triangleWindow_positive μ hs D hD (fun v => e (p (x,v)))
  intro u v hu hv
  rw [dist_edist, he, folded_plane_cover_edist g h p hp hcover hpull hf x u v hu hv, ← dist_edist]

end
end BryantBlueprint.SphericalEnd
