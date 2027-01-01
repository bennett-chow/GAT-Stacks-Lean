import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.RoundCone
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic
import RicciFlow.Geometry.Metric.Sphere.AngularDistance

/-! Recovery of the angular distance, including antipodal pairs, from the round link. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M]
    [ConnectedSpace M] [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]

/-- A midpoint for the finite, intrinsic Riemannian distance on a complete connected manifold. -/
theorem exists_intrinsic_distance_midpoint (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g) (x y : M) :
    ∃ z : M, (riemannianEDistOf g x z).toReal = (riemannianEDistOf g x y).toReal / 2 ∧
      (riemannianEDistOf g z y).toReal = (riemannianEDistOf g x y).toReal / 2 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  obtain ⟨γ, hγ⟩ := exists_constant_speed_path g hg x y
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hdist₀ : dist (0 : unitInterval) t = 1 / 2 := by change |0 - (1 / 2 : ℝ)| = _; norm_num
  have hdist₁ : dist t (1 : unitInterval) = 1 / 2 := by change |(1 / 2 : ℝ) - 1| = _; norm_num
  refine ⟨γ t, ?_, ?_⟩
  · change dist x (γ t) = dist x y / 2
    have H := hγ 0 t
    rw [γ.source, hdist₀] at H
    linarith
  · change dist (γ t) y = dist x y / 2
    have H := hγ t 1
    rw [γ.target, hdist₁] at H
    linarith

end DifferentialGeometry.Geometry.Riemannian
namespace Metric

/-- Truncating a metric at a positive cap cannot change it into a midpoint metric
of diameter at most that cap unless it was already equal to the midpoint metric. -/
theorem dist_eq_of_min_dist_eq_of_midpoints {Z : Type*} [MetricSpace Z] {c : ℝ} (hc : 0 < c)
    (D : Z → Z → ℝ) (hD : ∀ x y, min c (dist x y) = D x y)
    (hmid : ∀ x y, ∃ z, D x z = D x y / 2 ∧ D z y = D x y / 2)
    (x y : Z) : dist x y = D x y := by
  obtain ⟨z, hxz, hzy⟩ := hmid x y
  have hup := (hD x y).symm.trans_le (min_le_left ..)
  have hshort {a b : Z} (hab : D a b < c) : dist a b = D a b := by
    rw [← hD a b] at hab ⊢
    rcases lt_or_ge (dist a b) c with h | h
    · exact (min_eq_right h.le).symm
    · rw [min_eq_left h] at hab
      exact (lt_irrefl _ hab).elim
  have h₁ := hshort (show D x z < c by linarith)
  have h₂ := hshort (show D z y < c by linarith)
  have hlow := (hD x y).symm.trans_le (min_le_right ..)
  linarith [dist_triangle x z y]

namespace SplitCone.SmoothSurfaceLink
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open InnerProductGeometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : E₃) 1
private local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩

/-- The cone's unit chords determine the angular distance capped at π; intrinsic
roundness identifies it with the spherical angle of the corresponding unit directions. -/
theorem capped_dist_eq_angle (S : SmoothSurfaceLink n k Z) (hn : n = k + 3)
    (hgeo : ∀ a b : SplitCone k Z, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (e : Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²), (∀ z v w, (roundMetric (E := E₃) (n := 2)).inner (e z)
      (mfderiv (𝓡 2) (𝓡 2) e z v) (mfderiv (𝓡 2) (𝓡 2) e z w) = S.linkMetric.inner z v w) →
      ∀ z w, min Real.pi (dist z w) = angle (e z).val (e w).val := by
  let := S.linkAtlas
  let := S.linkManifold
  intro e he
  obtain ⟨G, _, hG⟩ := S.exists_roundCone_isometry hn hgeo e he
  intro z w
  let r : Ioi (0 : ℝ) := ⟨1, by norm_num [mem_Ioi]⟩
  let η (a : Z) := AngularSphere.unitSphereHomeomorph (e a)
  have hh := G.dist_eq (.ray r z) (.ray r w)
  rw [hG, hG] at hh
  have hh' := (EuclideanCone.roundIsometryEquiv (E := E₃)).dist_eq (.ray r (η z)) (.ray r (η w))
  change dist (r.val • ((e z : S²) : E₃)) (r.val • ((e w : S²) : E₃)) = _ at hh'
  have hsq := congrArg (fun t : ℝ => t ^ 2) (hh.symm.trans hh')
  simp only [EuclideanCone.dist_ray_ray, coneDistance_sq (x := (r.val, z)) (y := (r.val, w))
    r.2.le r.2.le, coneDistance_sq (x := (r.val, η z)) (y := (r.val, η w)) r.2.le r.2.le,
    min_eq_right (AngularSphere.dist_le_pi _ _)] at hsq
  apply Real.strictAntiOn_cos.injOn (⟨le_min Real.pi_pos.le dist_nonneg, min_le_left ..⟩ :
    min Real.pi (dist z w) ∈ Icc 0 Real.pi) ⟨angle_nonneg .., angle_le_pi ..⟩
  change (1 : ℝ)^2 + 1^2 - 2 * 1 * 1 * Real.cos (min Real.pi (dist z w)) =
    1^2 + 1^2 - 2 * 1 * 1 * Real.cos (angle (e z).val (e w).val) at hsq
  linarith

/-- For a connected round link the original, untruncated metric is exactly its
intrinsic Riemannian metric. An intrinsic midpoint also handles antipodal pairs. -/
theorem edist_eq_intrinsic_of_round [ConnectedSpace Z] (S : SmoothSurfaceLink n k Z)
    (hn : n = k + 3)
    (hgeo : ∀ a b : SplitCone k Z, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (e : Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²), (∀ z v w, (roundMetric (E := E₃) (n := 2)).inner (e z)
      (mfderiv (𝓡 2) (𝓡 2) e z v) (mfderiv (𝓡 2) (𝓡 2) e z w) = S.linkMetric.inner z v w) →
      ∀ z w, edist z w = riemannianEDistOf S.linkMetric z w := by
  let := S.linkAtlas
  let := S.linkManifold
  intro e he
  have hp : Diffeomorph.pullbackMetricCross (roundMetric (E := E₃) (n := 2)) e =
      S.linkMetric := SmoothRiemannianMetric.ext_inner he
  let D (z w : Z) := (riemannianEDistOf S.linkMetric z w).toReal
  have hD (z w : Z) : min Real.pi (dist z w) = D z w := by
    rw [S.capped_dist_eq_angle hn hgeo e he z w]
    dsimp only [D]
    rw [← hp, riemannianEDistOf_pullbackMetricCross,
      riemannianEDistOf_roundMetric_eq_angle (by decide : 2 ≤ 2),
      ENNReal.toReal_ofReal (angle_nonneg ..)]
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨by simp⟩
  have hmid := exists_intrinsic_distance_midpoint S.linkMetric
    (RiemannianMetricComplete.of_compact _)
  intro z w
  rw [edist_dist, dist_eq_of_min_dist_eq_of_midpoints Real.pi_pos D hD hmid]
  exact ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)

end SplitCone.SmoothSurfaceLink
end Metric
