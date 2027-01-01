import RicciFlow.CheegerNaber2015.CodimensionTwo.DiskEstimates.Distances
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Collar
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.ComparisonLimit

/-! The length metric of any uniformly elliptic embedded coordinate disk on its interior. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius
variable {n : ℕ}
local notation "E" => Coordinates n

/-- For a smooth embedded disk, the quadratic length distance in the parameter ball equals
the ambient manifold distance well inside. Only the two actual metric stretch bounds enter. -/
theorem embedded_disk_quadraticLengthEDist_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {D : PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞}
    {r s m L : ℝ} (hs : 0 < s) (hsr : s < r) (hD : ball 0 r ⊆ D.source)
    (hE : IsUniformlyEllipticOn g D (ball 0 r) m L) (z w : coordinateBall n s)
    (hz : L * ‖z.val‖ < s * m / 3) (hw : L * ‖w.val‖ < s * m / 3) :
    quadraticLengthEDist (𝓡 n) (fun (u : coordinateBall n s) v =>
      pullbackMetricCoefficients g D u.val v v) z w = riemannianEDistOf g (D z.val) (D w.val) := by
  let K := coordinateBall n s
  have hK : (K : Set E) ⊆ D.source := (ball_subset_ball hsr.le).trans hD
  let T : TopologicalSpace.Opens M := ⟨D '' (K : Set E),image_opens_isOpen D hK⟩
  let G := PartialDiffeomorph.pullbackMetricOn D K hK g
  let e : K ≃ₘ⟮𝓡 n,𝓡 n⟯ T := PartialDiffeomorph.toOpensDiffeo D hK
  have hi : (fun (z : K) (v : TangentSpace (𝓡 n) z) => pullbackMetricCoefficients g D z.val v v) =
      fun z v => G.inner z v v :=
    funext fun z => funext fun v => (PartialDiffeomorph.pullbackMetricOn_inner D K hK g z v v).symm
  rw [hi,quadraticLengthEDist_inner]
  have he : riemannianEDistOf G z w = riemannianEDistOf (g.restrictOpen T) (e z) (e w) :=
    riemannianEDistOf_pullbackMetricCross (g.restrictOpen T) e z w
  rw [he]
  let c : ℝ≥0 := ⟨s*m,mul_nonneg hs.le hE.lower_pos.le⟩
  have hc : (c:ℝ≥0∞) = ENNReal.ofReal (s*m) :=
    (ENNReal.ofReal_eq_coe_nnreal c.property).symm
  have hc₃ : ((c / 3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (s * m / 3) :=
    (ENNReal.ofReal_eq_coe_nnreal (c/3 : ℝ≥0).property).symm
  have hball : {q | riemannianEDistOf g (D 0) q < c} ⊆ T := by
    rw [hc]
    exact embedded_disk_contains_ball hs hsr hD hE
  have hnear (u : K) (hu : L * ‖u.val‖ < s * m / 3) :
      riemannianEDistOf g (D 0) (e u) < (c/3 : ℝ≥0) := by
    have hd := embedded_disk_edist_le hD hE (mem_ball_self (hs.trans hsr))
      (ball_subset_ball hsr.le u.property)
    rw [edist_dist,dist_zero_left,←ENNReal.ofReal_mul hE.upper_nonneg] at hd
    rw [hc₃]
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (div_pos (mul_pos hs hE.lower_pos) (by norm_num))).mpr hu)
  exact Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_ball_subset
    g T (D 0) c hball (e z) (e w) (hnear _ hz) (hnear _ hw)

end DifferentialGeometry.FourManifold
