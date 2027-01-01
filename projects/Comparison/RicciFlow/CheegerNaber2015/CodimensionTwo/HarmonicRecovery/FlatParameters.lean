import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicRecovery.ParameterChart
import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.ModelChart
import RicciFlow.CheegerNaber2015.CodimensionTwo.DistanceCoordinates.LocalIsometry
import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.SimplyConnected

/-! Smoothness and the metric differential of prescribed Euclidean comparison coordinates. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem exists_smooth_euclidean_parameter_isometry {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))]
    {r s a m : ℝ} (ha : 0 < a) (has : a < s) (hsr : s < r) (hm : 0 < m)
    (G : C(coordinateBall n r, MetricCoefficients n)) (hS : ∀ z v w, G z v w = G z w v)
    (hE : ∀ z v, m ^ 2 * ‖v‖ ^ 2 ≤ G z v v)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (limitEntry G i j) (ball 0 r))
    (F : closedBall (0 : Euc n) a → Euc n) (hF : Continuous F)
    (hd : ∀ z w, edist (F z) (F w) =
      coefficientEDist G hsr.le (innerParameter has z) (innerParameter has w)) :
    ∃ e : OpenPartialHomeomorph (Euc n) (Euc n), e.source = ball (0 : Euc n) a ∧
      (∀ z : closedBall (0 : Euc n) a, z.val ∈ ball (0 : Euc n) a → e z = F z) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ∀ x (hx : x ∈ ball (0 : Euc n) a) (v w : Euc n),
        ⟪fderiv ℝ e x v, fderiv ℝ e x w⟫ = G ⟨x, ball_subset_ball (has.trans hsr).le hx⟩ v w := by
  have hi : Function.Injective F := by
    intro z w h
    have hh := edist_le_inv_mul_coefficientEDist hsr.le G hm hE (innerParameter has z)
      (innerParameter has w)
    rw [← hd, h, edist_self, mul_zero] at hh
    exact Subtype.ext (edist_le_zero.mp hh)
  obtain ⟨e, he, heF⟩ := exists_parameter_chart_of_injective_closedBall_map F hF hi
  have hP (z : coordinateBall n r) (v : Euc n) (hv : v ≠ 0) : 0 < G z v v :=
    (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hE z v)
  obtain ⟨gr, hgr⟩ := exists_coefficientMetric G (le_refl r) hS hP hQ
  obtain ⟨g, _, _, hg⟩ := exists_complete_metric_extension_of_lower_bound (coordinateBall n r) gr
    (ha.trans has) (show s < (s + r) / 2 by linarith) (sq_pos_of_pos hm)
    (closedBall_subset_ball (show (s + r) / 2 < r by linarith)) (fun z v => by
      rw [hgr z v v]; exact hE z v)
  let O := coordinateBall n s
  have hg' : IsCoefficientMetric G hsr.le (g.restrictOpen O) := by
    intro z v w
    have hz : ‖(z : Euc n)‖ ≤ s := (mem_ball_zero_iff.mp z.property).le
    exact (hg z hz v w).trans (hgr _ v w)
  let H := standardEuclideanMetric (Euc n)
  have hnear (x : Euc n) (hx : x ∈ ball 0 a) : ∃ V ∈ 𝓝 x, ∀ z ∈ V, ∀ w ∈ V,
      riemannianEDistOf H (e z) (e w) = riemannianEDistOf g z w := by
    obtain ⟨W, hW, hdist⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
      g O ⟨x, ball_subset_ball has.le hx⟩
    refine ⟨W ∩ ball 0 a, inter_mem hW (isOpen_ball.mem_nhds hx), fun z hz w hw => ?_⟩
    let z' : closedBall (0 : Euc n) a := ⟨z, ball_subset_closedBall hz.2⟩
    let w' : closedBall (0 : Euc n) a := ⟨w, ball_subset_closedBall hw.2⟩
    rw [show riemannianEDistOf H (e z) (e w) = edist (e z) (e w) from
      riemannianEDistOf_standardEuclideanMetric _ _, heF z' hz.2, heF w' hw.2, hd,
      ← hg'.riemannianEDistOf_eq]
    exact hdist _ _ hz.1 hw.1
  have hsm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := by
    intro x hx
    obtain ⟨V, hV, hh⟩ := hnear x (he ▸ hx)
    exact (contMDiffAt_of_local_riemannianEDistOf_eq g H e hx hV hh).contMDiffWithinAt
  refine ⟨e, he, heF, contMDiffOn_iff_contDiffOn.mp hsm, fun x hx v w => ?_⟩
  obtain ⟨V, hV, hh⟩ := hnear x hx
  have hD := inner_mfderiv_of_local_riemannianEDistOf_eq g H e (he.symm ▸ hx) hV hh v w
  have hxs : x ∈ O := ball_subset_ball has.le hx
  have h' := hg x (mem_ball_zero_iff.mp hxs).le v w
  rw [mfderiv_eq_fderiv] at hD
  exact hD.trans (h'.trans (hgr _ v w))

end DifferentialGeometry.HarmonicRadius
