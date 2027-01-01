import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothCoefficients.RicciFlat
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Realization
import DifferentialGeometry.Geometry.Metric.Construction.CompleteExtension
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! Exact metric charts for the smooth local models in the Ricci-flat blowup. -/
noncomputable section
open Set Manifold Metric Filter
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Curvature
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A metric neighborhood with precisely the distances of a smooth Riemannian model.
The model metric is globally defined on Euclidean parameter space; only its
restriction to the displayed target neighborhood enters the geometry. -/
structure RiemannianModelChart (n : ℕ) {Z : Type*} [MetricSpace Z] (p : Z) where
  chart : OpenPartialHomeomorph Z (Euc n)
  mem_source : p ∈ chart.source
  modelMetric : SmoothRiemannianMetric (𝓡 n) (Euc n)
  distance : ∀ x ∈ chart.source, ∀ y ∈ chart.source,
    riemannianEDistOf modelMetric (chart x) (chart y) = edist x y

/-- Make a chart on ambient spaces from a homeomorphism of two open subsets. -/
private theorem openPartialHomeomorph_of_open_subtypes {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (U : TopologicalSpace.Opens X)
    (V : TopologicalSpace.Opens Y) (f : U ≃ₜ V) (p : U) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = U ∧ e.target = V ∧
      ∀ x : U, e x = (f x : Y) := by
  let j := U.openPartialHomeomorphSubtypeCoe ⟨p⟩
  let k := V.openPartialHomeomorphSubtypeCoe ⟨f p⟩
  let e := (j.symm.transHomeomorph f).trans k
  have hsrc : e.source = U := by simp [e, j, k]
  have htgt : e.target = V := by simp [e, j, k]
  refine ⟨e, hsrc, htgt, fun x => ?_⟩
  change (f (j.symm (x : X)) : Y) = _
  have hx : j.symm (x : X) = x := j.left_inv (show x ∈ j.source from mem_univ _)
  rw [hx]

namespace HarmonicRadius
open Geometry.Riemannian Tensor.Coordinates

/-- A smooth coefficient chart with the weak Ricci equation gives an actual distance chart
in a smooth Ricci-flat model, after shrinking around the base point. -/
theorem MetricCoefficientChart.exists_ricciFlat_modelChart {n : ℕ} {r s ρ m : ℝ}
    {G : C(coordinateBall n r, MetricCoefficients n)} {Z : Type*} [MetricSpace Z]
    {p : Z} {hsr : s ≤ r} (C : MetricCoefficientChart G hsr p ρ)
    (hs : 0 < s) (hgap : s < r) (hm : 0 < m)
    (hS : ∀ z v w, G z v w = G z w v)
    (hE : ∀ z v, m ^ 2 * ‖v‖ ^ 2 ≤ G z v v)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (limitEntry G i j) (ball 0 r)) (hW : IsWeaklyRicciFlat G) :
    ∃ A : RiemannianModelChart n p, A.chart p = 0 ∧
      ∀ z ∈ A.chart.target, ricciTensor A.modelMetric z = 0 := by
  have hP (z : coordinateBall n r) (v : Euc n) (hv : v ≠ 0) : 0 < G z v v :=
    (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hE z v)
  obtain ⟨gr, hgr⟩ := exists_coefficientMetric G (le_refl r) hS hP hQ
  obtain ⟨g, _, _, hg⟩ := exists_complete_metric_extension_of_lower_bound (coordinateBall n r) gr
    hs (show s < (s + r) / 2 by linarith) (sq_pos_of_pos hm)
    (closedBall_subset_ball (show (s + r) / 2 < r by linarith)) (fun z v => by
      rw [hgr z v v]; exact hE z v)
  have hg' : IsCoefficientMetric G hsr (g.restrictOpen (coordinateBall n s)) := by
    intro z v w
    have hz : ‖(z : Euc n)‖ ≤ s := by
      have := z.property
      simpa only [coordinateBall, TopologicalSpace.Opens.mem_mk, mem_ball, dist_zero_right]
        using (show dist (z : Euc n) 0 < s from this).le
    exact (hg z hz v w).trans (hgr _ v w)
  have hRic (z : coordinateBall n s) : ricciTensor g (z : Euc n) = 0 := by
    have h0 := hg'.ricciTensor_eq_zero (fun i j => (hQ i j).mono (ball_subset_ball hsr)) hW z
    ext v w
    have HH := DFunLike.congr_fun (DFunLike.congr_fun h0 v) w
    have H := ricciTensor_restrictOpen g (coordinateBall n s) z (v : Euc n) (w : Euc n)
    rw [h0, mfderiv_subtype_val] at H
    exact H.symm
  let U : TopologicalSpace.Opens Z := ⟨ball p ρ, isOpen_ball⟩
  have hp : p ∈ U := C.center ▸ (C.chart ⟨0, C.zero_mem⟩).property
  let f : U ≃ₜ C.source := C.chart.symm
  obtain ⟨e, heU, heV, he⟩ := openPartialHomeomorph_of_open_subtypes U C.source f ⟨p, hp⟩
  have hcent : e p = 0 := by
    rw [he ⟨p, hp⟩]
    change ((C.chart.symm ⟨p, hp⟩ : C.source) : Euc n) = 0
    have hh : (⟨p, hp⟩ : ball p ρ) = C.chart ⟨0, C.zero_mem⟩ := Subtype.ext C.center.symm
    rw [hh, C.chart.symm_apply_apply]
  let O := coordinateBall n s
  let zero : O := ⟨0, mem_ball_self hs⟩
  obtain ⟨W, hW0, hdist⟩ :=
    Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq g O zero
  obtain ⟨V, hVW, hV, hV0⟩ := _root_.mem_nhds_iff.mp hW0
  let E := (e.symm.restr V).symm
  have hsrc (x : Z) (hx : x ∈ E.source) : x ∈ e.source ∧ e x ∈ V := by
    exact ⟨hx.1, interior_subset hx.2⟩
  have hbase : p ∈ E.source := by
    change p ∈ (e.symm.restr V).target
    simp only [OpenPartialHomeomorph.restr_target, e.symm_target, e.symm_symm,
      hV.interior_eq, mem_inter_iff, mem_preimage, hcent]
    exact ⟨heU ▸ hp, hV0⟩
  refine ⟨⟨E, hbase, g, ?_⟩, hcent, ?_⟩
  · intro x hx y hy
    obtain ⟨hxE, hxV⟩ := hsrc x hx
    obtain ⟨hyE, hyV⟩ := hsrc y hy
    let X : U := ⟨x, by change x ∈ (U : Set Z); rwa [← heU]⟩
    let Y : U := ⟨y, by change y ∈ (U : Set Z); rwa [← heU]⟩
    let z : O := ⟨f X, C.source_subset (f X).property⟩
    let w : O := ⟨f Y, C.source_subset (f Y).property⟩
    have hh := C.distance (f X) (f Y)
    simp only [f, C.chart.apply_symm_apply] at hh
    change riemannianEDistOf g (e x) (e y) = edist x y
    rw [he X, he Y, ← hdist z w (hVW (he X ▸ hxV)) (hVW (he Y ▸ hyV)), hg'.riemannianEDistOf_eq]
    exact hh.symm
  · intro q hq
    have hq' : q ∈ e.target := hq.1
    exact hRic ⟨q, C.source_subset (heV ▸ hq')⟩

end HarmonicRadius
end DifferentialGeometry
