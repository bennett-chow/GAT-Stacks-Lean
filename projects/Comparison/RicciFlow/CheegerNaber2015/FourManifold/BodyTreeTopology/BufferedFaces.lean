import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCatalogue.Normalize
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedCollars.JointJets

/-! Metric bounds on the simultaneous buffered body from its genuine marked end functions. -/
noncomputable section
open Set Metric Manifold Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient.{0, 0} V 3} {g : SmoothRiemannianMetric (𝓡 4) M}

/-- Normalized distance to an end is its stored positive scale times the original distance. -/
theorem FixedModelBodyEnd.end_distance (h : FixedModelBodyEnd g Q) (x : M) :
    (riemannianEDistOf (scaleMetric (h.scale ^ 2) (sq_pos_of_pos h.scale_pos) g)
      x h.center).toReal = h.scale * (riemannianEDistOf g x h.center).toReal := by
  rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sqrt_sq h.scale_pos.le]

theorem FixedModelBodyEnd.keepInside_endRegion (h : FixedModelBodyEnd g Q) :
    (h.central .keepInside).endRegion =
      {x | 9 / 8 ≤ h.scale * (riemannianEDistOf g x h.center).toReal} := by
  ext x
  change (9/8 ≤ (riemannianEDistOf (scaleMetric (h.scale^2) (sq_pos_of_pos h.scale_pos) g)
    x h.center).toReal) ↔ _
  rw [h.end_distance x]
  rfl

theorem FixedModelBodyEnd.keepOutside_endRegion (h : FixedModelBodyEnd g Q) :
    (h.central .keepOutside).endRegion =
      {x | h.scale * (riemannianEDistOf g x h.center).toReal ≤ 15 / 8} := by
  ext x
  change ((riemannianEDistOf (scaleMetric (h.scale^2) (sq_pos_of_pos h.scale_pos) g)
    x h.center).toReal ≤ 15/8) ↔ _
  rw [h.end_distance x]
  rfl

/-- A retained point in a buffered core lies away from the center of each excised child.
This also covers points outside the relative support of its particular face. -/
theorem FixedModelBodyEnd.lower_distance_of_buffered_outer_face (h : FixedModelBodyEnd g Q)
    (x : M) (hx : (h.central .keepOutside).face x ≤ 3 / 32) :
    9 / 8 < h.scale * (riemannianEDistOf g x h.center).toReal := by
  by_contra! hsmall
  rw [← h.end_distance x] at hsmall
  have hh := h.clipped.inside x hsmall
  change ((3/2:ℝ)-7/4)⁻¹*(h.radius x-3/2) ≤ 3/32 at hx
  rw [hh] at hx
  norm_num at hx

/-- The outermost original collar bounds the whole buffered inward body. -/
theorem FixedModelBodyEnd.upper_distance_of_buffered_inner_face (h : FixedModelBodyEnd g Q)
    (x : M) (hx : (h.central .keepInside).face x ≤ 3 / 32) :
    h.scale * (riemannianEDistOf g x h.center).toReal < 15 / 8 := by
  by_contra! hlarge
  rw [← h.end_distance x] at hlarge
  have hh := h.clipped.outside x hlarge
  change ((3/2:ℝ)-5/4)⁻¹*(h.radius x-3/2) ≤ 3/32 at hx
  rw [hh] at hx
  norm_num at hx

/-- The common buffer retains the buffered side of every individual face. -/
theorem SeparatedBodyEnds.face_le_of_buffer {J X : Type*} [Fintype J] [TopologicalSpace X]
    {f : J → X → ℝ} (H : SeparatedBodyEnds f) {x : X} (hx : jointBodyCut f x ≤ 3 / 32)
    (j : J) : f j x ≤ 3 / 32 := by
  by_cases h : x ∈ tsupport (fun y => f j y+1)
  · exact (H.germ_at_end h).self_of_nhds ▸ hx
  · have hh := (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
    change f j x + 1 = 0 at hh
    linarith

/-- A separated marked body has a point on its genuine central cut, or everywhere when there
are no collars. This supplies nonemptiness of the body in the finite smooth catalogue. -/
theorem nonempty_buffered_body_of_separated_ends [T2Space M] [SigmaCompactSpace M]
    [ConnectedSpace M] {J : Type*} [Fintype J] (h : J → MarkedBodyEnd g)
    (hs : Pairwise fun i j => Disjoint (h i).endRegion (h j).endRegion) :
    {x | jointBodyCut (fun j => (h j).face) x ≤ 3 / 32}.Nonempty := by
  classical
  let H := separated_body_ends_of_regions h hs
  rcases isEmpty_or_nonempty J with hJ | hj
  · let := hJ
    exact ⟨Classical.choice (inferInstance : Nonempty M),by simp [jointBodyCut]; norm_num⟩
  let j : J := Classical.choice hj
  let v : Metric.sphere (0:V) 1 := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
  let q := (h j).Q.proj v
  let z := (h j).embedding (⟨(h j).level,show 0 < (h j).level by linarith [(h j).level_mem.1]⟩,q)
  have hz : (h j).face z = 0 := by
    change z ∈ {x | (h j).face x = 0}
    rw [(h j).zero_face]
    exact ⟨q,rfl⟩
  have hsup : z ∈ tsupport (fun x => (h j).face x+1) := subset_tsupport _ (by simp [hz])
  have hj := (H.germ_at_end hsup).self_of_nhds
  exact ⟨z,by change jointBodyCut _ z ≤ _; rw [hj,hz]; norm_num⟩

end DifferentialGeometry.FourManifold
