/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Analysis.Convex.ClippedDistance
import HarmonicMaps.Analysis.InnerProductSpace.ProjectionGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Affine-plane comparison and clipping in the same ball

The conditioned affine-image estimate retains actual vector windows and an
inner anchor; it does not assume that affine maps preserve round balls. -/

open Set Metric
noncomputable section
namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A local tube bound on a closed ball in an affine plane controls the normal
component of every direction of that plane. -/
theorem norm_normal_direction_le_of_infDist_le
    (P Q : AffineSubspace ℝ E) [Nonempty Q] [Q.direction.HasOrthogonalProjection]
    {a : E} (ha : a ∈ P) {r ε : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ (P : Set E) ∩ closedBall a r, infDist z (Q : Set E) ≤ ε)
    {v : E} (hv : v ∈ P.direction) :
    ‖Q.directionᗮ.starProjection v‖ ≤ (ε / r) * ‖v‖ := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := r / ‖v‖
  have ht : 0 < t := div_pos hr hvn
  have htr : t * ‖v‖ = r := div_mul_cancel₀ r hvn.ne'
  have hz : ‖t • v‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; exact htr
  have hplus : a + t • v ∈ (P : Set E) ∩ closedBall a r := by
    constructor
    · change a + t • v ∈ P
      simpa only [vadd_eq_add, add_comm] using
        P.vadd_mem_of_mem_direction (P.direction.smul_mem t hv) ha
    · simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hz, le_refl]
  have hminus : a - t • v ∈ (P : Set E) ∩ closedBall a r := by
    constructor
    · change a - t • v ∈ P
      simpa only [vadd_eq_add, neg_add_eq_sub] using
        P.vadd_mem_of_mem_direction (P.direction.neg_mem (P.direction.smul_mem t hv)) ha
    · simp only [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hz, le_refl]
  obtain ⟨b, hb⟩ := Classical.choice (inferInstance : Nonempty Q)
  have hp := h _ hplus
  have hm := h _ hminus
  rw [Q.infDist_eq_norm_starProjection_orthogonal hb] at hp hm
  have he : Q.directionᗮ.starProjection ((a + t • v) - b) -
      Q.directionᗮ.starProjection ((a - t • v) - b) =
      (2 * t) • Q.directionᗮ.starProjection v := by
    rw [mul_smul, two_smul]
    simp only [map_sub, map_add, map_smul]
    abel
  have hbound : (2 * t) * ‖Q.directionᗮ.starProjection v‖ ≤ 2 * ε := by
    calc
      _ = ‖(2 * t) • Q.directionᗮ.starProjection v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ ‖Q.directionᗮ.starProjection ((a + t • v) - b)‖ +
          ‖Q.directionᗮ.starProjection ((a - t • v) - b)‖ := by rw [← he]; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr).mpr
  calc
    _ = (t * ‖Q.directionᗮ.starProjection v‖) * ‖v‖ := by
      rw [mul_assoc, mul_comm _ ‖v‖, ← mul_assoc, htr, mul_comm]
    _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith [hbound]) hvn.le

private theorem full_infDist_le_of_clipped_bound {α : Type*} [PseudoMetricSpace α]
    {P Q : Set α} {x z : α} {R ε : ℝ} (hε : 0 ≤ ε)
    (hH : hausdorffEDist (P ∩ ball x R) (Q ∩ ball x R) ≤ ENNReal.ofReal ε)
    (hz : z ∈ P ∩ ball x R) : infDist z Q ≤ ε := by
  have h := (infEDist_anti (s := Q ∩ ball x R) inter_subset_left).trans
    ((infEDist_le_hausdorffEDist_of_mem hz).trans hH)
  simpa only [infDist, ENNReal.toReal_ofReal hε] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Clipped Hausdorff comparison controls the angle of affine directions if
the first plane has a point in the concentric half-radius ball. -/
theorem norm_normal_direction_le_of_hausdorffEDist_le
    (P Q : AffineSubspace ℝ E) [Nonempty Q] [Q.direction.HasOrthogonalProjection]
    {x a : E} {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (ha : a ∈ (P : Set E) ∩ ball x (R / 2))
    (hH : hausdorffEDist ((P : Set E) ∩ ball x R) ((Q : Set E) ∩ ball x R) ≤
      ENNReal.ofReal ε) {v : E} (hv : v ∈ P.direction) :
    ‖Q.directionᗮ.starProjection v‖ ≤ (2 * ε / R) * ‖v‖ := by
  have h := P.norm_normal_direction_le_of_infDist_le Q ha.1 (half_pos hR)
    (ε := ε) (fun z hz => full_infDist_le_of_clipped_bound hε hH ⟨hz.1, by
      have hd := dist_triangle z a x
      have hza : dist z a ≤ R / 2 := hz.2
      have hax : dist a x < R / 2 := ha.2
      change dist z x < R
      linarith⟩) hv
  convert h using 1
  ring

/-- Two clipped affine planes with points in the inner half ball have close
orthogonal projections onto their directions. The dimensions need not be
assumed equal. -/
theorem norm_starProjection_sub_le_of_hausdorffEDist_le
    (P Q : AffineSubspace ℝ E)
    [P.direction.HasOrthogonalProjection] [Q.direction.HasOrthogonalProjection]
    {x a b : E} {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (ha : a ∈ (P : Set E) ∩ ball x (R / 2))
    (hb : b ∈ (Q : Set E) ∩ ball x (R / 2))
    (hH : hausdorffEDist ((P : Set E) ∩ ball x R) ((Q : Set E) ∩ ball x R) ≤
      ENNReal.ofReal ε) :
    ‖P.direction.starProjection - Q.direction.starProjection‖ ≤ 4 * ε / R := by
  let : Nonempty P := ⟨⟨a, ha.1⟩⟩
  let : Nonempty Q := ⟨⟨b, hb.1⟩⟩
  have h := P.direction.norm_starProjection_sub_le_of_normal_bounds Q.direction
    (by positivity : 0 ≤ 2 * ε / R) (by positivity : 0 ≤ 2 * ε / R)
    (fun _ hv => P.norm_normal_direction_le_of_hausdorffEDist_le Q hR hε ha hH hv)
    (fun _ hv => Q.norm_normal_direction_le_of_hausdorffEDist_le P hR hε hb
      (by rwa [hausdorffEDist_comm]) hv)
  convert h using 1
  ring

/-- A clipped Hausdorff bound gives a full-plane distance bound at arbitrary
points of the first plane, with explicit linear growth away from its anchor. -/
theorem infDist_le_of_clipped_hausdorffEDist_le
    (P Q : AffineSubspace ℝ E) [Nonempty Q] [Q.direction.HasOrthogonalProjection]
    {x a z : E} {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (ha : a ∈ (P : Set E) ∩ ball x (R / 2))
    (hH : hausdorffEDist ((P : Set E) ∩ ball x R) ((Q : Set E) ∩ ball x R) ≤
      ENNReal.ofReal ε) (hz : z ∈ P) :
    infDist z (Q : Set E) ≤ ε + (2 * ε / R) * dist z a := by
  obtain ⟨b, hb⟩ := Classical.choice (inferInstance : Nonempty Q)
  have haR : a ∈ ball x R := ball_subset_ball (by linarith) ha.2
  have hoff := full_infDist_le_of_clipped_bound hε hH ⟨ha.1, haR⟩
  have hdir := P.norm_normal_direction_le_of_hausdorffEDist_le Q hR hε ha hH
    (P.vsub_mem_direction hz ha.1)
  rw [Q.infDist_eq_norm_starProjection_orthogonal hb] at hoff ⊢
  have hid : z - b = (z - a) + (a - b) := by abel
  rw [hid, map_add]
  calc
    _ ≤ ‖Q.directionᗮ.starProjection (z - a)‖ +
        ‖Q.directionᗮ.starProjection (a - b)‖ := norm_add_le _ _
    _ ≤ (2 * ε / R) * ‖z - a‖ + ε := add_le_add hdir hoff
    _ = _ := by rw [dist_eq_norm]; ring

/-- The distance to a clipped affine plane is controlled by the distance to
its full plane if an inner point is available. -/
theorem infDist_inter_ball_le_four_mul_infDist
    (Q : AffineSubspace ℝ E) [Nonempty Q] [Q.direction.HasOrthogonalProjection]
    {x b z : E} {R : ℝ} (hR : 0 < R)
    (hb : b ∈ (Q : Set E) ∩ closedBall x (R / 2)) (hz : z ∈ ball x R) :
    infDist z ((Q : Set E) ∩ ball x R) ≤ 4 * infDist z (Q : Set E) := by
  obtain ⟨w, hw, hd⟩ := Q.convex.exists_mem_inter_ball_dist_le hR hb hz
    (EuclideanGeometry.orthogonalProjection_mem (s := Q) z)
  have h := (infDist_le_dist_of_mem hw).trans hd
  simpa only [EuclideanGeometry.dist_orthogonalProjection_eq_infDist] using h

/-- Restrict a Hausdorff comparison to a smaller ball. The loss is at most
four when both planes meet the inner half of the smaller ball. -/
theorem hausdorffEDist_inter_ball_le_of_subset
    (P Q : AffineSubspace ℝ E)
    [P.direction.HasOrthogonalProjection] [Q.direction.HasOrthogonalProjection]
    {x y a b : E} {r s ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (ha : a ∈ (P : Set E) ∩ ball x (r / 2))
    (hb : b ∈ (Q : Set E) ∩ ball x (r / 2))
    (hball : ball x r ⊆ ball y s)
    (hH : hausdorffEDist ((P : Set E) ∩ ball y s) ((Q : Set E) ∩ ball y s) ≤
      ENNReal.ofReal ε) :
    hausdorffEDist ((P : Set E) ∩ ball x r) ((Q : Set E) ∩ ball x r) ≤
      ENNReal.ofReal (4 * ε) := by
  let : Nonempty P := ⟨⟨a, ha.1⟩⟩
  let : Nonempty Q := ⟨⟨b, hb.1⟩⟩
  have hside (P Q : AffineSubspace ℝ E) [Nonempty Q]
      [Q.direction.HasOrthogonalProjection] {b : E}
      (hb : b ∈ (Q : Set E) ∩ ball x (r / 2))
      (hH : hausdorffEDist ((P : Set E) ∩ ball y s) ((Q : Set E) ∩ ball y s) ≤
        ENNReal.ofReal ε) (z : E) (hz : z ∈ (P : Set E) ∩ ball x r) :
      infEDist z ((Q : Set E) ∩ ball x r) ≤ ENNReal.ofReal (4 * ε) := by
    have hfull := full_infDist_le_of_clipped_bound hε hH ⟨hz.1, hball hz.2⟩
    have hclip := Q.infDist_inter_ball_le_four_mul_infDist hr
      ⟨hb.1, mem_closedBall.mpr (mem_ball.mp hb.2).le⟩ hz.2
    have hne : ((Q : Set E) ∩ ball x r).Nonempty :=
      ⟨b, hb.1, ball_subset_ball (by linarith) hb.2⟩
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) (by positivity)).mpr
      (hclip.trans (mul_le_mul_of_nonneg_left hfull (by norm_num)))
  exact hausdorffEDist_le_of_infEDist (hside P Q hb hH)
    (hside Q P ha (by rwa [hausdorffEDist_comm]))

/-- Transport a clipped Hausdorff comparison between different centers and
radii. Both planes must meet the corresponding inner half balls. -/
theorem hausdorffEDist_inter_ball_le_of_hausdorffEDist_inter_ball_le
    (P Q : AffineSubspace ℝ E)
    [P.direction.HasOrthogonalProjection] [Q.direction.HasOrthogonalProjection]
    {x y a b c d : E} {r s ε : ℝ} (hr : 0 < r) (hs : 0 < s) (hε : 0 ≤ ε)
    (ha : a ∈ (P : Set E) ∩ ball y (s / 2))
    (hb : b ∈ (Q : Set E) ∩ ball y (s / 2))
    (hc : c ∈ (P : Set E) ∩ ball x (r / 2))
    (hd : d ∈ (Q : Set E) ∩ ball x (r / 2))
    (hH : hausdorffEDist ((P : Set E) ∩ ball y s) ((Q : Set E) ∩ ball y s) ≤
      ENNReal.ofReal ε) :
    hausdorffEDist ((P : Set E) ∩ ball x r) ((Q : Set E) ∩ ball x r) ≤
      ENNReal.ofReal (8 * (1 + (r + dist x y) / s) * ε) := by
  let : Nonempty P := ⟨⟨a, ha.1⟩⟩
  let : Nonempty Q := ⟨⟨b, hb.1⟩⟩
  have hside (P Q : AffineSubspace ℝ E) [Nonempty Q]
      [Q.direction.HasOrthogonalProjection] {a d : E}
      (ha : a ∈ (P : Set E) ∩ ball y (s / 2))
      (hd : d ∈ (Q : Set E) ∩ ball x (r / 2))
      (hH : hausdorffEDist ((P : Set E) ∩ ball y s) ((Q : Set E) ∩ ball y s) ≤
        ENNReal.ofReal ε) (z : E) (hz : z ∈ (P : Set E) ∩ ball x r) :
      infEDist z ((Q : Set E) ∩ ball x r) ≤
        ENNReal.ofReal (8 * (1 + (r + dist x y) / s) * ε) := by
    have hza : dist z a ≤ r + dist x y + s / 2 := by
      have h₁ := dist_triangle z x a
      have h₂ := dist_triangle x y a
      have hz' : dist z x < r := hz.2
      have ha' : dist a y < s / 2 := ha.2
      rw [dist_comm y a] at h₂
      linarith
    have hfull := P.infDist_le_of_clipped_hausdorffEDist_le Q hs hε ha hH hz.1
    have hclip := Q.infDist_inter_ball_le_four_mul_infDist hr
      ⟨hd.1, mem_closedBall.mpr (mem_ball.mp hd.2).le⟩ hz.2
    have hbd : infDist z ((Q : Set E) ∩ ball x r) ≤
        8 * (1 + (r + dist x y) / s) * ε := by
      calc
        _ ≤ 4 * (ε + (2 * ε / s) * dist z a) :=
          hclip.trans (mul_le_mul_of_nonneg_left hfull (by norm_num))
        _ ≤ 4 * (ε + (2 * ε / s) * (r + dist x y + s / 2)) := by gcongr
        _ = _ := by field_simp; ring
    have hne : ((Q : Set E) ∩ ball x r).Nonempty :=
      ⟨d, hd.1, ball_subset_ball (by linarith) hd.2⟩
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) (by positivity)).mpr hbd
  exact hausdorffEDist_le_of_infEDist (hside P Q ha hd hH)
    (hside Q P hb hc (by rwa [hausdorffEDist_comm]))


/-- Real Hausdorff-distance comparison between affine planes clipped at
different centers and scales. Inner intersections guarantee finiteness and
supply the margins needed for the clipping step. -/
theorem hausdorffDist_inter_ball_le_mul_hausdorffDist_inter_ball
    (P Q : AffineSubspace ℝ E)
    [P.direction.HasOrthogonalProjection] [Q.direction.HasOrthogonalProjection]
    {x y : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hPy : ((P : Set E) ∩ ball y (s / 2)).Nonempty)
    (hQy : ((Q : Set E) ∩ ball y (s / 2)).Nonempty)
    (hPx : ((P : Set E) ∩ ball x (r / 2)).Nonempty)
    (hQx : ((Q : Set E) ∩ ball x (r / 2)).Nonempty) :
    hausdorffDist ((P : Set E) ∩ ball x r) ((Q : Set E) ∩ ball x r) ≤
      8 * (1 + (r + dist x y) / s) *
        hausdorffDist ((P : Set E) ∩ ball y s) ((Q : Set E) ∩ ball y s) := by
  obtain ⟨a, ha⟩ := hPy
  obtain ⟨b, hb⟩ := hQy
  obtain ⟨c, hc⟩ := hPx
  obtain ⟨d, hd⟩ := hQx
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (s := (P : Set E) ∩ ball y s) (t := (Q : Set E) ∩ ball y s)
    ⟨a, ha.1, ball_subset_ball (by linarith) ha.2⟩
    ⟨b, hb.1, ball_subset_ball (by linarith) hb.2⟩
    (isBounded_ball.subset inter_subset_right) (isBounded_ball.subset inter_subset_right)
  have hH : hausdorffEDist ((P : Set E) ∩ ball y s) ((Q : Set E) ∩ ball y s) ≤
      ENNReal.ofReal (hausdorffDist ((P : Set E) ∩ ball y s) ((Q : Set E) ∩ ball y s)) := by
    rw [hausdorffDist, ENNReal.ofReal_toReal hfin]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hausdorffDist_nonneg)
    (P.hausdorffEDist_inter_ball_le_of_hausdorffEDist_inter_ball_le Q hr hs
      hausdorffDist_nonneg ha hb hc hd hH)

/-- Affine projection maps inherit both an offset and a direction bound from
clipped Hausdorff data. The estimate holds at every ambient point. -/
theorem dist_orthogonalProjection_le_of_hausdorffEDist_le
    (P Q : AffineSubspace ℝ E) [Nonempty P] [Nonempty Q]
    [P.direction.HasOrthogonalProjection] [Q.direction.HasOrthogonalProjection]
    {x a b : E} {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (ha : a ∈ (P : Set E) ∩ ball x (R / 2))
    (hb : b ∈ (Q : Set E) ∩ ball x (R / 2))
    (hH : hausdorffEDist ((P : Set E) ∩ ball x R) ((Q : Set E) ∩ ball x R) ≤
      ENNReal.ofReal ε) (z : E) :
    dist (EuclideanGeometry.orthogonalProjection P z : E)
      (EuclideanGeometry.orthogonalProjection Q z : E) ≤ ε + (4 * ε / R) * dist z a := by
  have hP (w : E) : (EuclideanGeometry.orthogonalProjection P w : E) =
      P.direction.starProjection (w - a) + a := by
    simpa only [Submodule.starProjection_apply, vsub_eq_sub, vadd_eq_add] using
      EuclideanGeometry.orthogonalProjection_apply_mem P ha.1 (p := w)
  have hQ (w : E) : (EuclideanGeometry.orthogonalProjection Q w : E) =
      Q.direction.starProjection (w - b) + b := by
    simpa only [Submodule.starProjection_apply, vsub_eq_sub, vadd_eq_add] using
      EuclideanGeometry.orthogonalProjection_apply_mem Q hb.1 (p := w)
  have hid : (EuclideanGeometry.orthogonalProjection P z : E) -
      (EuclideanGeometry.orthogonalProjection Q z : E) =
      (P.direction.starProjection - Q.direction.starProjection) (z - a) +
      (a - (EuclideanGeometry.orthogonalProjection Q a : E)) := by
    rw [hP, hQ, hQ]
    simp only [sub_apply, map_sub]
    abel
  have hoff := full_infDist_le_of_clipped_bound hε hH
    ⟨ha.1, ball_subset_ball (by linarith : R / 2 ≤ R) ha.2⟩
  have hgap := P.norm_starProjection_sub_le_of_hausdorffEDist_le Q hR hε ha hb hH
  rw [dist_eq_norm, hid]
  calc
    _ ≤ ‖(P.direction.starProjection - Q.direction.starProjection) (z - a)‖ +
        ‖a - (EuclideanGeometry.orthogonalProjection Q a : E)‖ := norm_add_le _ _
    _ ≤ (4 * ε / R) * ‖z - a‖ + ε := by
      apply add_le_add
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hgap (norm_nonneg _))
      · simpa only [← dist_eq_norm,
          EuclideanGeometry.dist_orthogonalProjection_eq_infDist] using hoff
    _ = _ := by rw [dist_eq_norm]; ring

end AffineSubspace

open Set Metric
noncomputable section
namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem dist_projections_le_of_gap_and_offset
    (P Q : AffineSubspace ℝ E) [Nonempty P] [Nonempty Q]
    [P.direction.HasOrthogonalProjection] [Q.direction.HasOrthogonalProjection]
    {z : E} {β γ : ℝ}
    (hgap : ‖P.direction.starProjection - Q.direction.starProjection‖ ≤ γ)
    (hoff : dist (EuclideanGeometry.orthogonalProjection P z : E)
      (EuclideanGeometry.orthogonalProjection Q z : E) ≤ β) (w : E) :
    dist (EuclideanGeometry.orthogonalProjection P w : E)
      (EuclideanGeometry.orthogonalProjection Q w : E) ≤ β + γ * dist w z := by
  have hid : (EuclideanGeometry.orthogonalProjection P w : E) -
      (EuclideanGeometry.orthogonalProjection Q w : E) =
      (P.direction.starProjection - Q.direction.starProjection) (w - z) +
        ((EuclideanGeometry.orthogonalProjection P z : E) -
          (EuclideanGeometry.orthogonalProjection Q z : E)) := by
    rw [P.orthogonalProjection_eq_starProjection_add w,
      Q.orthogonalProjection_eq_starProjection_add w,
      P.orthogonalProjection_eq_starProjection_add z,
      Q.orthogonalProjection_eq_starProjection_add z]
    simp only [sub_apply, map_sub]
    abel
  rw [dist_eq_norm, hid]
  calc
    _ ≤ ‖(P.direction.starProjection - Q.direction.starProjection) (w - z)‖ +
        ‖(EuclideanGeometry.orthogonalProjection P z : E) -
          (EuclideanGeometry.orthogonalProjection Q z : E)‖ := norm_add_le _ _
    _ ≤ γ * ‖w - z‖ + β := add_le_add
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hgap (norm_nonneg _)))
      (by simpa only [dist_eq_norm] using hoff)
    _ = _ := by rw [dist_eq_norm]; ring

/-- A direction gap and the difference of affine projections at one reference
point control both planes in the same open ball. The base anchor's margin
ensures that its projection onto the other plane lies in the inner half ball.
Nonnegativity of both error bounds follows from the actual projection bounds. -/
theorem hausdorffEDist_inter_ball_le_of_projection_bounds
    (P Q : AffineSubspace ℝ E) [Nonempty P] [Nonempty Q]
    [P.direction.HasOrthogonalProjection] [Q.direction.HasOrthogonalProjection]
    {x a z : E} {R β γ : ℝ} (hR : 0 < R) (ha : a ∈ P)
    (hgap : ‖P.direction.starProjection - Q.direction.starProjection‖ ≤ γ)
    (hoff : dist (EuclideanGeometry.orthogonalProjection P z : E)
      (EuclideanGeometry.orthogonalProjection Q z : E) ≤ β)
    (hmargin : dist a x + β + γ * dist a z ≤ R / 2) :
    hausdorffEDist ((P : Set E) ∩ ball x R) ((Q : Set E) ∩ ball x R) ≤
      ENNReal.ofReal (4 * (β + γ * (R + dist x z))) := by
  let ε : ℝ := β + γ * (R + dist x z)
  let b : E := (EuclideanGeometry.orthogonalProjection Q a : E)
  have hβ : 0 ≤ β := dist_nonneg.trans hoff
  have hγ : 0 ≤ γ := (norm_nonneg _).trans hgap
  have hε : 0 ≤ ε := add_nonneg hβ
    (mul_nonneg hγ (add_nonneg hR.le dist_nonneg))
  have haP : (EuclideanGeometry.orthogonalProjection P a : E) = a :=
    EuclideanGeometry.orthogonalProjection_eq_self_iff.mpr ha
  have hab : dist a b ≤ β + γ * dist a z := by
    simpa only [haP] using dist_projections_le_of_gap_and_offset P Q hgap hoff a
  have hPa : a ∈ (P : Set E) ∩ closedBall x (R / 2) := by
    refine ⟨ha, ?_⟩
    change dist a x ≤ R / 2
    have hn : 0 ≤ γ * dist a z := mul_nonneg hγ dist_nonneg
    linarith only [hmargin, hβ, hn]
  have hQb : b ∈ (Q : Set E) ∩ closedBall x (R / 2) := by
    refine ⟨EuclideanGeometry.orthogonalProjection_mem a, ?_⟩
    change dist b x ≤ R / 2
    have ht := dist_triangle b a x
    rw [dist_comm b a] at ht
    linarith only [ht, hab, hmargin]
  have hpbound (w : E) (hw : w ∈ ball x R) :
      dist (EuclideanGeometry.orthogonalProjection P w : E)
        (EuclideanGeometry.orthogonalProjection Q w : E) ≤ ε := by
    have hwz : dist w z ≤ R + dist x z :=
      (dist_triangle w x z).trans (add_le_add (mem_ball.mp hw).le le_rfl)
    exact (dist_projections_le_of_gap_and_offset P Q hgap hoff w).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwz hγ))
  have hPQ (w : E) (hw : w ∈ (P : Set E) ∩ ball x R) :
      infDist w (Q : Set E) ≤ ε := by
    have he : (EuclideanGeometry.orthogonalProjection P w : E) = w :=
      EuclideanGeometry.orthogonalProjection_eq_self_iff.mpr hw.1
    simpa only [he, EuclideanGeometry.dist_orthogonalProjection_eq_infDist] using hpbound w hw.2
  have hQP (w : E) (hw : w ∈ (Q : Set E) ∩ ball x R) :
      infDist w (P : Set E) ≤ ε := by
    have he : (EuclideanGeometry.orthogonalProjection Q w : E) = w :=
      EuclideanGeometry.orthogonalProjection_eq_self_iff.mpr hw.1
    have hh := hpbound w hw.2
    rw [he, dist_comm, EuclideanGeometry.dist_orthogonalProjection_eq_infDist] at hh
    exact hh
  have hside (P Q : AffineSubspace ℝ E) [Nonempty Q]
      [Q.direction.HasOrthogonalProjection] {b : E}
      (hb : b ∈ (Q : Set E) ∩ closedBall x (R / 2))
      (hfull : ∀ w ∈ (P : Set E) ∩ ball x R, infDist w (Q : Set E) ≤ ε)
      (w : E) (hw : w ∈ (P : Set E) ∩ ball x R) :
      infEDist w ((Q : Set E) ∩ ball x R) ≤ ENNReal.ofReal (4 * ε) := by
    have hclip := Q.infDist_inter_ball_le_four_mul_infDist hR hb hw.2
    have hne : ((Q : Set E) ∩ ball x R).Nonempty :=
      ⟨b, hb.1, mem_ball.mpr (lt_of_le_of_lt hb.2 (by linarith only [hR]))⟩
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) (by positivity)).mpr
      (hclip.trans (mul_le_mul_of_nonneg_left (hfull w hw) (by norm_num)))
  exact hausdorffEDist_le_of_infEDist (hside P Q hQb hPQ) (hside Q P hPa hQP)

end AffineSubspace

namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/-! ## Clipped carriers and normal separation

The carrier need not be affine, closed, measurable, or finite-dimensional.
The strict interior margin keeps the actual projection on the clipped plane.
-/

/-- A clipped carrier-to-plane comparison bounds distance to the full carrier
by the normal component relative to a carrier point, with two offset errors. -/
theorem infDist_carrier_le_normal_add_of_clipped_hausdorffEDist_le
    (Q : AffineSubspace ℝ E) [Nonempty Q] [Q.direction.HasOrthogonalProjection]
    {K : Set E} {x y : E} {q η : ℝ} (hy : y ∈ K)
    (hq : 0 < q) (hη : 0 ≤ η)
    (hH : hausdorffEDist (K ∩ ball y q) ((Q : Set E) ∩ ball y q) ≤
      ENNReal.ofReal η)
    (hmargin : dist x y + η < q) :
    infDist x K ≤ ‖Q.directionᗮ.starProjection (x - y)‖ + 2 * η := by
  have hyQ : infDist y (Q : Set E) ≤ η :=
    full_infDist_le_of_clipped_bound hη hH ⟨hy, mem_ball_self hq⟩
  have hproj : dist (EuclideanGeometry.orthogonalProjection Q x : E)
      (EuclideanGeometry.orthogonalProjection Q y : E) ≤ dist x y := by
    rw [Q.orthogonalProjection_eq_starProjection_add x,
      Q.orthogonalProjection_eq_starProjection_add y, dist_add_right]
    simpa only [NNReal.coe_one, one_mul] using
      Q.direction.lipschitzWith_starProjection.dist_le_mul x y
  have hclip : (EuclideanGeometry.orthogonalProjection Q x : E) ∈
      (Q : Set E) ∩ ball y q := by
    refine ⟨EuclideanGeometry.orthogonalProjection_mem x, mem_ball.mpr ?_⟩
    calc
      dist (EuclideanGeometry.orthogonalProjection Q x : E) y ≤
          dist (EuclideanGeometry.orthogonalProjection Q x : E)
            (EuclideanGeometry.orthogonalProjection Q y : E) +
          dist (EuclideanGeometry.orthogonalProjection Q y : E) y :=
        dist_triangle _ _ _
      _ ≤ dist x y + η := add_le_add hproj (by
        simpa only [dist_comm, EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
          using hyQ)
      _ < q := hmargin
  have hpK : infDist (EuclideanGeometry.orthogonalProjection Q x : E) K ≤ η :=
    full_infDist_le_of_clipped_bound hη (by rwa [hausdorffEDist_comm]) hclip
  have hbase : ‖Q.directionᗮ.starProjection
      (y - (EuclideanGeometry.orthogonalProjection Q y : E))‖ ≤ η := by
    rw [← Q.infDist_eq_norm_starProjection_orthogonal
      (EuclideanGeometry.orthogonalProjection_mem (s := Q) y)]
    exact hyQ
  have hxQ : dist x (EuclideanGeometry.orthogonalProjection Q x : E) ≤
      ‖Q.directionᗮ.starProjection (x - y)‖ + η := by
    rw [EuclideanGeometry.dist_orthogonalProjection_eq_infDist,
      Q.infDist_eq_norm_starProjection_orthogonal
        (EuclideanGeometry.orthogonalProjection_mem (s := Q) y)]
    have he : x - (EuclideanGeometry.orthogonalProjection Q y : E) =
        (x - y) + (y - (EuclideanGeometry.orthogonalProjection Q y : E)) := by abel
    rw [he, map_add]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hbase)
  calc
    infDist x K ≤ infDist (EuclideanGeometry.orthogonalProjection Q x : E) K +
        dist x (EuclideanGeometry.orthogonalProjection Q x : E) :=
      infDist_le_infDist_add_dist
    _ ≤ η + (‖Q.directionᗮ.starProjection (x - y)‖ + η) := add_le_add hpK hxQ
    _ = ‖Q.directionᗮ.starProjection (x - y)‖ + 2 * η := by ring

/-- The same clipped comparison gives a lower bound on the normal separation.
No nearest point or closedness of the carrier is required. -/
theorem infDist_carrier_sub_le_normal_of_clipped_hausdorffEDist_le
    (Q : AffineSubspace ℝ E) [Nonempty Q] [Q.direction.HasOrthogonalProjection]
    {K : Set E} {x y : E} {q η : ℝ} (hy : y ∈ K)
    (hq : 0 < q) (hη : 0 ≤ η)
    (hH : hausdorffEDist (K ∩ ball y q) ((Q : Set E) ∩ ball y q) ≤
      ENNReal.ofReal η)
    (hmargin : dist x y + η < q) :
    infDist x K - 2 * η ≤ ‖Q.directionᗮ.starProjection (x - y)‖ := by
  exact sub_le_iff_le_add.mpr
    (Q.infDist_carrier_le_normal_add_of_clipped_hausdorffEDist_le hy hq hη hH hmargin)

end AffineSubspace

open Set Metric
noncomputable section

namespace AffineSubspace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem native_norm_lt_of_affine_image_mem_ball
    (A : E →ᵃ[ℝ] F) {c : F} {r T κ : ℝ} (hκ : 0 < κ)
    (hlower : ∀ v : E, κ * ‖v‖ ≤ ‖A.linear v‖)
    (hwindow : r + dist (A 0) c ≤ κ * T)
    {v : E} (hv : A v ∈ ball c r) : ‖v‖ < T := by
  have hlin : ‖A.linear v‖ = dist (A v) (A 0) := by
    have hh := A.linearMap_vsub v 0
    simpa only [vsub_eq_sub, sub_zero, dist_eq_norm] using congrArg norm hh
  apply (mul_lt_mul_iff_right₀ hκ).mp
  calc
    κ * ‖v‖ ≤ ‖A.linear v‖ := hlower v
    _ = dist (A v) (A 0) := hlin
    _ ≤ dist (A v) c + dist c (A 0) := dist_triangle _ _ _
    _ < r + dist (A 0) c := by
      rw [dist_comm c (A 0)]
      exact add_lt_add_left (mem_ball.mp hv) _
    _ ≤ κ * T := hwindow

omit [FiniteDimensional ℝ F] in
private theorem affine_image_full_distance_le
    (P Q : AffineSubspace ℝ E) [Nonempty P] [Nonempty Q]
    (A B : E →ᵃ[ℝ] F) {c : F} {r T κ β e δ : ℝ}
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hlower : ∀ v : E, κ * ‖v‖ ≤ ‖A.linear v‖)
    (hupper : ∀ v : E, ‖B.linear v‖ ≤ β * ‖v‖)
    (hwindow : r + dist (A 0) c ≤ κ * T)
    (hclose : ∀ v : E, ‖v‖ < T → dist (A v) (B v) ≤ δ)
    (hprojection : ∀ v : E, ‖v‖ < T →
      dist (EuclideanGeometry.orthogonalProjection P v : E)
        (EuclideanGeometry.orthogonalProjection Q v : E) ≤ e)
    {z : F} (hz : z ∈ (P.map A : Set F) ∩ ball c r) :
    infDist z (Q.map B : Set F) ≤ β * e + δ := by
  obtain ⟨v, hv, rfl⟩ := AffineSubspace.mem_map.mp hz.1
  have hvT := native_norm_lt_of_affine_image_mem_ball A hκ hlower hwindow hz.2
  let w : E := (EuclideanGeometry.orthogonalProjection Q v : E)
  have hw : w ∈ Q := (EuclideanGeometry.orthogonalProjection Q v).property
  have hPw : (EuclideanGeometry.orthogonalProjection P v : E) = v :=
    EuclideanGeometry.orthogonalProjection_eq_self_iff.mpr hv
  have hvw : dist v w ≤ e := by
    simpa only [hPw] using hprojection v hvT
  have hBw : B w ∈ Q.map B := AffineSubspace.mem_map.mpr ⟨w, hw, rfl⟩
  have hB : dist (B v) (B w) ≤ β * dist v w := by
    have hid : B v - B w = B.linear (v - w) := by
      simpa only [vsub_eq_sub] using (B.linearMap_vsub v w).symm
    rw [dist_eq_norm, hid]
    simpa only [dist_eq_norm] using hupper (v - w)
  calc
    infDist (A v) (Q.map B : Set F) ≤ dist (A v) (B w) :=
      infDist_le_dist_of_mem hBw
    _ ≤ dist (A v) (B v) + dist (B v) (B w) := dist_triangle _ _ _
    _ ≤ δ + β * e := add_le_add (hclose v hvT)
      (hB.trans (mul_le_mul_of_nonneg_left hvw hβ))
    _ = β * e + δ := add_comm _ _

/-- Transfer an actual native affine-projection comparison to round root
balls under two conditioned affine maps. The maps may be nonorthogonal and
different. The explicit vector window covers the native preimage of each
root-clipped point. The scalar margin produces the second root inner anchor;
it does not assume a root Hausdorff comparison or a root projection bound.

For the native normal-chart comparison, take epsilon to be its clipped error
and gamma to be four times that error divided by its native clipping radius.
The affine maps themselves retain the actual root differentials and shifts. -/
theorem hausdorffEDist_affine_images_inter_ball_le_of_projection_comparison
    (P Q : AffineSubspace ℝ E) [Nonempty P] [Nonempty Q]
    (A₁ A₂ : E →ᵃ[ℝ] F) {c : F} {a : E}
    {r T κ β ε γ b₀ b₁ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (ha : a ∈ P)
    (hlower₁ : ∀ v : E, κ * ‖v‖ ≤ ‖A₁.linear v‖)
    (hlower₂ : ∀ v : E, κ * ‖v‖ ≤ ‖A₂.linear v‖)
    (hupper₁ : ∀ v : E, ‖A₁.linear v‖ ≤ β * ‖v‖)
    (hupper₂ : ∀ v : E, ‖A₂.linear v‖ ≤ β * ‖v‖)
    (hwindow₁ : r + dist (A₁ 0) c ≤ κ * T)
    (hwindow₂ : r + dist (A₂ 0) c ≤ κ * T)
    (hoffset : ‖A₁ 0 - A₂ 0‖ ≤ b₀)
    (hlinear : ∀ v : E, ‖A₁.linear v - A₂.linear v‖ ≤ b₁ * ‖v‖)
    (hprojection : ∀ v : E,
      dist (EuclideanGeometry.orthogonalProjection P v : E)
        (EuclideanGeometry.orthogonalProjection Q v : E) ≤ ε + γ * dist v a)
    (hmargin : dist (A₁ a) c +
      (β * (ε + γ * (T + ‖a‖)) + b₀ + b₁ * T) ≤ r / 2) :
    hausdorffEDist ((P.map A₁ : Set F) ∩ ball c r)
        ((Q.map A₂ : Set F) ∩ ball c r) ≤
      ENNReal.ofReal (4 * (β * (ε + γ * (T + ‖a‖)) + b₀ + b₁ * T)) := by
  classical
  have hT : 0 < T := by
    have hh : 0 < κ * T := (add_pos_of_pos_of_nonneg hr dist_nonneg).trans_le hwindow₁
    exact (mul_pos_iff_of_pos_left hκ).mp hh
  let e : ℝ := ε + γ * (T + ‖a‖)
  let δ : ℝ := b₀ + b₁ * T
  let E₀ : ℝ := β * e + δ
  have he : 0 ≤ e := add_nonneg hε (mul_nonneg hγ (add_nonneg hT.le (norm_nonneg a)))
  have hδ : 0 ≤ δ := add_nonneg hb₀ (mul_nonneg hb₁ hT.le)
  have hE : 0 ≤ E₀ := add_nonneg (mul_nonneg hβ he) hδ
  have hEeq : E₀ = β * (ε + γ * (T + ‖a‖)) + b₀ + b₁ * T := by
    dsimp only [E₀, e, δ]
    ring
  have hproj (v : E) (hv : ‖v‖ < T) :
      dist (EuclideanGeometry.orthogonalProjection P v : E)
        (EuclideanGeometry.orthogonalProjection Q v : E) ≤ e := by
    have hva : dist v a ≤ T + ‖a‖ := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add hv.le le_rfl)
    exact (hprojection v).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hva hγ))
  have hclose (v : E) (hv : ‖v‖ < T) : dist (A₁ v) (A₂ v) ≤ δ := by
    have hid : A₁ v - A₂ v =
        (A₁.linear v - A₂.linear v) + (A₁ 0 - A₂ 0) := by
      have h₁ := A₁.linearMap_vsub v 0
      have h₂ := A₂.linearMap_vsub v 0
      simp only [vsub_eq_sub, sub_zero] at h₁ h₂
      rw [h₁, h₂]
      abel
    rw [dist_eq_norm, hid]
    calc
      _ ≤ ‖A₁.linear v - A₂.linear v‖ + ‖A₁ 0 - A₂ 0‖ := norm_add_le _ _
      _ ≤ b₁ * T + b₀ := add_le_add
        ((hlinear v).trans (mul_le_mul_of_nonneg_left hv.le hb₁)) hoffset
      _ = δ := by dsimp only [δ]; ring
  let P₁ := P.map A₁
  let P₂ := Q.map A₂
  have ha₁ : A₁ a ∈ P₁ := AffineSubspace.mem_map.mpr ⟨a, ha, rfl⟩
  let : Nonempty P₁ := ⟨⟨A₁ a, ha₁⟩⟩
  let w : E := (EuclideanGeometry.orthogonalProjection Q a : E)
  have hw : w ∈ Q := (EuclideanGeometry.orthogonalProjection Q a).property
  let : Nonempty P₂ := ⟨⟨A₂ w, AffineSubspace.mem_map.mpr ⟨w, hw, rfl⟩⟩⟩
  have hfull₁ (z : F) (hz : z ∈ (P₁ : Set F) ∩ ball c r) :
      infDist z (P₂ : Set F) ≤ E₀ :=
    affine_image_full_distance_le P Q A₁ A₂ hκ hβ hlower₁ hupper₂ hwindow₁
      hclose hproj hz
  have hfull₂ (z : F) (hz : z ∈ (P₂ : Set F) ∩ ball c r) :
      infDist z (P₁ : Set F) ≤ E₀ :=
    affine_image_full_distance_le Q P A₂ A₁ hκ hβ hlower₂ hupper₁ hwindow₂
      (fun v hv => by simpa only [dist_comm] using hclose v hv)
      (fun v hv => by simpa only [dist_comm] using hproj v hv) hz
  have hmargin' : dist (A₁ a) c + E₀ ≤ r / 2 := by
    simpa only [hEeq] using hmargin
  have ha₁half : A₁ a ∈ (P₁ : Set F) ∩ closedBall c (r / 2) := by
    refine ⟨ha₁, mem_closedBall.mpr ?_⟩
    linarith only [hmargin', hE]
  have ha₁ball : A₁ a ∈ ball c r :=
    mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp ha₁half.2) (by linarith only [hr]))
  let b : F := (EuclideanGeometry.orthogonalProjection P₂ (A₁ a) : F)
  have hb : b ∈ P₂ := (EuclideanGeometry.orthogonalProjection P₂ (A₁ a)).property
  have hab : dist (A₁ a) b ≤ E₀ := by
    change dist (A₁ a) (EuclideanGeometry.orthogonalProjection P₂ (A₁ a) : F) ≤ E₀
    rw [EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
    exact hfull₁ (A₁ a) ⟨ha₁, ha₁ball⟩
  have hbhalf : b ∈ (P₂ : Set F) ∩ closedBall c (r / 2) := by
    refine ⟨hb, mem_closedBall.mpr ?_⟩
    calc
      dist b c ≤ dist b (A₁ a) + dist (A₁ a) c := dist_triangle _ _ _
      _ = dist (A₁ a) b + dist (A₁ a) c := by rw [dist_comm b (A₁ a)]
      _ ≤ E₀ + dist (A₁ a) c := add_le_add hab le_rfl
      _ ≤ r / 2 := by linarith only [hmargin']
  have hside (L₁ L₂ : AffineSubspace ℝ F) [Nonempty L₂] {b : F}
      (hb : b ∈ (L₂ : Set F) ∩ closedBall c (r / 2))
      (hfull : ∀ z ∈ (L₁ : Set F) ∩ ball c r, infDist z (L₂ : Set F) ≤ E₀)
      (z : F) (hz : z ∈ (L₁ : Set F) ∩ ball c r) :
      infEDist z ((L₂ : Set F) ∩ ball c r) ≤ ENNReal.ofReal (4 * E₀) := by
    have hclip := L₂.infDist_inter_ball_le_four_mul_infDist hr hb hz.2
    have hne : ((L₂ : Set F) ∩ ball c r).Nonempty :=
      ⟨b, hb.1, mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hb.2)
        (by linarith only [hr]))⟩
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) (by positivity)).mpr
      (hclip.trans (mul_le_mul_of_nonneg_left (hfull z hz) (by norm_num)))
  have hH := hausdorffEDist_le_of_infEDist
    (hside P₁ P₂ hbhalf hfull₁) (hside P₂ P₁ ha₁half hfull₂)
  simpa only [hEeq] using hH

end AffineSubspace

end
