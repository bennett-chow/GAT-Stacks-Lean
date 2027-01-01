/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitMap

/-!
# Approximation of the actual limit by the original assigned planes

The finite chart and uniform tail are used in both directions
inside the same open ball. The lower direction trims within the reference plane
before lifting to the finite graph and following the actual seed trajectory.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem clipped_graph_perturbation (P : AffineSubspace ℝ E) [Nonempty P]
    {S T : Set E} {x : E} {r R ρ h τ : ℝ}
    (hr : 0 < r) (hh : 0 ≤ h) (hτ : 0 ≤ τ)
    (hsmall : h + τ ≤ r / 4) (hR : r + τ < R) (hρ : r ≤ ρ)
    (hx : x ∈ T) (u : P.direction → P.directionᗮ)
    (hheight : ∀ v ∈ ball (0 : P.direction) ρ, ‖u v‖ ≤ h)
    (hinc : (fun v : P.direction =>
      (orthogonalProjection P x : E) + (v : E) + (u v : E)) ''
        ball (0 : P.direction) ρ ⊆ S)
    (hclip : S ∩ ball x R =
      (fun v : P.direction => (orthogonalProjection P x : E) + (v : E) + (u v : E)) ''
        ball (0 : P.direction) ρ ∩ ball x R)
    (hforward : ∀ z ∈ S, ∃ w ∈ T, dist z w ≤ τ)
    (hbackward : ∀ w ∈ T, ∃ z ∈ S, dist w z ≤ τ) :
    dist x (orthogonalProjection P x : E) ≤ h + τ ∧
      hausdorffEDist (T ∩ ball x r) ((P : Set E) ∩ ball x r) ≤
        ENNReal.ofReal (4 * (h + τ)) := by
  let q : E := orthogonalProjection P x
  let D := h + τ
  have hD : 0 ≤ D := add_nonneg hh hτ
  have htube (z : E) (hz : z ∈ T ∩ ball x r) : infDist z (P : Set E) ≤ D := by
    obtain ⟨z', hz', hzz'⟩ := hbackward z hz.1
    have hz'R : z' ∈ ball x R := by
      have htri := dist_triangle z' z x
      have hzr : dist z x < r := hz.2
      rw [dist_comm z' z] at htri
      change dist z' x < R
      linarith
    have hg := hclip ▸ (show z' ∈ S ∩ ball x R from ⟨hz', hz'R⟩)
    obtain ⟨v, hv, he⟩ := hg.1
    have hdist : infDist z' (P : Set E) ≤ h := by
      rw [← he, P.infDist_graph_point_eq_norm]
      exact hheight v hv
    exact (infDist_le_infDist_add_dist (x := z) (y := z')
      (s := (P : Set E))).trans (add_le_add hdist hzz')
  have hoff : dist x q ≤ D := by
    rw [dist_orthogonalProjection_eq_infDist]
    exact htube x ⟨hx, mem_ball_self hr⟩
  have hq : q ∈ (P : Set E) ∩ ball x (r / 2) := by
    refine ⟨orthogonalProjection_mem x, ?_⟩
    change dist q x < r / 2
    rw [dist_comm]
    exact hoff.trans_lt (by dsimp only [D] at *; linarith)
  refine ⟨hoff, hausdorffEDist_le_of_infEDist ?_ ?_⟩
  · intro z hz
    have h := P.infDist_inter_ball_le_four_mul_infDist hr
      ⟨hq.1, mem_closedBall.mpr (mem_ball.mp hq.2).le⟩ hz.2
    have hne : ((P : Set E) ∩ ball x r).Nonempty :=
      ⟨q, hq.1, ball_subset_ball (by linarith) hq.2⟩
    apply (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) (by positivity)).mpr
    exact h.trans (mul_le_mul_of_nonneg_left (htube z hz) (by norm_num))
  · intro y hy
    let v : P.direction := ⟨y - q, P.vsub_mem_direction hy.1 hq.1⟩
    have hyrepr : q + (v : E) + (0 : E) = y := by dsimp [v]; abel
    have hv : ‖v‖ < r := by
      have hv' := P.norm_tangent_le_dist_graph_point x v (0 : P.directionᗮ)
      change ‖v‖ ≤ dist (q + (v : E) + (0 : E)) x at hv'
      rw [hyrepr] at hv'
      exact hv'.trans_lt hy.2
    let θ : ℝ := 1 - 2 * D / r
    have hquot : 0 ≤ 2 * D / r := div_nonneg (by positivity) hr.le
    have hquot' : 2 * D / r ≤ 1 / 2 := by
      apply (div_le_iff₀ hr).mpr
      dsimp only [D]
      linarith
    have hθ : 0 < θ := by dsimp only [θ]; linarith
    have hθone : θ ≤ 1 := by dsimp only [θ]; linarith
    have hθr : θ * r = r - 2 * D := by
      dsimp only [θ]
      rw [sub_mul, div_mul_cancel₀ _ hr.ne']
      ring
    have hθr' : (1 - θ) * r = 2 * D := by nlinarith [hθr]
    have hvθ : θ • v ∈ ball (0 : P.direction) ρ := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
      exact (mul_le_mul_of_nonneg_right hθone (norm_nonneg v)).trans_lt
        (by simpa only [one_mul] using hv.trans_le hρ)
    let w : E := q + (θ • v : P.direction)
    let z₀ : E := w + (u (θ • v) : E)
    have hz₀ : z₀ ∈ S := hinc ⟨θ • v, hvθ, rfl⟩
    obtain ⟨z, hz, hz₀z⟩ := hforward z₀ hz₀
    have hzw : dist z w ≤ D := by
      have hz₀w : dist z₀ w ≤ h := by
        simpa only [z₀, dist_eq_norm, add_sub_cancel_left, Submodule.norm_coe] using
          hheight (θ • v) hvθ
      exact (dist_triangle z z₀ w).trans (by
        rw [dist_comm z z₀]
        exact (add_le_add hz₀z hz₀w).trans_eq (add_comm τ h))
    have hwx : dist w x < r - D := by
      have hwrep : w - x = θ • (y - x) + (1 - θ) • (q - x) := by
        dsimp only [w, v]
        simp only [Submodule.coe_smul, smul_sub, sub_smul, one_smul]
        abel
      calc
        dist w x = ‖θ • (y - x) + (1 - θ) • (q - x)‖ := by rw [dist_eq_norm, hwrep]
        _ ≤ ‖θ • (y - x)‖ + ‖(1 - θ) • (q - x)‖ := norm_add_le _ _
        _ = θ * dist y x + (1 - θ) * dist q x := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hθ, abs_of_nonneg (sub_nonneg.mpr hθone)]
          rw [dist_eq_norm, dist_eq_norm]
        _ ≤ θ * dist y x + D := by
          apply add_le_add_right
          have hqd : dist q x ≤ D := by rwa [dist_comm] at hoff
          exact (mul_le_mul_of_nonneg_left hqd (sub_nonneg.mpr hθone)).trans
            (by nlinarith [mul_nonneg hθ.le hD])
        _ < θ * r + D := add_lt_add_left (mul_lt_mul_of_pos_left hy.2 hθ) D
        _ = r - D := by rw [hθr]; ring
    have hzy : dist y z ≤ 3 * D := by
      have hyw : dist y w ≤ 2 * D := by
        have hywrep : y - w = (1 - θ) • (v : E) := by
          dsimp only [w, v]
          simp only [Submodule.coe_smul, sub_smul, one_smul, smul_sub]
          abel
        calc
          dist y w = ‖(1 - θ) • (v : E)‖ := by rw [dist_eq_norm, hywrep]
          _ = (1 - θ) * ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hθone)]
            rfl
          _ ≤ (1 - θ) * r := mul_le_mul_of_nonneg_left hv.le (sub_nonneg.mpr hθone)
          _ = 2 * D := hθr'
      have hwz : dist w z ≤ D := by simpa only [dist_comm] using hzw
      exact (dist_triangle y w z).trans (by linarith)
    have hzr : z ∈ ball x r := by
      have htri := dist_triangle z w x
      change dist z x < r
      linarith
    apply (infEDist_le_edist_of_mem (show z ∈ T ∩ ball x r from ⟨hz, hzr⟩)).trans
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [D] at *
    linarith

variable {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

private theorem finiteImage_limitMap_near
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) :
    let τ := 2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) * (1 / 1000 : ℝ) ^ n /
      (1 - (1 / 1000 : ℝ))
    (∀ z ∈ d.finiteImage hF n, ∃ w ∈ range (d.limitMap hF), dist z w ≤ τ) ∧
      ∀ w ∈ range (d.limitMap hF), ∃ z ∈ d.finiteImage hF n, dist w z ≤ τ := by
  constructor
  · rintro z ⟨a, ha, hza⟩
    let b : L 0 ((c 0 + 2) / 2) := ⟨a, ha⟩
    refine ⟨d.limitMap hF b, mem_range_self b, ?_⟩
    rw [← hza]
    exact d.dist_finiteMap_limitMap_le hF hsmall n b
  · rintro w ⟨a, rfl⟩
    refine ⟨d.finiteMap hF n a, mem_image_of_mem (d.finiteMap hF n) a.property, ?_⟩
    rw [dist_comm]
    exact d.dist_finiteMap_limitMap_le hF hsmall n a

include hF in
omit [FiniteDimensional ℝ E] in
private theorem extendedPlane_original_coherent
    {x : E} {r t : ℝ} (hx : x ∈ ball (0 : E) 1) (hr : 0 < r)
    (hcr : c x < r) (hr2 : r < 2) (hrt : r ≤ t) (htr : t ≤ 4000 * r)
    (n : ℕ) (hσ : partitionScale d.cutoff n x ≤ t) :
    hausdorffEDist
      ((extendedPlane c L (partitionScale d.cutoff n) x t : Set E) ∩
        ball x ((10 : ℝ) ^ 13 * r))
      ((L x r : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r)) ≤
        ENNReal.ofReal ((δ : ℝ) * r) := by
  have ht : 0 < t := hr.trans_le hrt
  have hxwin : x ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1 :=
    ⟨mem_ball_self (by positivity), hx⟩
  have hxrlo : max (c x) (r / (10 : ℝ) ^ 13) < r := by
    apply max_lt hcr
    norm_num
    linarith
  have hxrhi : r < min ((10 : ℝ) ^ 13 * r) 2 := by
    apply lt_min _ hr2
    norm_num
    linarith
  by_cases htsmall : t < 1 / 1000
  · obtain ⟨y, hy, hcy, hxy, hP⟩ := extendedPlane_eq_source L
      (d.original_center hF n) hσ htsmall
    rw [hP]
    apply hF.coherent x hx r hr hcr.le y _ x hxwin (1000 * t) r _ _ hxrlo hxrhi
    · refine ⟨?_, hy⟩
      change dist y x < (10 : ℝ) ^ 13 * r
      rw [dist_comm]
      norm_num
      linarith
    · apply max_lt <;> norm_num <;> linarith
    · apply lt_min <;> norm_num <;> linarith
  · rw [extendedPlane_eq_seed c L (partitionScale d.cutoff n) x (le_of_not_gt htsmall)]
    obtain ⟨hs1, hcs, hs2, _⟩ := hF.seed_scale_properties
    have hwindow : 2 < (10 : ℝ) ^ 13 * r := by
      have htlarge : 1 / 1000 ≤ t := le_of_not_gt htsmall
      norm_num
      linarith
    have hzero : (0 : E) ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1 := by
      refine ⟨?_, mem_ball_self (by norm_num)⟩
      change dist (0 : E) x < (10 : ℝ) ^ 13 * r
      have hx' : dist (0 : E) x < 1 := by simpa only [mem_ball, dist_comm] using hx
      linarith
    apply hF.coherent x hx r hr hcr.le 0 hzero x hxwin
      ((c 0 + 2) / 2) r _ _ hxrlo hxrhi
    · apply max_lt hcs
      norm_num
      linarith
    · exact lt_min (hs2.trans hwindow) hs2

private theorem original_plane_clipping
    (P : AffineSubspace ℝ E) [Nonempty P] {x : E} {r : ℝ}
    (hr : 0 < r) (hδ : (δ : ℝ) ≤ 1 / 100000)
    (hoff : dist x (orthogonalProjection P x : E) < r / 4)
    (hH : hausdorffEDist ((P : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r))
      ((L x r : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r)) ≤
        ENNReal.ofReal ((δ : ℝ) * r)) :
    hausdorffEDist ((P : Set E) ∩ ball x r) ((L x r : Set E) ∩ ball x r) ≤
      ENNReal.ofReal (4 * (δ : ℝ) * r) := by
  let q : E := orthogonalProjection P x
  have hq : q ∈ (P : Set E) ∩ ball x (r / 4) := by
    exact ⟨orthogonalProjection_mem x, by simpa only [mem_ball, dist_comm] using hoff⟩
  have hlarge : r / 4 ≤ (10 : ℝ) ^ 13 * r := by norm_num; linarith
  have hS : ((((P : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r)) ∩
      ball x (r / 4))).Nonempty :=
    ⟨q, ⟨hq.1, ball_subset_ball hlarge hq.2⟩, hq.2⟩
  obtain ⟨b, hb, hbr⟩ := nonempty_inter_ball_of_hausdorffEDist_le
    (mul_nonneg δ.coe_nonneg hr.le) hS hH
  have hbhalf : b ∈ (L x r : Set E) ∩ ball x (r / 2) := by
    refine ⟨hb.1, ?_⟩
    have hd : dist b x < r / 4 + (δ : ℝ) * r := hbr
    have hδr := mul_le_mul_of_nonneg_right hδ hr.le
    change dist b x < r / 2
    linarith
  have h := P.hausdorffEDist_inter_ball_le_of_subset (L x r) hr
    (mul_nonneg δ.coe_nonneg hr.le)
    ⟨hq.1, ball_subset_ball (by linarith) hq.2⟩ hbhalf
    (ball_subset_ball (by norm_num; linarith : r ≤ (10 : ℝ) ^ 13 * r)) hH
  convert h using 1
  congr 1
  ring

/-- The actual limit image is bilaterally approximated by the original assigned
plane inside the same open ball, at every original strictly admissible radius.
The constant depends only on the cutoff budgets. -/
theorem hausdorffEDist_range_limitMap_inter_ball_le
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) {x : E} {r : ℝ}
    (hx : x ∈ range (d.limitMap hF) ∩ ball (0 : E) 1)
    (hcr : c x < r) (hr2 : r < 2) :
    hausdorffEDist (range (d.limitMap hF) ∩ ball x r) ((L x r : Set E) ∩ ball x r) ≤
      ENNReal.ofReal ((33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) * r) := by
  let e : ℝ := (graphBound M₁ M₂ * δ : ℝ≥0)
  have he0 : 0 ≤ e := by positivity
  have he : e ≤ 1 / 100000 := by exact_mod_cast hsmall
  have hA : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
    unfold graphBound
    calc
      1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have hδe : (δ : ℝ) ≤ e := by
    exact_mod_cast (show δ ≤ graphBound M₁ M₂ * δ by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (show 0 ≤ δ from zero_le))
  have hr : 0 < r := (hF.cutoff_bounds x hx.2).1.trans_lt hcr
  by_cases hrhalf : r ≤ 1 / 2
  · obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
      (by positivity : 0 < 2 * r) (by linarith : 2 * r ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (1 / 1000 : ℝ) < 1)
    let t := 2 * (1 / 1000 : ℝ) ^ n
    have ht : 0 < t := by dsimp [t]; positivity
    have hrt : 4 * r ≤ t := by dsimp only [t]; linarith
    have htr : t ≤ 4000 * r := by
      rw [pow_succ] at hnlo
      dsimp only [t]
      linarith
    have hct : c x ≤ t := by linarith
    have hscale : partitionScale d.cutoff n x = t :=
      d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n x hx.2 hct).eq_of_nhds
    let P := extendedPlane c L (partitionScale d.cutoff n) x t
    let : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n) ht hscale.le
    obtain ⟨u, _hu, hinc, hclip, hheight⟩ :=
      d.finiteImage_exists_normal_graph hF hsmall n hx.2 hct
    let τ := e * t / (1 - (1 / 1000 : ℝ))
    have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    have het : e * t ≤ r / 25 := by
      calc
        _ ≤ (1 / 100000 : ℝ) * (4000 * r) :=
          mul_le_mul he htr ht.le (by norm_num)
        _ = _ := by ring
    have hDt : e * t + τ < r / 4 := by
      dsimp only [τ]
      norm_num [div_eq_mul_inv]
      nlinarith
    have hτt : τ ≤ t / 99900 := by
      dsimp only [τ]
      norm_num [div_eq_mul_inv]
      nlinarith [mul_le_mul_of_nonneg_right he ht.le]
    have hnear := d.finiteImage_limitMap_near hF hsmall n
    have hnear' : (∀ z ∈ d.finiteImage hF n,
        ∃ w ∈ range (d.limitMap hF), dist z w ≤ τ) ∧
        ∀ w ∈ range (d.limitMap hF), ∃ z ∈ d.finiteImage hF n, dist w z ≤ τ := by
      have hτeq : 2 * ((graphBound M₁ M₂ * δ : ℝ≥0) : ℝ) * (1 / 1000 : ℝ) ^ n /
          (1 - (1 / 1000 : ℝ)) = τ := by
        dsimp only [τ, e, t]
        ring
      simpa only [hτeq] using hnear
    obtain ⟨hoff, hTP⟩ := clipped_graph_perturbation P hr (mul_nonneg he0 ht.le) hτ
      hDt.le (by linarith : r + τ < t / 3) (by linarith : r ≤ t / 2) hx.1 u
      (fun v hv => (hheight v hv).1) hinc hclip hnear'.1 hnear'.2
    have hPQ := original_plane_clipping (L := L) P hr (hδe.trans he)
      (hoff.trans_lt hDt)
      (d.extendedPlane_original_coherent hF hx.2 hr hcr hr2 (by linarith) htr n hscale.le)
    have hbound : 4 * (e * t + τ) + 4 * (δ : ℝ) * r ≤
        (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) * r := by
      have hprod := mul_le_mul_of_nonneg_left htr he0
      have her : e = (graphBound M₁ M₂ : ℝ) * (δ : ℝ) := by
        dsimp only [e]
        norm_cast
      have hright : (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) * r =
          33000 * e * r + 4 * (δ : ℝ) * r := by rw [her]; ring
      rw [hright]
      dsimp only [τ]
      norm_num [div_eq_mul_inv]
      nlinarith [mul_nonneg he0 hr.le]
    calc
      _ ≤ hausdorffEDist (range (d.limitMap hF) ∩ ball x r) ((P : Set E) ∩ ball x r) +
          hausdorffEDist ((P : Set E) ∩ ball x r) ((L x r : Set E) ∩ ball x r) :=
        hausdorffEDist_triangle
      _ ≤ ENNReal.ofReal (4 * (e * t + τ)) + ENNReal.ofReal (4 * (δ : ℝ) * r) :=
        add_le_add hTP hPQ
      _ = ENNReal.ofReal (4 * (e * t + τ) + 4 * (δ : ℝ) * r) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbound
  · have hrlarge : 1 / 2 < r := lt_of_not_ge hrhalf
    let P := L 0 ((c 0 + 2) / 2)
    let : Nonempty P := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
    let u : P.direction → P.directionᗮ := fun _ => 0
    let G : P.direction → E := fun v => (orthogonalProjection P x : E) + (v : E) + (u v : E)
    have hinc : G '' ball (0 : P.direction) (4 * r) ⊆ d.finiteImage hF 0 := by
      rintro z ⟨v, _hv, rfl⟩
      rw [d.finiteImage_zero hF]
      change (orthogonalProjection P x : E) + (v : E) + (0 : E) ∈ P
      rw [add_zero, add_comm]
      exact P.vadd_mem_of_mem_direction v.property (orthogonalProjection_mem x)
    have hclip : d.finiteImage hF 0 ∩ ball x (2 * r) =
        G '' ball (0 : P.direction) (4 * r) ∩ ball x (2 * r) := by
      apply Subset.antisymm
      · rintro z ⟨hz, hzx⟩
        rw [d.finiteImage_zero hF] at hz
        let v : P.direction := ⟨z - (orthogonalProjection P x : E),
          P.vsub_mem_direction hz (orthogonalProjection_mem x)⟩
        have heq : G v = z := by change _ + (z - _) + (0 : E) = z; abel
        have hv : ‖v‖ < 4 * r := by
          have h := P.norm_tangent_le_dist_graph_point x v (0 : P.directionᗮ)
          change ‖v‖ ≤ dist (G v) x at h
          rw [heq] at h
          have hzx' : dist z x < 2 * r := hzx
          linarith
        exact ⟨⟨v, by simpa only [mem_ball, dist_zero_right] using hv, heq⟩, hzx⟩
      · exact inter_subset_inter_left _ hinc
    let τ := 2 * e / (1 - (1 / 1000 : ℝ))
    have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    have hτr : τ < r / 4 := by
      dsimp only [τ]
      norm_num [div_eq_mul_inv]
      nlinarith
    have hnear := d.finiteImage_limitMap_near hF hsmall 0
    have hnear' : (∀ z ∈ d.finiteImage hF 0,
        ∃ w ∈ range (d.limitMap hF), dist z w ≤ τ) ∧
        ∀ w ∈ range (d.limitMap hF), ∃ z ∈ d.finiteImage hF 0, dist w z ≤ τ := by
      simpa only [pow_zero, mul_one] using hnear
    obtain ⟨hoff, hTP⟩ := clipped_graph_perturbation P hr (h := 0) (by norm_num) hτ
      (by simpa only [zero_add] using hτr.le)
      (by linarith : r + τ < 2 * r) (by linarith : r ≤ 4 * r) hx.1 u
      (fun _ _ => by simp [u]) hinc hclip hnear'.1 hnear'.2
    have hσ : partitionScale d.cutoff 0 x ≤ 2 := by
      rw [d.scale_eq_of_cutoff_eq_one 0
        (d.cutoff_core 0 x hx.2 (by simpa using (hF.cutoff_bounds x hx.2).2.le)).eq_of_nhds]
      norm_num
    have hcoh := d.extendedPlane_original_coherent hF hx.2 hr hcr hr2
      hr2.le (by linarith : (2 : ℝ) ≤ 4000 * r) 0 hσ
    rw [extendedPlane_eq_seed c L (partitionScale d.cutoff 0) x (by norm_num)] at hcoh
    have hPQ := original_plane_clipping (L := L) P hr (hδe.trans he)
      ((by simpa only [zero_add] using hoff :
        dist x (orthogonalProjection P x : E) ≤ τ).trans_lt hτr)
      hcoh
    have hbound : 4 * (0 + τ) + 4 * (δ : ℝ) * r ≤
        (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) * r := by
      have her : e = (graphBound M₁ M₂ : ℝ) * (δ : ℝ) := by dsimp only [e]; norm_cast
      have hprod : 2 * e ≤ 4 * e * r := by nlinarith
      have hright : (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) * r =
          33000 * e * r + 4 * (δ : ℝ) * r := by rw [her]; ring
      rw [hright]
      dsimp only [τ]
      norm_num [div_eq_mul_inv]
      nlinarith [mul_nonneg he0 hr.le]
    calc
      _ ≤ hausdorffEDist (range (d.limitMap hF) ∩ ball x r) ((P : Set E) ∩ ball x r) +
          hausdorffEDist ((P : Set E) ∩ ball x r) ((L x r : Set E) ∩ ball x r) :=
        hausdorffEDist_triangle
      _ ≤ ENNReal.ofReal (4 * (0 + τ)) + ENNReal.ofReal (4 * (δ : ℝ) * r) :=
        add_le_add hTP hPQ
      _ = ENNReal.ofReal (4 * (0 + τ) + 4 * (δ : ℝ) * r) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

end Reifenberg.CutoffData
