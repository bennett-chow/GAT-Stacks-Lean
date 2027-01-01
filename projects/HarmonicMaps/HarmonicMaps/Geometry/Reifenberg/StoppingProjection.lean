/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.PartitionData
import HarmonicMaps.Geometry.Reifenberg.Coherence

/-!
# Actual extended planes versus a strict stopping reference

The strict reference from Chapter6, `p:reifenberg:regularity_target` (book v39),
is controlled by the original local coherence at the positive stopping scale.
Actual extended planes retain their source query at 1000t or the seed branch.
The comparison uses the original large clipping ball and derives each inner
anchor. No projection estimate, graph, or stopping conclusion is assumed.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)
  {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

private theorem stopping_reference_query {x : E}
    (hx : x ∈ ball (0 : E) 1) (hc : 0 < c x) :
    let ρ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
    c x < ρ ∧ ρ < 2 ∧ ρ ≤ (101 / 100 : ℝ) * c x ∧
      max (c x) (c x / (10 : ℝ) ^ 13) < ρ ∧
      ρ < min ((10 : ℝ) ^ 13 * c x) 2 := by
  let ρ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
  have hc2 : c x < 2 := (hF.cutoff_bounds x hx).2
  have hlow : c x < ρ := lt_min (by linarith) (by linarith)
  have hupper : ρ < 2 := (min_le_right _ _).trans_lt (by linarith)
  have hclose : ρ ≤ (101 / 100 : ℝ) * c x := min_le_left _ _
  refine ⟨hlow, hupper, hclose, max_lt hlow ?_, lt_min ?_ hupper⟩
  · exact (div_lt_self hc (by norm_num : (1 : ℝ) < 10 ^ 13)).trans hlow
  · exact hclose.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hc)

private theorem stopping_reference_nonempty {x : E}
    (hx : x ∈ ball (0 : E) 1) (hc : 0 < c x) :
    Nonempty (L x (min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2))) := by
  have hρ := stopping_reference_query hF hx hc
  obtain ⟨a, ha, _har⟩ := hF.intersects x hx _ (hc.trans hρ.1) hρ.1.le hρ.2.1.le
  exact ⟨⟨a, ha⟩⟩

private theorem extended_query_at_stopping_reference (j : ℕ) {x b : E}
    (hx : x ∈ ball (0 : E) 1) (hc : 0 < c x)
    (htlo : c x / 1000 ≤ 2 * (1 / 1000 : ℝ) ^ j)
    (hthi : 2 * (1 / 1000 : ℝ) ^ j ≤ 1000 * c x)
    (hb : dist b x ≤ 5 * c x)
    (hσ : partitionScale d.cutoff j b ≤ 2 * (1 / 1000 : ℝ) ^ j) :
    ∃ y ∈ ball x ((10 : ℝ) ^ 13 * c x) ∩ ball (0 : E) 1, ∃ s : ℝ,
      max (c y) (c x / (10 : ℝ) ^ 13) < s ∧
      s < min ((10 : ℝ) ^ 13 * c x) 2 ∧
      extendedPlane c L (partitionScale d.cutoff j) b
        (2 * (1 / 1000 : ℝ) ^ j) = L y s := by
  let t := 2 * (1 / 1000 : ℝ) ^ j
  have ht : 0 < t := by dsimp [t]; positivity
  change c x / 1000 ≤ t at htlo
  change t ≤ 1000 * c x at hthi
  change partitionScale d.cutoff j b ≤ t at hσ
  by_cases hsmall : t < 1 / 1000
  · obtain ⟨y, hy, hcy, hby, he⟩ :=
      extendedPlane_eq_source L (d.original_center hF j) hσ hsmall
    have hyx : dist y x ≤ 9 * c x := by
      have htri := dist_triangle y b x
      rw [dist_comm y b] at htri
      linarith
    have hywin : y ∈ ball x ((10 : ℝ) ^ 13 * c x) := by
      change dist y x < (10 : ℝ) ^ 13 * c x
      norm_num
      linarith
    refine ⟨y, ⟨hywin, hy⟩, 1000 * t, max_lt ?_ ?_, lt_min ?_ ?_, he⟩
    · linarith
    · norm_num
      linarith
    · norm_num
      linarith
    · linarith
  · have htlarge : 1 / 1000 ≤ t := le_of_not_gt hsmall
    have hR : 2 < (10 : ℝ) ^ 13 * c x := by
      norm_num
      linarith
    have hzero : (0 : E) ∈ ball x ((10 : ℝ) ^ 13 * c x) := by
      have h0x : dist (0 : E) x < 1 := by simpa only [mem_ball, dist_comm] using hx
      exact h0x.trans (by linarith)
    obtain ⟨hs1, hsc, hs2, _hseed⟩ := hF.seed_scale_properties
    have hc2 : c x < 2 := (hF.cutoff_bounds x hx).2
    refine ⟨0, ⟨hzero, mem_ball_self (by norm_num)⟩, (c 0 + 2) / 2,
      max_lt hsc ?_, lt_min (hs2.trans hR) hs2,
      extendedPlane_eq_seed c L (partitionScale d.cutoff j) b htlarge⟩
    norm_num
    linarith

variable [FiniteDimensional ℝ E]

/-- The actual extended projection is controlled by the strict original query
at the positive stopping scale. The reference center need not be admissible at
this stage. The local error is the original window-thirteen error at c(x). -/
theorem extendedProjection_bounds_at_stopping_reference
    (hδ : (δ : ℝ) ≤ 1 / 16) (j : ℕ) {x b z : E}
    (hx : x ∈ ball (0 : E) 1) (hc : 0 < c x)
    (htlo : c x / 1000 ≤ 2 * (1 / 1000 : ℝ) ^ j)
    (hthi : 2 * (1 / 1000 : ℝ) ^ j ≤ 1000 * c x)
    (hb : dist b x ≤ 5 * c x)
    (hσ : partitionScale d.cutoff j b ≤ 2 * (1 / 1000 : ℝ) ^ j)
    (hz : z ∈ ball x (c x)) :
    let P := extendedPlane c L (partitionScale d.cutoff j) b
      (2 * (1 / 1000 : ℝ) ^ j)
    let Q := L x (min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2))
    letI : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF j)
      (by positivity) hσ
    letI : Nonempty Q := stopping_reference_nonempty hF hx hc
    let η := (coherenceError (ball 0 1) c L x (c x) ((10 : ℝ) ^ 13)).toReal
    ‖(orthogonalProjection P z : E) - (orthogonalProjection Q z : E)‖ ≤
      2 * η * c x ∧ ‖P.direction.starProjection - Q.direction.starProjection‖ ≤ η := by
  let P := extendedPlane c L (partitionScale d.cutoff j) b
    (2 * (1 / 1000 : ℝ) ^ j)
  let ρ := min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2)
  let Q := L x ρ
  let R := (10 : ℝ) ^ 13 * c x
  let e := coherenceError (ball 0 1) c L x (c x) ((10 : ℝ) ^ 13)
  let η := e.toReal
  let : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF j)
    (by positivity) hσ
  let : Nonempty Q := stopping_reference_nonempty hF hx hc
  have hρ := stopping_reference_query hF hx hc
  change c x < ρ ∧ ρ < 2 ∧ ρ ≤ (101 / 100 : ℝ) * c x ∧
    max (c x) (c x / (10 : ℝ) ^ 13) < ρ ∧ ρ < min R 2 at hρ
  have hR : 0 < R := by dsimp [R]; positivity
  have he : e ≤ ENNReal.ofReal (δ : ℝ) := by
    apply (coherenceError_le_iff hc).mpr
    intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
    rw [← ENNReal.ofReal_mul δ.coe_nonneg]
    exact hF.coherent x hx (c x) hc le_rfl y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
  have hefin : e ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  have hηδ : η ≤ (δ : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rwa [ENNReal.toReal_ofReal δ.coe_nonneg] at h
  have hη : η ≤ 1 / 16 := hηδ.trans hδ
  have hε : 0 ≤ η * c x := mul_nonneg hη0 hc.le
  obtain ⟨y, hy, s, hslow, hshigh, hP⟩ :=
    d.extended_query_at_stopping_reference hF j hx hc htlo hthi hb hσ
  have hxwin : x ∈ ball x R ∩ ball (0 : E) 1 := ⟨mem_ball_self hR, hx⟩
  have hlocal := (coherenceError_le_iff hc).mp (le_refl e)
  have hnorm : e * ENNReal.ofReal (c x) = ENNReal.ofReal (η * c x) := by
    rw [ENNReal.ofReal_mul hη0, ENNReal.ofReal_toReal hefin]
  have hH : hausdorffEDist ((P : Set E) ∩ ball x R)
      ((Q : Set E) ∩ ball x R) ≤ ENNReal.ofReal (η * c x) := by
    have h := hlocal y hy x hxwin s ρ hslow hshigh hρ.2.2.2.1 hρ.2.2.2.2
    rw [← hP, hnorm] at h
    exact h
  obtain ⟨aQ, haQ, haQρ⟩ := hF.intersects x hx ρ (hc.trans hρ.1) hρ.1.le hρ.2.1.le
  have haQnear : aQ ∈ ball x ((101 / 100 : ℝ) * c x) :=
    ball_subset_ball hρ.2.2.1 haQρ
  have haQR : aQ ∈ ball x R :=
    ball_subset_ball ((hρ.2.2.2.2.trans_le (min_le_left _ _)).le) haQρ
  have hanchor : (((Q : Set E) ∩ ball x R) ∩
      ball x ((101 / 100 : ℝ) * c x)).Nonempty := ⟨aQ, ⟨haQ, haQR⟩, haQnear⟩
  obtain ⟨aP, haP, haPnear⟩ := nonempty_inter_ball_of_hausdorffEDist_le hε hanchor
    (show hausdorffEDist ((Q : Set E) ∩ ball x R) ((P : Set E) ∩ ball x R) ≤
      ENNReal.ofReal (η * c x) by rwa [hausdorffEDist_comm])
  have haP2 : dist aP x < 2 * c x := by
    have h := mem_ball.mp haPnear
    nlinarith [mul_le_mul_of_nonneg_right hη hc.le]
  have haQ2 : dist aQ x < 2 * c x := by
    have h := mem_ball.mp haQnear
    linarith
  have haPinner : aP ∈ (P : Set E) ∩ ball x (R / 2) := by
    refine ⟨haP.1, ?_⟩
    change dist aP x < R / 2
    dsimp [R]
    norm_num
    linarith
  have haQinner : aQ ∈ (Q : Set E) ∩ ball x (R / 2) := by
    refine ⟨haQ, ?_⟩
    change dist aQ x < R / 2
    dsimp [R]
    norm_num
    linarith
  have hratio : 4 * (η * c x) / R = 4 * η / (10 : ℝ) ^ 13 := by
    dsimp only [R]
    field_simp [hc.ne']
  have hratio_le : 4 * (η * c x) / R ≤ η / 4 := by
    rw [hratio]
    norm_num
    linarith
  have hgap := P.norm_starProjection_sub_le_of_hausdorffEDist_le Q hR hε
    haPinner haQinner hH
  have hvalue := P.dist_orthogonalProjection_le_of_hausdorffEDist_le Q hR hε
    haPinner haQinner hH z
  have hza : dist z aP < 3 * c x := by
    have htri := dist_triangle z x aP
    rw [dist_comm x aP] at htri
    have hz' : dist z x < c x := hz
    linarith
  dsimp only
  constructor
  · change ‖(orthogonalProjection P z : E) - (orthogonalProjection Q z : E)‖ ≤ 2 * η * c x
    rw [← dist_eq_norm]
    apply hvalue.trans
    calc
      η * c x + (4 * (η * c x) / R) * dist z aP ≤
          η * c x + (η / 4) * (3 * c x) := by
        exact add_le_add le_rfl (mul_le_mul hratio_le hza.le dist_nonneg (by positivity))
      _ ≤ 2 * η * c x := by nlinarith [hε]
  · change ‖P.direction.starProjection - Q.direction.starProjection‖ ≤ η
    exact hgap.trans (hratio_le.trans (by linarith))

end Reifenberg.CutoffData
