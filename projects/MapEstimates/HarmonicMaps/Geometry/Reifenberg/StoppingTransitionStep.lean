/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.StoppingTransition
import HarmonicMaps.Geometry.Reifenberg.FiniteGraphs
import HarmonicMaps.Geometry.AffineGraphImage

/-!
# Finite graphs across a partial transition at the stopping scale

The actual transition preserves a smaller graph over one fixed strict
reference plane. Retain the same graph from its full horizontal image through
coverage and exact ambient clipping. The constants bound all three rough jets,
including zero coherence, without a full-coverage or reset assumption.

Source: Chow--Jiang--Naber, Chapter 6, working revision 2026-10-24-v40,
`p:reifenberg:regularity_target`; the corrected graph proof uses two such steps.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section

namespace Reifenberg.CutoffData

private theorem transition_coefficient_smallness {M B e : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hsmall : ((8 + 16 * M) * B + 24 * (4 * (1 + 3 * M)) + 4) * e ≤ 1 / 100000) :
    B * e ≤ 1 / 100000 ∧
      (4 * (1 + 3 * M)) * e ≤ 1 / 100000 ∧
      4 * e ≤ 1 / 100000 ∧
      ((2 + M) * B + 4 * (1 + 3 * M)) * e ≤ 1 / 100000 := by
  let k := 4 * (1 + 3 * M)
  let C := (8 + 16 * M) * B + 24 * k + 4
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hBC : B ≤ C := by dsimp [C]; nlinarith [mul_nonneg hM hB]
  have hkC : k ≤ C := by dsimp [C]; nlinarith [mul_nonneg hM hB]
  have h4C : 4 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hM hB]
  have hVC : (2 + M) * B + k ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hM hB]
  exact ⟨(mul_le_mul_of_nonneg_right hBC he).trans hsmall,
    (mul_le_mul_of_nonneg_right hkC he).trans hsmall,
    (mul_le_mul_of_nonneg_right h4C he).trans hsmall,
    (mul_le_mul_of_nonneg_right hVC he).trans hsmall⟩

/-- Private polynomial calculation for the rough partial-coverage jets.
The variables b,s,j are the actual old height/radius, slope, and scaled
Hessian. No division by the coherence error occurs. -/
private theorem transition_rough_jet_bounds {M B e b s j : ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hb0 : 0 ≤ b) (hs0 : 0 ≤ s) (hj0 : 0 ≤ j)
    (hb : b ≤ B * e) (hs : s ≤ B * e) (hj : j ≤ B * e)
    (hsmall : ((8 + 16 * M) * B + 24 * (4 * (1 + 3 * M)) + 4) * e ≤ 1 / 100000) :
    let k := 4 * (1 + 3 * M)
    let κ := k * e
    let C := (8 + 16 * M) * B + 24 * k + 4
    let K := (1 - κ)⁻¹
    let V₁ := 2 * s + M * b + κ
    let H₂ := κ * (1 + j)
    let V₂ := 2 * j + 2 * M * s + M * (1 + j) * b + H₂
    2 * b + 4 * e ≤ C * e ∧ V₁ * K ≤ C * e ∧
      V₁ * H₂ * K ^ 3 + V₂ * K ^ 2 ≤ C * e := by
  let k := 4 * (1 + 3 * M)
  let κ := k * e
  let C := (8 + 16 * M) * B + 24 * k + 4
  let K := (1 - κ)⁻¹
  let V₁ := 2 * s + M * b + κ
  let H₂ := κ * (1 + j)
  let V₂ := 2 * j + 2 * M * s + M * (1 + j) * b + H₂
  obtain ⟨hBe, hκ, _h4e, hCe⟩ := transition_coefficient_smallness hM hB he hsmall
  change κ ≤ 1 / 100000 at hκ
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hκ0 : 0 ≤ κ := mul_nonneg hk he
  have hj1 : j ≤ 1 := by linarith
  have hK0 : 0 ≤ K := inv_nonneg.mpr (by linarith)
  have hK2 : K ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - κ)).mpr
    linarith
  have hV₁0 : 0 ≤ V₁ := by dsimp [V₁]; positivity
  have hV₁ : V₁ ≤ ((2 + M) * B + k) * e := by
    have hMb := mul_le_mul_of_nonneg_left hb hM
    dsimp [V₁, κ]
    nlinarith
  have hV₁1 : V₁ ≤ 1 := hV₁.trans (hCe.trans (by norm_num))
  have hH₂0 : 0 ≤ H₂ := by dsimp [H₂]; positivity
  have hH₂ : H₂ ≤ 2 * k * e := by
    have h := mul_le_mul_of_nonneg_left hj1 hκ0
    calc
      H₂ ≤ 2 * κ := by dsimp [H₂]; nlinarith
      _ = 2 * k * e := by dsimp [κ]; ring
  have hV₂0 : 0 ≤ V₂ := by dsimp [V₂]; positivity
  have hjb : (1 + j) * b ≤ 2 * (B * e) := by
    calc
      _ ≤ 2 * b := mul_le_mul_of_nonneg_right (by linarith) hb0
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
  have hV₂ : V₂ ≤ ((2 + 4 * M) * B + 2 * k) * e := by
    have hMj := mul_le_mul_of_nonneg_left hjb hM
    have hMs := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * M)
    dsimp [V₂]
    nlinarith
  have hheightC : 2 * B + 4 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hM hB]
  have hslopeC : 2 * ((2 + M) * B + k) ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hM hB]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact (by nlinarith [mul_le_mul_of_nonneg_right hheightC he] :
      2 * b + 4 * e ≤ C * e)
  · calc
      V₁ * K ≤ (((2 + M) * B + k) * e) * 2 := by gcongr
      _ ≤ C * e := by nlinarith [mul_le_mul_of_nonneg_right hslopeC he]
  · calc
      V₁ * H₂ * K ^ 3 + V₂ * K ^ 2 ≤
          1 * (2 * k * e) * 2 ^ 3 + (((2 + 4 * M) * B + 2 * k) * e) * 2 ^ 2 := by
        gcongr
      _ ≤ C * e := by dsimp [C]; nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

include hF

omit [FiniteDimensional ℝ E] in
private theorem transition_reference_nonempty {x : E}
    (hx : x ∈ ball (0 : E) 1) (hc : 0 < c x) :
    Nonempty (L x (min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2))) := by
  have hc2 := (hF.cutoff_bounds x hx).2
  have hlo : c x < min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2) :=
    lt_min (by linarith) (by linarith)
  have hhi : min ((101 / 100 : ℝ) * c x) ((c x + 2) / 2) < 2 :=
    (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨z, hz, _⟩ := hF.intersects x hx _ (hc.trans hlo) hlo.le hhi.le
  exact ⟨⟨z, hz⟩⟩

/-- One actual transition retains a smaller chart over the fixed strict
stopping reference. The old full chart and exact clipped equality are input
data; movement and all active-plane estimates are derived from the actual
construction. The same returned normal function has all three jet bounds. -/
theorem exists_finiteImage_succ_graph_on_stopping_disk
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (j : ℕ) {x : E}
    (hx : x ∈ ball (0 : E) 1) (hc : 0 < c x)
    (htlo : c x / 1000 ≤ 2 * (1 / 1000 : ℝ) ^ j)
    (hthi : 2 * (1 / 1000 : ℝ) ^ j ≤ 1000 * c x)
    {α : ℝ} (hαlo : c x / 8 ≤ α) (hαhi : α ≤ c x / 4) :
    let r := c x
    let Q := L x (min ((101 / 100 : ℝ) * r) ((r + 2) / 2))
    letI : NormedSpace ℝ Q.direction := Q.direction.normedSpace
    letI : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
    letI : Nonempty Q := transition_reference_nonempty hF hx hc
    let a := orthogonalProjection Q x
    let η := (coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13)).toReal
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    ∀ (B : ℝ≥0),
      let C : ℝ≥0 := (8 + 16 * M) * B + 24 * k₀ + 4
      (C : ℝ) * η ≤ 1 / 100000 → dist (a : E) x ≤ r / 40 →
      ∀ u : Q.direction → Q.directionᗮ,
        ContDiffOn ℝ 2 u (ball 0 α) →
        (∀ y ∈ ball (0 : Q.direction) α,
          ‖u y‖ ≤ (B : ℝ) * η * r ∧ ‖fderiv ℝ u y‖ ≤ (B : ℝ) * η ∧
            r * ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ (B : ℝ) * η) →
        (fun y : Q.direction => (a : E) + (y : E) + (u y : E)) '' ball 0 α ⊆
          d.finiteImage hF j →
        d.finiteImage hF j ∩ ball x α =
          (fun y : Q.direction => (a : E) + (y : E) + (u y : E)) '' ball 0 α ∩ ball x α →
        ∃ g : Q.direction → Q.directionᗮ, ContDiffOn ℝ 2 g (ball 0 (α / 2)) ∧
          (fun y : Q.direction => (a : E) + (y : E) + (g y : E)) '' ball 0 (α / 2) ⊆
            d.finiteImage hF (j + 1) ∧
          d.finiteImage hF (j + 1) ∩ ball x (α / 2) =
            (fun y : Q.direction => (a : E) + (y : E) + (g y : E)) ''
              ball 0 (α / 2) ∩ ball x (α / 2) ∧
          ∀ y ∈ ball (0 : Q.direction) (α / 2),
            ‖g y‖ ≤ (C : ℝ) * η * r ∧ ‖fderiv ℝ g y‖ ≤ (C : ℝ) * η ∧
              r * ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ (C : ℝ) * η := by
  classical
  let r := c x
  let t := 2 * (1 / 1000 : ℝ) ^ j
  let Q := L x (min ((101 / 100 : ℝ) * r) ((r + 2) / 2))
  let : NormedSpace ℝ Q.direction := Q.direction.normedSpace
  let : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
  let : Nonempty Q := transition_reference_nonempty hF hx hc
  let a := orthogonalProjection Q x
  let η := (coherenceError (ball 0 1) c L x r ((10 : ℝ) ^ 13)).toReal
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  dsimp only
  intro B hreg horigin u hu hubounds hinc hclip
  change dist (a : E) x ≤ r / 40 at horigin
  let C : ℝ≥0 := (8 + 16 * M) * B + 24 * k₀ + 4
  let ε : ℝ≥0 := ⟨2 * η, by positivity⟩
  let κ : ℝ≥0 := (1 + 3 * M) * (2 * ε)
  let R : Q.direction → E := fun y => (a : E) + (y : E) + (u y : E)
  let U := ball (0 : Q.direction) α
  let H : Q.direction → Q.direction := fun y =>
    Q.direction.orthogonalProjectionOnto (d.squash hF j (R y) - a)
  have hr : 0 < r := hc
  have hα : 0 < α := by change r / 8 ≤ α at hαlo; linarith only [hr, hαlo]
  have hη : 0 ≤ η := ENNReal.toReal_nonneg
  have hC : (C : ℝ) = (8 + 16 * (M : ℝ)) * B + 24 * (4 * (1 + 3 * (M : ℝ))) + 4 := by
    simp only [C, k₀, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  have hreg' : ((8 + 16 * (M : ℝ)) * B + 24 * (4 * (1 + 3 * (M : ℝ))) + 4) * η ≤
      1 / 100000 := by rw [← hC]; exact hreg
  obtain ⟨hBe, hkη, h4η, _hVη⟩ :=
    transition_coefficient_smallness M.coe_nonneg B.coe_nonneg hη hreg'
  have hκval : (κ : ℝ) = (4 * (1 + 3 * (M : ℝ))) * η := by
    change (1 + 3 * (M : ℝ)) * (2 * (2 * η)) = _
    ring
  have hκsmall : (κ : ℝ) ≤ 1 / 100000 := by rwa [hκval]
  have hκ : κ < 1 := by exact_mod_cast (show (κ : ℝ) < 1 by linarith only [hκsmall])
  have hAd : (graphBound M₁ M₂ : ℝ) * δ ≤ 1 / 100000 := by exact_mod_cast hsmall
  have hA : (1 : ℝ) ≤ graphBound M₁ M₂ := by
    simp only [graphBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
    nlinarith only [M₁.coe_nonneg, M₂.coe_nonneg]
  have hδ : (δ : ℝ) ≤ 1 / 16 := by
    have h := mul_le_mul_of_nonneg_right hA δ.coe_nonneg
    nlinarith only [h, hAd]
  have hball (y : Q.direction) (hy : y ∈ U) : R y ∈ ball x r := by
    have hyn : ‖y‖ < α := by simpa only [U, mem_ball, dist_zero_right] using hy
    have huheight : ‖u y‖ ≤ (B : ℝ) * η * r := (hubounds y hy).1
    have hheight : ‖u y‖ ≤ r / 100000 := by
      calc
        _ ≤ (B : ℝ) * η * r := huheight
        _ ≤ (1 / 100000 : ℝ) * r := mul_le_mul_of_nonneg_right hBe hr.le
        _ = r / 100000 := by ring
    have hRa : dist (R y) (a : E) ≤ ‖y‖ + ‖u y‖ := by
      rw [dist_eq_norm]
      have hvec : R y - (a : E) = (y : E) + (u y : E) := by dsimp [R]; abel
      rw [hvec]
      exact norm_add_le _ _
    have htri := dist_triangle (R y) (a : E) x
    change dist (R y) x < r
    change α ≤ r / 4 at hαhi
    nlinarith only [hheight, horigin, hRa, htri, hyn, hαhi, hr]
  obtain ⟨g, hg, himage, _hparam, hshift, _hlip, _hmove, _hinj, _hopen,
      hcover, hheight, hjets⟩ :=
    d.exists_stopping_transition_graph hF hδ j hx hc htlo hthi hκ a u U
      isOpen_ball (convex_ball _ _) hu
      (fun y hy => (hubounds y hy).2.1.trans (hBe.trans (by norm_num))) hball
  have hzero : (0 : Q.direction) ∈ U := mem_ball_self hα
  have hH0 : ‖H 0‖ ≤ r / 100000 := by
    have h := hshift 0 hzero
    simp only [sub_zero] at h
    change ‖H 0‖ ≤ 4 * η * r at h
    apply h.trans
    calc
      _ ≤ (1 / 100000 : ℝ) * r := mul_le_mul_of_nonneg_right h4η hr.le
      _ = r / 100000 := by ring
  have hinner : closedBall (0 : Q.direction) (3 * α / 4) ⊆ U :=
    closedBall_subset_ball (by linarith)
  have hcovered : closedBall (0 : Q.direction) (α / 2) ⊆ H '' U := by
    intro y hy
    apply hcover 0 (3 * α / 4) (by positivity) hinner
    change dist y (H 0) ≤ (1 - (κ : ℝ)) * (3 * α / 4)
    have hyn : ‖y‖ ≤ α / 2 := by simpa only [mem_closedBall, dist_zero_right] using hy
    have htri := dist_triangle y 0 (H 0)
    simp only [dist_zero_right, dist_zero_left] at htri
    have hκscale := mul_le_mul_of_nonneg_right hκsmall hα.le
    change r / 8 ≤ α at hαlo
    nlinarith only [hyn, htri, hH0, hκscale, hαlo, hα.le]
  have hV : ball (0 : Q.direction) (α / 2) ⊆ H '' U :=
    ball_subset_closedBall.trans hcovered
  have hold : d.finiteImage hF j ∩ ball x α ⊆ range R := by
    rw [hclip]
    exact inter_subset_left.trans (image_subset_range _ _)
  have hmovement : ∀ z ∈ d.finiteImage hF j, dist (d.squash hF j z) z ≤ r / 100 := by
    intro z hz
    apply (d.finiteImage_dist_squash_le hF hsmall j z hz).trans
    change (graphBound M₁ M₂ : ℝ) * δ * t ≤ r / 100
    change t ≤ 1000 * r at hthi
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have h := mul_le_mul_of_nonneg_right hAd ht
    nlinarith only [h, hthi]
  have hmargin : α / 2 + r / 100 ≤ α := by
    change r / 8 ≤ α at hαlo
    linarith only [hαlo, hr]
  obtain ⟨hnewinc, hnewclip⟩ :=
    Q.graph_image_inter_ball_eq_of_dist_le Q x (d.squash hF j) u g
      (S := d.finiteImage hF j) (T := H '' U)
      (α := α) (β := α / 2) (ρ := α / 2) (R := α) (d := r / 100)
      hinc hold himage hV hmovement hmargin hmargin le_rfl
  rw [← d.finiteImage_succ hF j] at hnewinc hnewclip
  refine ⟨g, hg.mono hV, hnewinc, hnewclip, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hV hy
  have hb : ‖u z‖ / r ≤ (B : ℝ) * η :=
    (div_le_iff₀ hr).mpr (hubounds z hz).1
  have hrough := transition_rough_jet_bounds M.coe_nonneg B.coe_nonneg hη
    (div_nonneg (norm_nonneg _) hr.le)
    (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ u z))
    (mul_nonneg hr.le (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ u) z)))
    hb (hubounds z hz).2.1 (hubounds z hz).2.2 hreg'
  dsimp only at hrough
  have hfirst := (hjets z hz).1
  have hsecond := (hjets z hz).2
  rw [hκval] at hfirst hsecond
  refine ⟨?_, ?_, ?_⟩
  · apply (hheight z hz).trans
    calc
      2 * ‖u z‖ + 4 * η * r = (2 * (‖u z‖ / r) + 4 * η) * r := by
        rw [add_mul, mul_assoc (2 : ℝ) (‖u z‖ / r) r, div_mul_cancel₀ _ hr.ne']
      _ ≤ (C : ℝ) * η * r := by
        rw [hC]
        exact mul_le_mul_of_nonneg_right hrough.1 hr.le
  · rw [hC]
    exact hfirst.trans hrough.2.1
  · rw [hC]
    exact hsecond.trans hrough.2.2

end Reifenberg.CutoffData
