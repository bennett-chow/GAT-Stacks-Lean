/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.SquashGraphReset
import HarmonicMaps.Geometry.Reifenberg.AdjacentPlanes
import HarmonicMaps.Geometry.Reifenberg.FiniteImages
import HarmonicMaps.Geometry.Reifenberg.CoherenceScale
import HarmonicMaps.Geometry.AffineGraphImage
import HarmonicMaps.Analysis.InnerProductSpace.RegraphBall

/-!
# One uniform graph step for the actual finite images

An old chart and global displacement bound give the next chart with the same
uniform coefficient. The actual squash first resets the graph at the parent
plane; affine regraphing then changes to the child plane. The ambient clipped
image is transferred separately through both operations.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg

/-- A stage-independent coefficient for the finite-image height and two jets. -/
def graphBound (M₁ M₂ : ℝ≥0) : ℝ≥0 :=
  256000 + 2 * 128 + 4 * (256 * (1 + 3 * (2000 * M₁ + 4000000 * M₂)))

/-- A bound on the graph coefficient times the error also bounds the error. -/
theorem le_of_graphBound_mul_le {M₁ M₂ δ b : ℝ≥0}
    (h : graphBound M₁ M₂ * δ ≤ b) : δ ≤ b := by
  have hG : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
    unfold graphBound
    calc
      1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have hδ : δ ≤ graphBound M₁ M₂ * δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hG (show 0 ≤ δ from zero_le)
  exact hδ.trans h


/-- The coefficient of the local coherence error in the finite-image graph bounds. -/
def localGraphBound (M₁ M₂ : ℝ≥0) : ℝ≥0 :=
  128 + (256 * (1 + 3 * (2000 * M₁ + 4000000 * M₂))) / 1000

namespace CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- A parent chart and the actual displacement bound produce local
coherence bounds, full disk inclusion, and exact ambient clipped image to
the next stage. These are one-step hypotheses, to be supplied by induction. -/
theorem exists_finiteImage_succ_graph_with_coherence_bounds
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) {b : E}
    (hb : b ∈ ball (0 : E) 1) (hcb : c b ≤ 2 * (1 / 1000 : ℝ) ^ (n + 1)) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
    let P := extendedPlane c L (partitionScale d.cutoff n) b t
    let Q := extendedPlane c L (partitionScale d.cutoff (n + 1)) b s
    letI : NormedSpace ℝ P.direction := P.direction.normedSpace
    letI : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
    letI : NormedSpace ℝ Q.direction := Q.direction.normedSpace
    letI : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
    letI : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n)
      (by positivity) (by
        rw [d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n b hb (hcb.trans ?_)).eq_of_nhds]
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) n])
    letI : Nonempty Q := hF.extendedPlane_nonempty (d.original_center hF (n + 1))
      (by positivity) (by
        rw [d.scale_eq_of_cutoff_eq_one (n + 1) (d.cutoff_core (n + 1) b hb hcb).eq_of_nhds])
    let A := graphBound M₁ M₂
    let C := localGraphBound M₁ M₂
    let e := (coherenceError (ball 0 1) c L b (2 * s) ((10 : ℝ) ^ 7)).toNNReal
    ∀ u : P.direction → P.directionᗮ,
      ContDiffOn ℝ 2 u (ball 0 (t / 2)) →
      (∀ y ∈ ball (0 : P.direction) (t / 2), ‖u y‖ ≤ ((A * δ : ℝ≥0) : ℝ) * t) →
      (∀ y ∈ ball (0 : P.direction) (t / 2), ‖fderiv ℝ u y‖ ≤ (A * δ : ℝ≥0)) →
      (∀ y ∈ ball (0 : P.direction) (t / 2),
        ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ ((A * δ : ℝ≥0) : ℝ) / t) →
      (fun y : P.direction => (orthogonalProjection P b : E) + (y : E) + (u y : E)) ''
        ball (0 : P.direction) (t / 2) ⊆ d.finiteImage hF n →
      d.finiteImage hF n ∩ ball b (t / 3) =
        (fun y : P.direction => (orthogonalProjection P b : E) + (y : E) + (u y : E)) ''
          ball (0 : P.direction) (t / 2) ∩ ball b (t / 3) →
      (∀ z ∈ d.finiteImage hF n, dist (d.squash hF n z) z ≤ ((A * δ : ℝ≥0) : ℝ) * t) →
      ∃ v : Q.direction → Q.directionᗮ, ContDiffOn ℝ 2 v (ball 0 (s / 2)) ∧
        (fun y : Q.direction => (orthogonalProjection Q b : E) + (y : E) + (v y : E)) ''
          ball (0 : Q.direction) (s / 2) ⊆ d.finiteImage hF (n + 1) ∧
        d.finiteImage hF (n + 1) ∩ ball b (s / 3) =
          (fun y : Q.direction => (orthogonalProjection Q b : E) + (y : E) + (v y : E)) ''
            ball (0 : Q.direction) (s / 2) ∩ ball b (s / 3) ∧
        ∀ y ∈ ball (0 : Q.direction) (s / 2),
          ‖v y‖ ≤ ((C * e : ℝ≥0) : ℝ) * s ∧ ‖fderiv ℝ v y‖ ≤ (C * e : ℝ≥0) ∧
            ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ ((C * e : ℝ≥0) : ℝ) / s := by
  let t := 2 * (1 / 1000 : ℝ) ^ n
  let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hts : t = 1000 * s := by dsimp [t, s]; rw [pow_succ]; ring
  have hcbt : c b ≤ t := by change c b ≤ s at hcb; linarith
  let P := extendedPlane c L (partitionScale d.cutoff n) b t
  let Q := extendedPlane c L (partitionScale d.cutoff (n + 1)) b s
  let : NormedSpace ℝ P.direction := P.direction.normedSpace
  let : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
  let : NormedSpace ℝ Q.direction := Q.direction.normedSpace
  let : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
  let : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n) ht
    (by rw [d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n b hb hcbt).eq_of_nhds])
  let : Nonempty Q := hF.extendedPlane_nonempty (d.original_center hF (n + 1)) hs
    (by rw [d.scale_eq_of_cutoff_eq_one (n + 1) (d.cutoff_core (n + 1) b hb hcb).eq_of_nhds])
  let A := graphBound M₁ M₂
  let B : ℝ≥0 := 256 * (1 + 3 * (2000 * M₁ + 4000000 * M₂))
  have hA : (A : ℝ) = 256000 + 256 + 4 * (B : ℝ) := by
    norm_num only [A, graphBound, B, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  have hAd : (A : ℝ) * δ ≤ 1 / 100000 := by exact_mod_cast hsmall
  have hAd1 : (A : ℝ) * δ ≤ 1 := by linarith
  have hδ : (δ : ℝ) ≤ 1 / 16 := by
    rw [hA] at hAd
    nlinarith [mul_nonneg B.coe_nonneg δ.coe_nonneg]
  have hreset : (256000 + 4 * (B : ℝ)) * δ ≤ 1 / 100000 := by
    rw [hA] at hAd
    nlinarith [δ.coe_nonneg]
  let e₀ := coherenceError (ball 0 1) c L b (2 * s) ((10 : ℝ) ^ 7)
  let e : ℝ≥0 := e₀.toNNReal
  let C := localGraphBound M₁ M₂
  have he₀ : e₀ ≤ ENNReal.ofReal (4 * (δ : ℝ)) :=
    hF.coherenceError_le (by linarith) hb (by positivity : 0 < 2 * s)
      (by change c b ≤ s at hcb; linarith)
      (by norm_num : (10 : ℝ) ≤ 10 ^ 7) (by norm_num : (10 : ℝ) ^ 7 ≤ 10 ^ 13)
  have hefin : e₀ ≠ (∞ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he₀
  have he : (e : ℝ) ≤ 4 * (δ : ℝ) := by
    have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he₀
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at he'
  let η := (coherenceError (ball 0 1) c L b (2 * t) 10000).toReal
  have hηe : η ≤ (e : ℝ) / 1000 := by
    have h := coherenceError_le_of_eq_clipping_window (D := ball (0 : E) 1)
      (c := c) (L := L) (x := b)
      (by positivity : 0 < 2 * s) (by positivity : 0 < 2 * t)
      (show 10000 * (2 * t) = ((10 : ℝ) ^ 7) * (2 * s) by rw [hts]; ring)
      (show 2 * s / ((10 : ℝ) ^ 7) ≤ 2 * t / 10000 by rw [hts]; nlinarith)
    have hfin : e₀ * ENNReal.ofReal (2 * s) / ENNReal.ofReal (2 * t) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top hefin ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * t)).ne'
    have hreal := ENNReal.toReal_mono hfin h
    rw [ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * s),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * t)] at hreal
    change η ≤ (e : ℝ) * (2 * s) / (2 * t) at hreal
    have heq : (e : ℝ) * (2 * s) / (2 * t) = (e : ℝ) / 1000 := by
      rw [hts]
      field_simp [hs.ne']
    rwa [heq] at hreal
  have hC : (C : ℝ) = 128 + (B : ℝ) / 1000 := by
    simp only [C, localGraphBound, B, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  have hCA : 4 * (C : ℝ) ≤ A := by rw [hC, hA]; nlinarith [B.coe_nonneg]
  have hcoeff : (64 + 2 * 32 + 4 * (B / 4000) : ℝ≥0) = C := by
    dsimp [C, localGraphBound, B]
    ring
  have hCe : C * e ≤ 1 / 100000 := by
    apply NNReal.coe_le_coe.mp
    change (C : ℝ) * (e : ℝ) ≤ 1 / 100000
    have h₁ := mul_le_mul_of_nonneg_left he C.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right hCA δ.coe_nonneg
    nlinarith
  dsimp only
  intro u hu hu0 hu1 hu2 hinc hclip hmove
  let F : P.direction → E := fun y => (orthogonalProjection P b : E) + (y : E) + (u y : E)
  let U := ball (0 : P.direction) (3 * s / 4)
  let W := ball (0 : P.direction) (2 * s / 3)
  let H : P.direction → P.direction := fun y =>
    P.direction.orthogonalProjectionOnto (d.squash hF n (F y) - (orthogonalProjection P b : E))
  have hU : U ⊆ ball (0 : P.direction) (t / 2) := ball_subset_ball (by linarith)
  have hheight (y : P.direction) (hy : y ∈ ball (0 : P.direction) (t / 2)) :
      ‖u y‖ ≤ s / 100 := by
    apply (hu0 y hy).trans
    change (A : ℝ) * δ * t ≤ s / 100
    rw [hts]
    nlinarith [mul_le_mul_of_nonneg_right hAd hs.le]
  obtain ⟨g, hg, himage, hg0, hg1, hg2, hcover⟩ :=
    d.exists_squash_image_graph_on_child_disk_with_coherence_bounds hF n hb hcb
      (by simpa only [B, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat,
        NNReal.coe_one] using hreset)
      (orthogonalProjection P b) u (d.parent_plane_offset_lt hF hδ n hb hcb).le hu hheight
      (fun y hy => (hu1 y hy).trans hAd1)
      (fun y hy => (hu2 y hy).trans (div_le_div_of_nonneg_right hAd1 ht.le))
  let G : P.direction → E := fun y => (orthogonalProjection P b : E) + (y : E) + (g y : E)
  have hW : W ⊆ H '' U := ball_subset_closedBall.trans hcover
  have hold : d.finiteImage hF n ∩ ball b (t / 3) ⊆ range F := by
    rw [hclip]
    exact inter_subset_left.trans (image_subset_range _ _)
  have hmargin : s / 3 + ((A * δ : ℝ≥0) : ℝ) * t ≤ 3 * s / 4 := by
    change s / 3 + (A : ℝ) * δ * t ≤ 3 * s / 4
    rw [hts]
    nlinarith [mul_le_mul_of_nonneg_right hAd hs.le]
  obtain ⟨hinc₁, hclip₁⟩ := P.graph_image_inter_ball_eq_of_dist_le P b (d.squash hF n) u g
    (S := d.finiteImage hF n) (T := H '' U) (α := 3 * s / 4) (β := 2 * s / 3)
    (ρ := s / 3) (R := t / 3) (d := ((A * δ : ℝ≥0) : ℝ) * t)
    ((image_mono hU).trans hinc) hold himage hW hmove
    (by linarith) hmargin (by linarith)
  obtain ⟨horigin, hgap⟩ := d.adjacent_plane_projection_bounds_coherence hF hδ n hb hcb
  obtain ⟨v, _hvfull, hvimage, _hvparam, hvcover, hv, _hvincl, hvbounds⟩ :=
    P.direction.exists_regraph_on_smaller_ball Q.direction
      (orthogonalProjection P b : E) (orthogonalProjection Q b : E)
      (u := g) (B := B / 4000) (H₀ := 64) (G := 32) (δ := e) hs
      (by simpa only [hcoeff] using hCe)
      (by simpa only [NNReal.coe_mul, NNReal.coe_ofNat, e, e₀,
        ENNReal.coe_toNNReal_eq_toReal, P, Q, t, s] using horigin)
      (by simpa only [NNReal.coe_mul, NNReal.coe_ofNat, e, e₀,
        ENNReal.coe_toNNReal_eq_toReal, P, Q, t, s] using hgap)
      (hg.mono hW)
      (fun y hy => by
        apply (hg0 y (hW hy)).trans
        change 64 * η * t ≤ ((64 * e : ℝ≥0) : ℝ) * s
        rw [NNReal.coe_mul, NNReal.coe_ofNat, hts]
        nlinarith [mul_le_mul_of_nonneg_right hηe hs.le])
      (fun y hy => by
        apply (hg1 y (hW hy)).trans
        change ((B : ℝ) / 2) * η ≤ ((2 * (B / 4000) * e : ℝ≥0) : ℝ)
        simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
        nlinarith [mul_le_mul_of_nonneg_left hηe B.coe_nonneg])
      (fun y hy => by
        apply (hg2 y (hW hy)).trans
        change (B : ℝ) * η / t ≤ 4 * ((B / 4000 : ℝ≥0) : ℝ) * e / (1000 * s)
        rw [hts]
        apply div_le_div_of_nonneg_right _ (by positivity)
        simp only [NNReal.coe_div, NNReal.coe_ofNat]
        nlinarith [mul_le_mul_of_nonneg_left hηe B.coe_nonneg])
  let J : P.direction → Q.direction := fun y => Q.direction.orthogonalProjectionOnto
    ((orthogonalProjection P b : E) - (orthogonalProjection Q b : E) + (y : E) + (g y : E))
  have hold₁ : (d.squash hF n '' d.finiteImage hF n) ∩ ball b (s / 3) ⊆ range G := by
    rw [hclip₁]
    exact inter_subset_left.trans (image_subset_range _ _)
  obtain ⟨hinc₂, hclip₂⟩ := P.graph_image_inter_ball_eq_of_dist_le Q b id g v
    (S := d.squash hF n '' d.finiteImage hF n) (T := J '' W)
    (α := 2 * s / 3) (β := s / 2) (ρ := s / 3) (R := s / 3) (d := 0)
    hinc₁ hold₁ (by simpa only [Function.id_comp] using hvimage)
    (ball_subset_closedBall.trans hvcover) (by intro z _; simp)
    (by linarith) (by linarith) (by linarith)
  rw [image_id, ← d.finiteImage_succ hF n] at hinc₂ hclip₂
  refine ⟨v, hv, hinc₂, hclip₂, ?_⟩
  simpa only [hcoeff] using hvbounds

/-- A parent chart and the actual displacement bound propagate the uniform
normal-graph bounds, full disk inclusion, and exact ambient clipped image to
the next stage. These are one-step hypotheses, to be supplied by induction. -/
theorem exists_finiteImage_succ_graph
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) {b : E}
    (hb : b ∈ ball (0 : E) 1) (hcb : c b ≤ 2 * (1 / 1000 : ℝ) ^ (n + 1)) :
    let t := 2 * (1 / 1000 : ℝ) ^ n
    let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
    let P := extendedPlane c L (partitionScale d.cutoff n) b t
    let Q := extendedPlane c L (partitionScale d.cutoff (n + 1)) b s
    letI : NormedSpace ℝ P.direction := P.direction.normedSpace
    letI : NormedSpace ℝ P.directionᗮ := P.directionᗮ.normedSpace
    letI : NormedSpace ℝ Q.direction := Q.direction.normedSpace
    letI : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
    letI : Nonempty P := hF.extendedPlane_nonempty (d.original_center hF n)
      (by positivity) (by
        rw [d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n b hb (hcb.trans ?_)).eq_of_nhds]
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) n])
    letI : Nonempty Q := hF.extendedPlane_nonempty (d.original_center hF (n + 1))
      (by positivity) (by
        rw [d.scale_eq_of_cutoff_eq_one (n + 1) (d.cutoff_core (n + 1) b hb hcb).eq_of_nhds])
    let A := graphBound M₁ M₂
    ∀ u : P.direction → P.directionᗮ,
      ContDiffOn ℝ 2 u (ball 0 (t / 2)) →
      (∀ y ∈ ball (0 : P.direction) (t / 2), ‖u y‖ ≤ ((A * δ : ℝ≥0) : ℝ) * t) →
      (∀ y ∈ ball (0 : P.direction) (t / 2), ‖fderiv ℝ u y‖ ≤ (A * δ : ℝ≥0)) →
      (∀ y ∈ ball (0 : P.direction) (t / 2),
        ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ ((A * δ : ℝ≥0) : ℝ) / t) →
      (fun y : P.direction => (orthogonalProjection P b : E) + (y : E) + (u y : E)) ''
        ball (0 : P.direction) (t / 2) ⊆ d.finiteImage hF n →
      d.finiteImage hF n ∩ ball b (t / 3) =
        (fun y : P.direction => (orthogonalProjection P b : E) + (y : E) + (u y : E)) ''
          ball (0 : P.direction) (t / 2) ∩ ball b (t / 3) →
      (∀ z ∈ d.finiteImage hF n, dist (d.squash hF n z) z ≤ ((A * δ : ℝ≥0) : ℝ) * t) →
      ∃ v : Q.direction → Q.directionᗮ, ContDiffOn ℝ 2 v (ball 0 (s / 2)) ∧
        (fun y : Q.direction => (orthogonalProjection Q b : E) + (y : E) + (v y : E)) ''
          ball (0 : Q.direction) (s / 2) ⊆ d.finiteImage hF (n + 1) ∧
        d.finiteImage hF (n + 1) ∩ ball b (s / 3) =
          (fun y : Q.direction => (orthogonalProjection Q b : E) + (y : E) + (v y : E)) ''
            ball (0 : Q.direction) (s / 2) ∩ ball b (s / 3) ∧
        ∀ y ∈ ball (0 : Q.direction) (s / 2),
          ‖v y‖ ≤ ((A * δ : ℝ≥0) : ℝ) * s ∧ ‖fderiv ℝ v y‖ ≤ (A * δ : ℝ≥0) ∧
            ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ ((A * δ : ℝ≥0) : ℝ) / s := by
  dsimp only
  intro u hu hu0 hu1 hu2 hinc hclip hmove
  obtain ⟨v, hv, hvinc, hvclip, hvbounds⟩ :=
    d.exists_finiteImage_succ_graph_with_coherence_bounds hF hsmall n hb hcb
      u hu hu0 hu1 hu2 hinc hclip hmove
  let s := 2 * (1 / 1000 : ℝ) ^ (n + 1)
  let B : ℝ≥0 := 256 * (1 + 3 * (2000 * M₁ + 4000000 * M₂))
  let C := localGraphBound M₁ M₂
  let A := graphBound M₁ M₂
  let e := (coherenceError (ball 0 1) c L b (2 * s) ((10 : ℝ) ^ 7)).toNNReal
  have hs : 0 < s := by dsimp [s]; positivity
  have hA : (A : ℝ) = 256000 + 256 + 4 * (B : ℝ) := by
    norm_num only [A, graphBound, B, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
  have hAd : (A : ℝ) * δ ≤ 1 / 100000 := by exact_mod_cast hsmall
  have hδ : (δ : ℝ) ≤ 1 / 4 := by
    rw [hA] at hAd
    nlinarith [mul_nonneg B.coe_nonneg δ.coe_nonneg]
  have he : (e : ℝ) ≤ 4 * (δ : ℝ) := by
    have hbnd := hF.coherenceError_le hδ hb (by positivity : 0 < 2 * s)
      (by change c b ≤ s at hcb; linarith)
      (by norm_num : (10 : ℝ) ≤ 10 ^ 7) (by norm_num : (10 : ℝ) ^ 7 ≤ 10 ^ 13)
    have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbnd
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at he'
  have hC : (C : ℝ) = 128 + (B : ℝ) / 1000 := by
    simp only [C, localGraphBound, B, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  have hCA : 4 * (C : ℝ) ≤ A := by rw [hC, hA]; nlinarith [B.coe_nonneg]
  have hCe : ((C * e : ℝ≥0) : ℝ) ≤ (A * δ : ℝ≥0) := by
    change (C : ℝ) * (e : ℝ) ≤ (A : ℝ) * δ
    have h₁ := mul_le_mul_of_nonneg_left he C.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right hCA δ.coe_nonneg
    nlinarith
  refine ⟨v, hv, hvinc, hvclip, ?_⟩
  intro y hy
  obtain ⟨hv0, hv1, hv2⟩ := hvbounds y hy
  exact ⟨hv0.trans (mul_le_mul_of_nonneg_right hCe hs.le), hv1.trans hCe,
    hv2.trans (div_le_div_of_nonneg_right hCe hs.le)⟩

end CutoffData
end Reifenberg
