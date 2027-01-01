/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.StoppingRegularity
import HarmonicMaps.Geometry.NormalGraphSimilarity

/-!
# Full normal graphs on the actual physical annular image

The same normalized stopping graph gives full-disk inclusion, exact ambient
clipping and the complete scaled C² bound on the actual fourfold limit image.
The strict reference plane is transported together with its canonical
orthogonal projection. At positive physical cutoff the radius is exactly
one hundredth of that cutoff; the ambient image is not truncated.

Source: Chow--Jiang--Naber, Chapter9,
`p:annular_decomp:constructed_physical_graph`, working book v57.
Boundary truncation, annular coverage and packing remain separate conclusions.
-/

open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff Topology
noncomputable section

private theorem annular_fourfold_inverse_mem_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a x : E} (hx : x ∈ ball a 4) :
    (1 / 4 : ℝ) • (x - a) ∈ ball (0 : E) 1 := by
  have hxn : ‖x - a‖ < 4 := by simpa only [mem_ball, dist_eq_norm] using hx
  rw [mem_ball_zero_iff, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  linarith only [hxn]

private theorem annular_fourfold_plane_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : AffineSubspace ℝ E) (a q : E) (hq : q ∈ Q) :
    (AffineSubspace.mk' (a + (4 : ℝ) • q) Q.direction : Set E) =
      (fun y => a + (4 : ℝ) • y) '' (Q : Set E) := by
  ext y
  constructor
  · intro hy
    change y ∈ AffineSubspace.mk' (a + (4 : ℝ) • q) Q.direction at hy
    have hyq : y - (a + (4 : ℝ) • q) ∈ Q.direction := by
      simpa only [AffineSubspace.mem_mk', vsub_eq_sub] using hy
    let v := (1 / 4 : ℝ) • (y - (a + (4 : ℝ) • q))
    have hv : v ∈ Q.direction := Q.direction.smul_mem _ hyq
    have hpoint : q + v ∈ Q := by
      apply (AffineSubspace.vsub_right_mem_direction_iff_mem hq _).mp
      simpa only [vsub_eq_sub, add_sub_cancel_left] using hv
    refine ⟨q + v, hpoint, ?_⟩
    dsimp only [v]
    simp only [smul_add, smul_smul,
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]
    abel
  · rintro ⟨y, hy, rfl⟩
    have hyq : y - q ∈ Q.direction := by
      simpa only [vsub_eq_sub] using
        (AffineSubspace.vsub_right_mem_direction_iff_mem hq y).mpr hy
    change a + (4 : ℝ) • y ∈ AffineSubspace.mk' (a + (4 : ℝ) • q) Q.direction
    rw [AffineSubspace.mem_mk']
    simpa only [vsub_eq_sub, add_sub_add_left_eq_sub, ← smul_sub] using
      Q.direction.smul_mem (4 : ℝ) hyq

private theorem annular_fourfold_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : AffineSubspace ℝ E) [Nonempty Q] (a z : E) :
    let q : E := orthogonalProjection Q z
    (orthogonalProjection (AffineSubspace.mk' (a + (4 : ℝ) • q) Q.direction)
      (a + (4 : ℝ) • z) : E) = a + (4 : ℝ) • q := by
  dsimp only
  apply coe_orthogonalProjection_eq_iff_mem.mpr
  refine ⟨AffineSubspace.self_mem_mk' _ _, ?_⟩
  rw [AffineSubspace.direction_mk']
  simpa only [vsub_eq_sub, add_sub_add_left_eq_sub, ← smul_sub] using
    Q.directionᗮ.smul_mem (4 : ℝ)
      (vsub_orthogonalProjection_mem_direction_orthogonal Q z)

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (D : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

omit [FiniteDimensional ℝ E] in
private theorem annular_fourfold_reference_nonempty {a x : E}
    (hx : x ∈ ball a 4) (hc : 0 < 4 * c ((1 / 4 : ℝ) • (x - a))) :
    let z := (1 / 4 : ℝ) • (x - a)
    Nonempty (L z (min ((101 / 100 : ℝ) * c z) ((c z + 2) / 2))) := by
  let z := (1 / 4 : ℝ) • (x - a)
  have hz : z ∈ ball (0 : E) 1 := annular_fourfold_inverse_mem_ball hx
  have hcz : 0 < c z := by change 0 < 4 * c z at hc; linarith only [hc]
  have hcz2 := (hF.cutoff_bounds z hz).2
  have hlo : c z < min ((101 / 100 : ℝ) * c z) ((c z + 2) / 2) :=
    lt_min (by linarith) (by linarith)
  have hhi : min ((101 / 100 : ℝ) * c z) ((c z + 2) / 2) < 2 :=
    (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨p, hp, _⟩ := hF.intersects z hz _ (hcz.trans hlo) hlo.le hhi.le
  exact ⟨⟨p, hp⟩⟩

/-- The actual fourfold limit image has a full normal graph at positive physical
cutoff. Its center is the orthogonal projection onto the physical image of the
strict normalized reference plane. One graph carries exact ambient clipping and
the summed normalized C² bound. No truncation of the actual range is asserted. -/
theorem range_fourfold_limitMap_exists_graph_at_positive_cutoff
    (a x : E) (hxball : x ∈ ball a 4)
    (hxrange : x ∈ range (fun p => a + (4 : ℝ) • D.limitMap hF p))
    (hc : 0 < 4 * c ((1 / 4 : ℝ) • (x - a))) {δgraph : ℝ} :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    ((B₂ * δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δgraph / 200) →
      let z := (1 / 4 : ℝ) • (x - a)
      let Q := L z (min ((101 / 100 : ℝ) * c z) ((c z + 2) / 2))
      letI : NormedSpace ℝ Q.direction := Q.direction.normedSpace
      letI : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
      letI : Nonempty Q := annular_fourfold_reference_nonempty hF hxball hc
      let q : E := orthogonalProjection Q z
      let qphys := a + (4 : ℝ) • q
      let Qphys := AffineSubspace.mk' qphys Q.direction
      let r := 4 * c z / 100
      (Qphys : Set E) = (fun y => a + (4 : ℝ) • y) '' (Q : Set E) ∧
      (orthogonalProjection Qphys x : E) = qphys ∧
      ∃ G : Q.direction → Q.directionᗮ, ContDiffOn ℝ 2 G (ball 0 r) ∧
        (fun v : Q.direction => qphys + (v : E) + (G v : E)) '' ball 0 r ⊆
          range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∧
        range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball x r =
          (fun v : Q.direction => qphys + (v : E) + (G v : E)) ''
            ball 0 r ∩ ball x r ∧
        dist qphys x ≤ δgraph * r ∧
        ∀ v ∈ ball (0 : Q.direction) r,
          ‖G v‖ + r * ‖fderiv ℝ G v‖ + r ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤
            δgraph * r := by
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
  let B₁ := F B₀
  let B₂ := F B₁
  dsimp only
  intro hbudget
  have hreg : B₂ * δ ≤ 1 / 100000 := by
    exact_mod_cast hbudget.trans (min_le_left _ _)
  have hgraph : (B₂ : ℝ) * (δ : ℝ) ≤ δgraph / 200 := by
    simpa only [NNReal.coe_mul] using hbudget.trans (min_le_right _ _)
  let z := (1 / 4 : ℝ) • (x - a)
  have hz : z ∈ ball (0 : E) 1 := annular_fourfold_inverse_mem_ball hxball
  have hcz : 0 < c z := by change 0 < 4 * c z at hc; linarith only [hc]
  have hzx : a + (4 : ℝ) • z = x := by
    simp only [z, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]
    abel
  have hzrange : z ∈ range (D.limitMap hF) := by
    rcases hxrange with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    change D.limitMap hF p = (1 / 4 : ℝ) • (x - a)
    rw [← hp, add_sub_cancel_left, smul_smul]
    norm_num
  let Q := L z (min ((101 / 100 : ℝ) * c z) ((c z + 2) / 2))
  let : NormedSpace ℝ Q.direction := Q.direction.normedSpace
  let : NormedSpace ℝ Q.directionᗮ := Q.directionᗮ.normedSpace
  let : Nonempty Q := annular_fourfold_reference_nonempty hF hxball hc
  let q : E := orthogonalProjection Q z
  let r₀ := c z / 100
  let e₀ := coherenceError (ball 0 1) c L z (c z) ((10 : ℝ) ^ 13)
  let e := e₀.toReal
  let Creg : ℝ≥0 := 200 * B₂
  have hr₀ : 0 < r₀ := div_pos hcz (by norm_num)
  have he₀ : e₀ ≤ ENNReal.ofReal (δ : ℝ) := by
    apply (coherenceError_le_iff hcz).mpr
    intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
    rw [← ENNReal.ofReal_mul δ.coe_nonneg]
    exact hF.coherent z hz (c z) hcz le_rfl y₁ hy₁ y₂ hy₂
      s₁ s₂ hl₁ hh₁ hl₂ hh₂
  have heδ : e ≤ (δ : ℝ) := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he₀
    rwa [ENNReal.toReal_ofReal δ.coe_nonneg] at ht
  have hcoef : (Creg : ℝ) * e ≤ δgraph := by
    have hBe := mul_le_mul_of_nonneg_left heδ B₂.coe_nonneg
    change (200 * (B₂ : ℝ)) * e ≤ δgraph
    nlinarith only [hBe, hgraph]
  obtain ⟨g, hg, hin, heq, hoff, hjet⟩ :=
    D.range_limitMap_exists_graph_at_positive_cutoff hF hz hzrange hcz hreg
  have hoff' : dist q z ≤ δgraph * r₀ :=
    hoff.trans (mul_le_mul_of_nonneg_right hcoef hr₀.le)
  have hjet' : ∀ v ∈ ball (0 : Q.direction) r₀,
      ‖g v‖ + r₀ * ‖fderiv ℝ g v‖ + r₀ ^ 2 * ‖fderiv ℝ (fderiv ℝ g) v‖ ≤
        δgraph * r₀ := by
    intro v hv
    exact (hjet v hv).trans (mul_le_mul_of_nonneg_right hcoef hr₀.le)
  have hsim := Q.direction.exists_normalGraph_on_similarity
    a z q (by norm_num : (0 : ℝ) < 4) g hg hin heq hoff' hjet'
  have hr : 4 * (c z / 100) = 4 * c z / 100 := by ring
  have hset : (fun y => a + (4 : ℝ) • y) '' range (D.limitMap hF) =
      range (fun p => a + (4 : ℝ) • D.limitMap hF p) :=
    (Set.range_comp' (fun y => a + (4 : ℝ) • y) (D.limitMap hF)).symm
  have hproj := annular_fourfold_projection Q a z
  change (orthogonalProjection (AffineSubspace.mk' (a + (4 : ℝ) • q) Q.direction)
    (a + (4 : ℝ) • z) : E) = a + (4 : ℝ) • q at hproj
  rw [hzx] at hproj
  refine ⟨annular_fourfold_plane_image Q a q (orthogonalProjection_mem z), hproj, ?_⟩
  simpa only [hr, hzx, hset] using hsim

end Reifenberg.CutoffData
