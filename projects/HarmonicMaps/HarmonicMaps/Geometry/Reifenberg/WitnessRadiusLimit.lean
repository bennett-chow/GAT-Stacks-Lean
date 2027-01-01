/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitAffineOffset
import HarmonicMaps.Topology.MetricSpace.WitnessRadiusEnvelope

/-! The geometric envelope equals its capped stopping radius on the actual
Reifenberg limit, provided the assigned above-cap planes are the fallback plane. -/
open Set Metric
open scoped NNReal ENNReal
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : ℝ} (Good : E → ℝ → Prop)
  (P : AffineSubspace ℝ E) {M₁ M₂ : ℝ≥0}

/-- The actual limit stays in the capped region of the geometric envelope.
The original finite-graph budget suffices; existence and coherence of the
input family are retained as genuine hypotheses. -/
theorem witnessRadiusEnvelope_le_cap_on_range_limitMap
    (d : CutoffData (witnessRadiusEnvelope (1 / 2) R Good (P : Set E)) M₁ M₂)
    {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
    (hF : IsReifenbergSubspaceFamily k δ
      (witnessRadiusEnvelope (1 / 2) R Good (P : Set E)) L)
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (hR : 0 ≤ R)
    (hfallback : ∀ x ∈ ball (0 : E) 1, ∀ r,
      witnessRadiusEnvelope (1 / 2) R Good (P : Set E) x < r →
      R ≤ r → r < 2 → L x r = P)
    {x : E} (hx : x ∈ range (d.limitMap hF) ∩ ball (0 : E) 1) :
    witnessRadiusEnvelope (1 / 2) R Good (P : Set E) x ≤ R := by
  let c := witnessRadiusEnvelope (1 / 2) R Good (P : Set E) x
  by_contra h
  have hRc : R < c := lt_of_not_ge h
  have hc0 : 0 < c := hR.trans_lt hRc
  have hc2 : c < 2 := (hF.cutoff_bounds x hx.2).2
  let r := min (3 * c / 2) ((c + 2) / 2)
  have hcr : c < r := lt_min (by linarith) (by linarith)
  have hr2 : r < 2 := (min_le_right _ _).trans_lt (by linarith)
  have hrr : r ≤ 3 * c / 2 := min_le_left _ _
  have hr : 0 < r := hc0.trans hcr
  have hplane : L x r = P := hfallback x hx.2 r hcr (hRc.trans hcr).le hr2
  have hH := d.hausdorffEDist_range_limitMap_inter_ball_le hF hsmall hx hcr hr2
  rw [hplane] at hH
  have hED : infEDist x (P : Set E) ≤
      ENNReal.ofReal ((33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) * r) :=
    (infEDist_anti (inter_subset_left : (P : Set E) ∩ ball x r ⊆ (P : Set E))).trans
      ((infEDist_le_hausdorffEDist_of_mem
        (show x ∈ range (d.limitMap hF) ∩ ball x r from ⟨hx.1, mem_ball_self hr⟩)).trans hH)
  have hdist : infDist x (P : Set E) ≤
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) * r := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hED
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    exact ht
  have hA : (1 : ℝ) ≤ graphBound M₁ M₂ := by
    have hA' : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
      unfold graphBound
      calc
        1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
        _ ≤ _ := le_add_of_nonneg_right zero_le
    exact_mod_cast hA'
  have hsmall' : (graphBound M₁ M₂ : ℝ) * (δ : ℝ) ≤ 1 / 100000 := by
    exact_mod_cast hsmall
  have hδA : (δ : ℝ) ≤ (graphBound M₁ M₂ : ℝ) * (δ : ℝ) := by
    nlinarith [δ.coe_nonneg]
  have hα : 3 * ((33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ)) < 1 := by
    nlinarith
  have hcost := witnessRadiusEnvelope_le_fallback (1 / 2) R Good (P : Set E) x
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div,
    inv_inv] at hcost
  have hcDist : c ≤ 2 * infDist x (P : Set E) := by
    rcases le_max_iff.mp hcost with hcap | hdist
    · exact (hRc.not_ge hcap).elim
    · exact hdist
  have hnonneg : 0 ≤ (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (δ : ℝ) := by positivity
  have hupper := mul_le_mul_of_nonneg_left hrr hnonneg
  have hstrict := mul_lt_mul_of_pos_right hα hc0
  nlinarith

/-- On the actual limit, the unified envelope gives precisely the original
capped stopping radius, with its original strict-witness definition. -/
theorem witnessRadiusEnvelope_eq_truncated_on_range_limitMap
    (d : CutoffData (witnessRadiusEnvelope (1 / 2) R Good (P : Set E)) M₁ M₂)
    {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
    (hF : IsReifenbergSubspaceFamily k δ
      (witnessRadiusEnvelope (1 / 2) R Good (P : Set E)) L)
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (hR : 0 ≤ R)
    (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 R))
    (hfallback : ∀ x ∈ ball (0 : E) 1, ∀ r,
      witnessRadiusEnvelope (1 / 2) R Good (P : Set E) x < r →
      R ≤ r → r < 2 → L x r = P)
    {x : E} (hx : x ∈ range (d.limitMap hF) ∩ ball (0 : E) 1) :
    witnessRadiusEnvelope (1 / 2) R Good (P : Set E) x =
      truncatedWitnessRadius (1 / 2) R Good x := by
  have hcap := d.witnessRadiusEnvelope_le_cap_on_range_limitMap Good P hF hsmall hR
    hfallback hx
  have heq := min_witnessRadiusEnvelope (1 / 2) (by norm_num) hR Good hmono (P : Set E) x
  rwa [min_eq_right hcap] at heq

end Reifenberg.CutoffData

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Physical cap restoration for the actual factor-two normalized envelope.
The actual family and its original graph budget suffice. -/
theorem physical_witnessRadiusEnvelope_le_cap_on_normalized_limit
    {τ : ℝ} (Good : E → ℝ → Prop) (P : Submodule ℝ E)
    {M₁ M₂ : ℝ≥0} {k : ℕ} {Δ : ℝ≥0}
    {L : E → ℝ → AffineSubspace ℝ E}
    (D : CutoffData (fun z =>
      witnessRadiusEnvelope (1 / 2) τ Good (P : Set E) ((2 : ℝ) • z) / 2) M₁ M₂)
    (hF : IsReifenbergSubspaceFamily k Δ (fun z =>
      witnessRadiusEnvelope (1 / 2) τ Good (P : Set E) ((2 : ℝ) • z) / 2)
      (fun z r => (L ((2 : ℝ) • z) (2 * r)).map
        (AffineMap.homothety (0 : E) (1 / 2))))
    (hsmall : graphBound M₁ M₂ * Δ ≤ 1 / 100000) (hτ : 0 ≤ τ)
    (hfallback : ∀ z r, τ ≤ r → L z r = P.toAffineSubspace)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) :
    witnessRadiusEnvelope (1 / 2) τ Good (P : Set E) x ≤ τ := by
  let c := witnessRadiusEnvelope (1 / 2) τ Good (P : Set E) x
  let α := (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)
  have hx1 : (1 / 2 : ℝ) • x ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_zero_right, norm_smul]
    norm_num only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hn : ‖x‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hx2
    linarith only [hn]
  have hscale : (2 : ℝ) • ((1 / 2 : ℝ) • x) = x := by simp [smul_smul]
  have hc4 : c < 4 := by
    have hh := (hF.cutoff_bounds _ hx1).2
    rw [hscale] at hh
    change c / 2 < 2 at hh
    linarith only [hh]
  by_contra hh
  have hτc : τ < c := lt_of_not_ge hh
  have hc0 : 0 < c := hτ.trans_lt hτc
  let r := min (3 * c / 2) ((c + 4) / 2)
  have hcr : c < r := lt_min (by linarith only [hc0]) (by linarith only [hc4])
  have hr4 : r < 4 := (min_le_right _ _).trans_lt (by linarith only [hc4])
  have hrr : r ≤ 3 * c / 2 := min_le_left _ _
  have hoff := D.infDist_physical_plane_le_of_mem_normalized_limit hF hsmall hx hx2 hcr hr4
  rw [hfallback x r (hτc.trans hcr).le] at hoff
  change infDist x (P : Set E) ≤ α * r at hoff
  have hcost := witnessRadiusEnvelope_le_fallback (1 / 2) τ Good (P : Set E) x
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div, inv_inv] at hcost
  have hcDist : c ≤ 2 * infDist x (P : Set E) := by
    rcases le_max_iff.mp hcost with hcap | hdist
    · exact (hτc.not_ge hcap).elim
    · exact hdist
  have hA : (1 : ℝ) ≤ graphBound M₁ M₂ := by
    have hA' : (1 : ℝ≥0) ≤ graphBound M₁ M₂ := by
      unfold graphBound
      calc
        1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
        _ ≤ _ := le_add_of_nonneg_right zero_le
    exact_mod_cast hA'
  have hsmall' : (graphBound M₁ M₂ : ℝ) * (Δ : ℝ) ≤ 1 / 100000 := by
    exact_mod_cast hsmall
  have hΔA : (Δ : ℝ) ≤ (graphBound M₁ M₂ : ℝ) * (Δ : ℝ) := by
    nlinarith only [hA, Δ.coe_nonneg]
  have hα : 3 * α < 1 := by dsimp only [α]; nlinarith only [hsmall', hΔA]
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hrr' := mul_le_mul_of_nonneg_left hrr hα0
  have hstrict := mul_lt_mul_of_pos_right hα hc0
  nlinarith only [hcDist, hoff, hrr', hstrict]

/-- A strict physical query at twice the cap bounds the actual normal offset.
This query is admissible even at a cap endpoint because cap restoration was
proved for the normalized actual limit. -/
theorem normal_offset_le_twice_cap_on_normalized_limit
    {τ : ℝ} (Good : E → ℝ → Prop) (P : Submodule ℝ E)
    {M₁ M₂ : ℝ≥0} {k : ℕ} {Δ : ℝ≥0}
    {L : E → ℝ → AffineSubspace ℝ E}
    (D : CutoffData (fun z =>
      witnessRadiusEnvelope (1 / 2) τ Good (P : Set E) ((2 : ℝ) • z) / 2) M₁ M₂)
    (hF : IsReifenbergSubspaceFamily k Δ (fun z =>
      witnessRadiusEnvelope (1 / 2) τ Good (P : Set E) ((2 : ℝ) • z) / 2)
      (fun z r => (L ((2 : ℝ) • z) (2 * r)).map
        (AffineMap.homothety (0 : E) (1 / 2))))
    (hsmall : graphBound M₁ M₂ * Δ ≤ 1 / 100000) (hτ : 0 < τ) (hτ2 : τ < 2)
    (hfallback : ∀ z r, τ ≤ r → L z r = P.toAffineSubspace)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) :
    ‖Pᗮ.starProjection x‖ ≤
      2 * ((33000 * (graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) * τ := by
  have hcap := D.physical_witnessRadiusEnvelope_le_cap_on_normalized_limit Good P hF
    hsmall hτ.le hfallback hx hx2
  have hoff := D.infDist_physical_plane_le_of_mem_normalized_limit hF hsmall hx hx2
    (r := 2 * τ) (by linarith only [hcap, hτ]) (by linarith only [hτ2])
  rw [hfallback x (2 * τ) (by linarith only [hτ])] at hoff
  have hnormal : ‖Pᗮ.starProjection x‖ = infDist x (P : Set E) := by
    simpa only [Submodule.orthogonal_orthogonal] using Pᗮ.norm_starProjection_eq_infDist x
  rw [hnormal]
  convert hoff using 1
  · rfl
  · ring

/-- The physical envelope on the normalized actual limit equals the ORIGINAL
open-ball, truncated stopping radius; no minimizing witness is required. -/
theorem physical_witnessRadiusEnvelope_eq_truncated_on_normalized_limit
    {τ : ℝ} (Good : E → ℝ → Prop) (P : Submodule ℝ E)
    {M₁ M₂ : ℝ≥0} {k : ℕ} {Δ : ℝ≥0}
    {L : E → ℝ → AffineSubspace ℝ E}
    (D : CutoffData (fun z =>
      witnessRadiusEnvelope (1 / 2) τ Good (P : Set E) ((2 : ℝ) • z) / 2) M₁ M₂)
    (hF : IsReifenbergSubspaceFamily k Δ (fun z =>
      witnessRadiusEnvelope (1 / 2) τ Good (P : Set E) ((2 : ℝ) • z) / 2)
      (fun z r => (L ((2 : ℝ) • z) (2 * r)).map
        (AffineMap.homothety (0 : E) (1 / 2))))
    (hsmall : graphBound M₁ M₂ * Δ ≤ 1 / 100000) (hτ : 0 ≤ τ)
    (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 τ))
    (hfallback : ∀ z r, τ ≤ r → L z r = P.toAffineSubspace)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) :
    witnessRadiusEnvelope (1 / 2) τ Good (P : Set E) x =
      truncatedWitnessRadius (1 / 2) τ Good x := by
  have hcap := D.physical_witnessRadiusEnvelope_le_cap_on_normalized_limit Good P hF
    hsmall hτ hfallback hx hx2
  have hh := min_witnessRadiusEnvelope (1 / 2) (by norm_num) hτ Good hmono (P : Set E) x
  rwa [min_eq_right hcap] at hh

end Reifenberg.CutoffData
