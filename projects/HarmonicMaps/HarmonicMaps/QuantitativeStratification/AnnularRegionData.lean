/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/

import HarmonicMaps.QuantitativeStratification.AnnularGraph
import HarmonicMaps.QuantitativeStratification.AnnularParameters
import HarmonicMaps.Geometry.Reifenberg.Parametrization
import HarmonicMaps.QuantitativeStratification.AnnularTerminalCover
import HarmonicMaps.Geometry.Reifenberg.LimitPacking
import HarmonicMaps.MeasureTheory.VariableTube
/-!
# Relative annular data on the same actual truncated image

The graph, topology, and outer mass bounds use the same actual D/hF.
The last leaf consumes precisely the physical pointwise conclusion already
returned by the Gram joint producer, and changes only the center window,
contained-ball clipping, and theta-eight versus theta-four comparison.
No annular predicate, alternate carrier, all-source Good identity, ambient
local-flatness statement, or full outer-ball tube equality is introduced.

Source: Chapter8, `d:annular_regions:annular_regions`, working book v100.
-/

open Set Metric MeasureTheory Filter EuclideanGeometry
open scoped NNReal ENNReal Topology
noncomputable section
open scoped ContDiff

private theorem original_two_ball_mem_anchor_four
    {E : Type*} [PseudoMetricSpace E] {o a x : E}
    (ha : a ∈ ball o 1) (hx : x ∈ ball o 2) : x ∈ ball a 4 := by
  have hxo : dist x o < 2 := hx
  have hoa : dist o a < 1 := by simpa only [mem_ball, dist_comm] using ha
  exact (dist_triangle x o a).trans_lt (by linarith only [hxo, hoa])

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (D : CutoffData c M₁ M₂) {k : ℕ} {Δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k Δ c L)

/-- The same full-seed parametrization gives an open parameter domain for the
radius-two truncation. This asserts an embedded topological carrier, without
an ambient flattening or a single parameter-ball assertion. -/
theorem exists_fourfold_truncated_range_open_parametrization
    (hsmall : graphBound M₁ M₂ * Δ ≤ 1 / 100000) (a o : E) :
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    ∃ f : EuclideanSpace ℝ (Fin k) → E,
      Topology.IsClosedEmbedding f ∧ range f = K ∧
      IsOpen {p | f p ∈ ball o 2} ∧
      range (fun p : {p | f p ∈ ball o 2} => f p) = K ∩ ball o 2 := by
  dsimp only
  let S := L 0 ((c 0 + 2) / 2)
  let : Nonempty S := (hF.seed_scale_properties.2.2.2.mono inter_subset_left).to_subtype
  obtain ⟨e, _he0, _henorm, hemb, _hrange, _⟩ :=
    D.exists_limitMap_euclidean_parametrization hF hsmall
  let f : EuclideanSpace ℝ (Fin k) → E :=
    fun p => a + (4 : ℝ) • D.limitMap hF (e p)
  have hfcont : Continuous f :=
    continuous_const.add (continuous_const.smul hemb.continuous)
  have hfinj : Function.Injective f := by
    intro p q hpq
    apply hemb.injective
    change a + (4 : ℝ) • D.limitMap hF (e p) =
      a + (4 : ℝ) • D.limitMap hF (e q) at hpq
    exact (smul_right_injective E (by norm_num : (4 : ℝ) ≠ 0)) (add_left_cancel hpq)
  have hfclosed : IsClosedMap f :=
    ((isClosedMap_add_left a).comp
      (isClosedMap_smul_of_ne_zero (by norm_num : (4 : ℝ) ≠ 0))).comp hemb.isClosedMap
  have hfrange : range f = range (fun p => a + (4 : ℝ) • D.limitMap hF p) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨e p, rfl⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨q, hq⟩ := e.surjective p
      exact ⟨q, by simp only [f, hq]⟩
  refine ⟨f, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hfcont hfinj hfclosed, hfrange, isOpen_ball.preimage hfcont, ?_⟩
  rw [← hfrange]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p, rfl⟩, p.property⟩
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨⟨p, hp⟩, rfl⟩

/-- The existing physical stopped graph gives relative graphical regularity
of the exact truncated image. The full graph disk remains in the ambient
actual image, including when its stopping ball crosses the outer boundary. -/
theorem range_fourfold_limitMap_exists_relative_graph
    (a o x : E) (ha : a ∈ ball o 1)
    (hx : x ∈ range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 2)
    (hc : 0 < 4 * c ((1 / 4 : ℝ) • (x - a))) {δgraph : ℝ} :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (localGraphBound M₁ M₂ + 1)
    ((F (F B₀) * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δgraph / 200) →
      let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
      let r := 4 * c ((1 / 4 : ℝ) • (x - a)) / 100
      ∃ (P : Submodule ℝ E) (q : E),
        letI : NormedSpace ℝ P := P.normedSpace
        letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
        Module.finrank ℝ P = k ∧
        (orthogonalProjection (AffineSubspace.mk' q P) x : E) = q ∧
        ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 r) ∧
          (fun v : P => q + (v : E) + (G v : E)) '' ball 0 r ⊆ K ∧
          (K ∩ ball o 2) ∩ ball x r =
            ((fun v : P => q + (v : E) + (G v : E)) '' ball 0 r ∩
              ball x r) ∩ ball o 2 ∧
          dist q x ≤ δgraph * r ∧
          ∀ v ∈ ball (0 : P) r,
            ‖G v‖ + r * ‖fderiv ℝ G v‖ + r ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤
              δgraph * r := by
  dsimp only
  intro hbudget
  have hx4 := original_two_ball_mem_anchor_four ha hx.2
  let z : E := (1 / 4 : ℝ) • (x - a)
  have hz : z ∈ ball (0 : E) 1 := by
    have hxn : ‖x - a‖ < 4 := by simpa only [mem_ball, dist_eq_norm] using hx4
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith only [hxn]
  have hcz : 0 < c z := by change 0 < 4 * c z at hc; linarith only [hc]
  let t := min ((101 / 100 : ℝ) * c z) ((c z + 2) / 2)
  have hct : c z < t := by
    exact lt_min (by nlinarith only [hcz])
      (by linarith only [(hF.cutoff_bounds z hz).2])
  have ht2 : t ≤ 2 := (min_le_right _ _).trans (by
    linarith only [(hF.cutoff_bounds z hz).2])
  have hdim := (hF.dimension z hz t (hcz.trans hct) hct.le ht2).2
  obtain ⟨_hplane, hprojection, G, hG, hin, heq, hoff, hjet⟩ :=
    D.range_fourfold_limitMap_exists_graph_at_positive_cutoff hF a x hx4 hx.1 hc hbudget
  refine ⟨(L z t).direction, _, hdim, hprojection, G, hG, hin, ?_, hoff, hjet⟩
  calc
    _ = (range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩
        ball x (4 * c z / 100)) ∩ ball o 2 := by ext y; simp only [mem_inter_iff]; tauto
    _ = _ := congrArg (fun S : Set E => S ∩ ball o 2) heq

end Reifenberg.CutoffData

namespace DeGiorgi

private theorem assigned_physical_plane_score_and_approximation
    {d n : ℕ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (o a : EuclideanSpace ℝ (Fin d))
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20))
    (hstat : IsDomainStationary hu) (ha : a ∈ ball o 1)
    {k : ℕ} (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hP₀ : Module.finrank ℝ P₀ = k) {σ Λ β ξ : ℝ} (hξ : 0 ≤ ξ)
    (hglobal : weakSymmetryEnergy hu P₀ a 8 < σ)
    (henergy : (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ Δ : ℝ≥0}
    (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hF : IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
    (D : Reifenberg.CutoffData (fun x => c ((2 : ℝ) • x) / 2) M₁ M₂)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (hback : ∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace)
    (hfine : ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
      ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (w : EuclideanSpace ℝ (Fin d)),
        z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3 ∧ dist z x < 3 * r / 4 ∧
        Module.finrank ℝ P = k ∧
        weakSymmetryEnergy (fun j => (hu j).compAddSmul a two_ne_zero)
          P z ((10 : ℝ) ^ 16 * r) < σ ∧
        w - z ∈ Pᗮ ∧ ‖w - z‖ ≤ ξ * r ∧ L x r = AffineSubspace.mk' w P)
    (hbudget : 3 * (4 * (10 : ℝ) ^ 16) ^ d * σ +
      2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) + ξ) ^ 2) *
        ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
          ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)) < β)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball a 4)
    {r : ℝ} (hr : 0 < r) (hcr : 2 * c ((1 / 2 : ℝ) • (x - a)) < r) (hr4 : r ≤ 4) :
    let Q := (L ((1 / 2 : ℝ) • (x - a)) (r / 2)).map
      ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) a).toAffineMap.comp
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) 2))
    Module.finrank ℝ Q.direction = k ∧ weakSymmetryEnergy hu Q.direction x r < β ∧
      hausdorffEDist
        (range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball x r)
        ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball x r) ≤
          ENNReal.ofReal ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) * r) := by
  let hw := fun j => (hu j).compAddSmul a two_ne_zero
  let Ωw := (fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹' ball o 20
  let y := (1 / 2 : ℝ) • (x - a)
  let z := (1 / 4 : ℝ) • (x - a)
  let s := r / 2
  let t := r / 4
  let f₂ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (AffineEquiv.constVAdd ℝ _ a).toAffineMap.comp (AffineMap.homothety 0 2)
  let f₄ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (AffineEquiv.constVAdd ℝ _ a).toAffineMap.comp (AffineMap.homothety 0 4)
  let Q := (L y s).map f₂
  have hf₂ (w : EuclideanSpace ℝ (Fin d)) : f₂ w = a + (2 : ℝ) • w := by
    simp [f₂, AffineMap.homothety_apply]
  have hf₄ (w : EuclideanSpace ℝ (Fin d)) : f₄ w = a + (4 : ℝ) • w := by
    simp [f₄, AffineMap.homothety_apply]
  have h2z : (2 : ℝ) • z = y := by
    dsimp only [y, z]
    rw [smul_smul]
    norm_num
  have hhalfy : (1 / 2 : ℝ) • y = z := by
    dsimp only [y, z]
    rw [smul_smul]
    norm_num
  have hcenter : a + (2 : ℝ) • y = x := by
    dsimp only [y]
    rw [smul_smul]
    norm_num
  have hcenter₄ : a + (4 : ℝ) • z = x := by
    dsimp only [z]
    rw [smul_smul]
    norm_num
  have h2t : 2 * t = s := by dsimp only [t, s]; ring
  have h2s : 2 * s = r := by dsimp only [s]; ring
  have h4t : 4 * t = r := by dsimp only [t]; ring
  have hxnorm : ‖x - a‖ < 4 := by simpa only [mem_ball, dist_eq_norm] using hx.2
  have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    rw [mem_ball_zero_iff]
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hxnorm]
  have hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_ball_zero_iff]
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith only [hxnorm]
  have hzrange : z ∈ range (D.limitMap hF) := by
    obtain ⟨p, hp⟩ := hx.1
    refine ⟨p, ?_⟩
    dsimp only [z]
    rw [← hp, add_sub_cancel_left, smul_smul]
    norm_num
  have h4w : ball (0 : EuclideanSpace ℝ (Fin d)) 4 ⊆ Ωw := by
    have ha8 : ball a 8 ⊆ ball o 20 := by
      apply ball_subset_ball'
      have hh : dist a o < 1 := ha
      linarith only [hh]
    have hh := Metric.preimage_add_smul_ball a (0 : EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < 2) 4
    simp only [smul_zero, add_zero, show (2 : ℝ) * 4 = 8 by norm_num] at hh
    rw [← hh]
    exact preimage_mono ha8
  have hglobalw : weakSymmetryEnergy hw P₀ 0 4 < σ := by
    simpa only [hw, weakSymmetryEnergy_compAddSmul hu P₀ a 0
      (by norm_num : (0 : ℝ) < 2) 4, smul_zero, add_zero,
      show (2 : ℝ) * 4 = 8 by norm_num] using hglobal
  have henergyw : (∫ w in Ωw, weakEnergyDensity hw w) ≤
      (2 : ℝ) ^ (2 - (d : ℝ)) * Λ := by
    have heq : (∫ w in Ωw, weakEnergyDensity hw w) =
        (2 : ℝ) ^ (2 - (d : ℝ)) * ∫ w in ball o 20, weakEnergyDensity hu w := by
      dsimp only [Ωw, hw]
      simp_rw [weakEnergyDensity_compAddSmul]
      rw [integral_const_mul, integral_comp_add_smul volume (weakEnergyDensity hu) a
        two_ne_zero, finrank_euclideanSpace_fin, smul_eq_mul]
      rw [abs_of_pos (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) d)),
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_two, Real.rpow_natCast]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left henergy (Real.rpow_nonneg (by norm_num) _)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hs2 : s ≤ 2 := by dsimp only [s]; linarith only [hr4]
  have hcs : c y < s := by change 2 * c y < r at hcr; dsimp only [s]; linarith only [hcr]
  have hassigned := weakSymmetryEnergy_direction_le_on_actual_annular_limit_of_normal_shifts
    (hstat.compAddSmul a two_ne_zero) (measurableSet_ball.preimage (by fun_prop))
    P₀ hP₀ hξ h4w hglobalw henergyw L hF D hsmall hback hfine
    (by simpa only [hhalfy] using hzrange) hy hs hs2 hcs
  have hdir : Q.direction = (L y s).direction := by
    dsimp only [Q]
    rw [AffineSubspace.map_direction]
    have hlin : f₂.linear = (2 : ℝ) • LinearMap.id := by
      ext w
      simp [f₂, AffineMap.homothety_linear]
    rw [hlin, Submodule.map_smul _ _ _ two_ne_zero, Submodule.map_id]
  change Module.finrank ℝ Q.direction = k ∧ _
  refine ⟨by rw [hdir]; exact hassigned.1, ?_, ?_⟩
  · have hh := hassigned.2.trans_lt hbudget
    rw [hdir]
    simpa only [hw, weakSymmetryEnergy_compAddSmul hu (L y s).direction a y
      (by norm_num : (0 : ℝ) < 2) s, hcenter, h2s] using hh
  · have hct : c ((2 : ℝ) • z) / 2 < t := by
      rw [h2z]
      dsimp only [t]
      change 2 * c y < r at hcr
      linarith only [hcr]
    have ht2 : t < 2 := by dsimp only [t]; linarith only [hr4]
    have happrox := D.hausdorffEDist_range_limitMap_inter_ball_le hF hsmall
      ⟨hzrange, hz⟩ hct ht2
    rw [h2z, h2t] at happrox
    have hmap : ((L y s).map (AffineMap.homothety 0 (1 / 2))).map f₄ = Q := by
      rw [AffineSubspace.map_map]
      change (L y s).map _ = (L y s).map f₂
      apply congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ]
        EuclideanSpace ℝ (Fin d) => (L y s).map f)
      apply AffineMap.ext
      intro w
      simp only [AffineMap.comp_apply, AffineMap.homothety_apply,
        vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, hf₄, hf₂, smul_smul,
        show (4 : ℝ) * (1 / 2) = 2 by norm_num]
    have hpre : f₄ ⁻¹' ball x r = ball z t := by
      have heq : (f₄ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
          (fun w => a + (4 : ℝ) • w) := funext hf₄
      rw [heq]
      simpa only [hcenter₄, h4t] using
        Metric.preimage_add_smul_ball a z (by norm_num : (0 : ℝ) < 4) t
    have himage (S : Set (EuclideanSpace ℝ (Fin d))) :
        f₄ '' (S ∩ ball z t) = (f₄ '' S) ∩ ball x r := by
      rw [← hpre, image_inter_preimage]
    have hedist (v w : EuclideanSpace ℝ (Fin d)) :
        edist (f₄ v) (f₄ w) = ((4 : ℝ≥0) : ℝ≥0∞) * edist v w := by
      rw [hf₄, hf₄, edist_dist, edist_dist, dist_add_left, dist_smul₀]
      norm_num only [Real.norm_ofNat]
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hrange : f₄ '' range (D.limitMap hF) =
        range (fun p => a + (4 : ℝ) • D.limitMap hF p) := by
      rw [← range_comp]
      congr 1
      exact funext fun p => hf₄ (D.limitMap hF p)
    have hscaled := mul_le_mul_right happrox ((4 : ℝ≥0) : ℝ≥0∞)
    rw [← Metric.hausdorffEDist_image_of_edist_eq_mul f₄ (K := 4)
      (by norm_num) hedist, himage, himage, hrange] at hscaled
    change hausdorffEDist _
      (((((L y s).map (AffineMap.homothety 0 (1 / 2))).map f₄ :
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Set _) ∩ ball x r) ≤ _ at hscaled
    rw [hmap] at hscaled
    norm_num only [ENNReal.coe_ofNat] at hscaled
    apply hscaled.trans_eq
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp only [t]
    ring


/-- Exact transfer of the joint producer's physical pointwise conclusion to
contained balls of the original radius-two truncation. The zero branch retains
the actual positive-radius density, and never evaluates energy at radius zero. -/
private theorem original_ball_annular_analytic_conditions_of_physical_joint
    {d n : ℕ} (hd : 0 < d)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (o a : EuclideanSpace ℝ (Fin d))
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20))
    (hstat : IsDomainStationary hu) (ha : a ∈ ball o 1)
    (K : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (δ ε ζ : ℝ) (hζδ : ζ ≤ δ) :
    let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
    (∀ x ∈ K ∩ ball a 4,
      0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
      (0 < c x →
        0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
          regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
      (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
        Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
        0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
          regularizedDirichletEnergy hu x 8 - density < ζ) ∧
      ∀ r : ℝ, ρ x < r → r ≤ 4 →
        IsQuantitativelySymmetric hu k δ x r ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε x r ∧
          ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
            Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
            hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
              ENNReal.ofReal (δ * r)) →
    let T := K ∩ ball o 2
    ∀ x ∈ T,
      0 ≤ ρ x ∧ ρ x = c x / 100 ∧
      (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
        regularizedDirichletEnergy hu x (ρ x)| < δ) ∧
      (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
        Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
        |regularizedDirichletEnergy hu x 4 - density| < δ) ∧
      ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
        IsQuantitativelySymmetric hu k δ x r ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε x r ∧
          ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
            Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
            hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
              ENNReal.ofReal (δ * r) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  dsimp only
  intro hpoints x hx
  let ρ := min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
  obtain ⟨hc0, hcap, hpositive, hzero, hscales⟩ :=
    hpoints x ⟨hx.1, original_two_ball_mem_anchor_four ha hx.2⟩
  have hρeq : ρ = c x / 100 := by dsimp only [ρ]; rw [min_eq_left hcap]
  have hρ0 : 0 ≤ ρ := by rw [hρeq]; positivity
  have hρ4 : ρ ≤ 4 := by rw [hρeq]; linarith only [hcap]
  have hball8 : ball x 8 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hxo : dist x o < 2 := hx.2
    linarith only [hxo]
  have hmono := hstat.monotoneOn_regularizedDirichletEnergy
    measurableSet_ball isBounded_ball x hball8
  have h48 : regularizedDirichletEnergy hu x 4 ≤ regularizedDirichletEnergy hu x 8 :=
    hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  change 0 ≤ ρ ∧ ρ = c x / 100 ∧ _
  refine ⟨hρ0, hρeq, ?_, ?_, ?_⟩
  · intro hρ
    change 0 < ρ at hρ
    have hcx : 0 < c x := by rw [hρeq] at hρ; linarith only [hρ]
    have hρenergy := hmono ⟨hρ, hρ4.trans (by norm_num)⟩
      ⟨by norm_num, by norm_num⟩ hρ4
    rw [abs_of_nonneg (sub_nonneg.mpr hρenergy)]
    exact ((sub_le_sub_right h48 _).trans_lt (hpositive hcx).2).trans_le hζδ
  · intro hρ
    change ρ = 0 at hρ
    have hcx : c x = 0 := by rw [hρeq] at hρ; linarith only [hρ]
    obtain ⟨density, hdensity, hlimit, _hgap0, hgap⟩ := hzero hcx
    have hdensity4 : density ≤ regularizedDirichletEnergy hu x 4 := by
      apply le_of_tendsto hlimit
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 4)] with t ht
      exact hmono ⟨ht.1, ht.2.le.trans (by norm_num)⟩
        ⟨by norm_num, by norm_num⟩ ht.2.le
    refine ⟨density, hdensity, hlimit, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hdensity4)]
    exact ((sub_le_sub_right h48 density).trans_lt hgap).trans_le hζδ
  · intro r hr hcontained
    have hr0 : 0 < r := hρ0.trans_lt hr
    have hr2 : r ≤ 2 := by
      have hh := diam_mono hcontained isBounded_ball
      rw [diam_ball_eq x hr0.le, diam_ball_eq o (by norm_num : (0 : ℝ) ≤ 2)] at hh
      linarith only [hh]
    obtain ⟨hsym, hnot, Q, hQ, hdim, hdist⟩ := hscales r hr (hr2.trans (by norm_num))
    refine ⟨hsym, hnot, Q, hQ, hdim, ?_⟩
    have heq : (K ∩ ball o 2) ∩ ball x r = K ∩ ball x r := by
      ext y
      constructor
      · exact fun hy => ⟨hy.1.1, hy.2⟩
      · exact fun hy => ⟨⟨hy.1, hcontained hy.2⟩, hy.2⟩
    simpa only [heq] using hdist

end DeGiorgi
end

/-!
# Original-source terminal alternatives with relative annular data

This theorem uses the complete V101 terminal producer once, with its
independent pinching tolerance chosen to equal the requested annular tolerance
before the map. It retains the same L/hF/D, every joint certificate, and all
terminal contents and mixed packing. The new conclusions concern T = K ∩ B₂(o).
The ambient tube is identified with the truncated tube only inside B₁(o).
Packing still uses the unit zero set, not the entire zero set of T.

Source: Chapter8 d:annular_regions:annular_regions and the V101 original-source
terminal-cover proposition. This is not a full annular-decomposition endpoint.
-/

open Set Metric MeasureTheory Filter EuclideanGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

open Classical in
/-- One original-source terminal construction supplies the relative graphical,
contained-ball symmetry/approximation and genuine-density pinching conditions
on its actual radius-two truncation, together with the ambient open complement
and exact original-unit-ball cover. All terminal data refer to that same family. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_rectifiable
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 2) \
                  ⋃ j, range (f j)) = 0) ∧
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 1 ∩ {x | c x = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_terminal_cover_full_rectifiable d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ :=
    hparameters Λ hΛ (δann := δann) (εann := εann) (ζ := δann) (ν := ν)
      hδann hεann hδann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hfullCover, halpha, hplane, hdata, hterminal⟩ := hgram
    right
    right
    refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hfullCover, halpha, hplane, hdata, ?_, hterminal⟩
    let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
    let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    let ε₀ := (2 : ℝ) ^ (d + 1) * (F * εann)
    let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
    let τ : ℝ := 1 / (10 : ℝ) ^ 16
    let cv := witnessRadiusEnvelope (1 / 2) τ
      (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
        1 k g ε₀ M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    let cn := fun z : EuclideanSpace ℝ (Fin d) => cv ((2 : ℝ) • z) / 2
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
    let ρ := fun x => min (c x) (2 * τ) / 100
    obtain ⟨_, _, _, _, _, _, hsmall, hbudget, _, _, _, hpoints⟩ := hdata
    have htop := D.exists_fourfold_truncated_range_open_parametrization hF hsmall a o
    have hanalytic := original_ball_annular_analytic_conditions_of_physical_joint
      hd o a hu hstat ha K c k δann εann δann le_rfl hpoints
    have htube := windowed_annular_limit_original_ball_decomposition
      hw P₀ k g ε₀ M a o D hF hsmall
    have hcv : LipschitzWith 2 cv := by
      have hh := lipschitzWith_witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
          1 k g ε₀ M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      rw [show (1 / 2 : ℝ≥0)⁻¹ = 2 by norm_num] at hh
      exact hh
    have hc : LipschitzWith 2 c := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hh := hcv.dist_le_mul ((1 / 2 : ℝ) • (x - a))
        ((1 / 2 : ℝ) • (y - a))
      rw [dist_smul₀, dist_sub_right, Real.dist_eq] at hh
      norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        NNReal.coe_ofNat] at hh
      change |2 * cv ((1 / 2 : ℝ) • (x - a)) -
        2 * cv ((1 / 2 : ℝ) • (y - a))| ≤ 2 * dist x y
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hh]
    have hρ : LipschitzWith (1 / 50) ρ := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hh := (hc.min_const (2 * τ)).dist_le_mul x y
      rw [Real.dist_eq] at hh
      change |min (c x) (2 * τ) / 100 - min (c y) (2 * τ) / 100| ≤
        ((1 / 50 : ℝ≥0) : ℝ) * dist x y
      rw [← sub_div, abs_div]
      norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 100),
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      norm_num only [τ, NNReal.coe_ofNat] at hh
      linarith only [hh]
    refine ⟨htop, ?_, hanalytic, hc, hρ, htube⟩
    intro x hx hxpositive
    have hρeq : ρ x = c x / 100 := (hanalytic x hx).2.1
    have hscale : 4 * cn ((1 / 4 : ℝ) • (x - a)) = c x := by
      dsimp only [cn, c]
      rw [smul_smul, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      ring
    have hcpositive : 0 < 4 * cn ((1 / 4 : ℝ) • (x - a)) := by
      rw [hscale]
      change 0 < ρ x at hxpositive
      rw [hρeq] at hxpositive
      linarith only [hxpositive]
    have hgraph := D.range_fourfold_limitMap_exists_relative_graph hF a o x ha hx
      hcpositive (δgraph := δann) hbudget
    dsimp only [cn, c, cv, hw, M, ε₀, F, τ] at hscale
    dsimp only [ρ, c, cv, hw, M, ε₀, F, τ] at hρeq
    simpa only [hscale, ← hρeq] using hgraph

open Classical in
/-- Retain the original public contract on the same construction. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_assigned
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 1 ∩ {x | c x = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_rectifiable d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, _hfullCover, hrest⟩ := hgram
    exact Or.inr (Or.inr ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hrest⟩)


open Classical in
/-- Forget only the two retained assigned-plane scalar bounds on the same
construction; the original public contract is unchanged. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_outer_mass
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 1 ∩ {x | c x = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_assigned d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, _halpha, _hplane, hrest⟩ := hgram
    exact Or.inr (Or.inr ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hrest⟩)


/-- The original mass windows follow by restriction on the same construction. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (17 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (17 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 1 ∩ {x | c x = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_outer_mass d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hdata, hgeometry, hterminal⟩ := hgram
    right
    right
    refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, ?_, hgeometry, hterminal⟩
    rcases hdata with
      ⟨hfiniteMeasure, hlocal, hcover, hphysical, hlimit, hinterior, hrest⟩
    refine ⟨hfiniteMeasure, hlocal, hcover, hphysical, ?_, ?_, hrest⟩
    · intro x hx hxb R hR hRcap
      exact hlimit x hx (ball_subset_ball (by norm_num) hxb) R hR hRcap
    · intro m hm x hx hxnorm r hr hrad
      apply hinterior m hm x hx (by linarith only [hxnorm]) r hr
      exact hrad.trans (mul_le_mul_of_nonneg_left (by linarith :
        (17 / 32 : ℝ) - ‖x‖ ≤ 25 / 32 - ‖x‖) (by positivity))

end DeGiorgi
end

/-!
# The full zero set of the same original-radius-two annular carrier

This one-call sibling retains every geometric, analytic and terminal conclusion
of the outer-mass producer. Only the existential marker constant is enlarged by
the dimensional actual-carrier bound. Its last union uses the zero set of the
literal capped reduced cutoff, hence the full T₀ of T = K ∩ B₂(o).

The cap is positive, so its zero set is exactly the zero set of the physical
cutoff. No full-B₂ tube identity, ambient flattening or different carrier is used.
-/

open Set Metric MeasureTheory Filter EuclideanGeometry
open scoped NNReal ENNReal Topology
noncomputable section
open scoped ContDiff
namespace DeGiorgi

private theorem capped_reduced_cutoff_eq_zero_iff (q : ℝ) :
    min q (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hm : min q (2 * (1 / (10 : ℝ) ^ 16)) = 0 := by
      exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    rcases le_total q (2 * (1 / (10 : ℝ) ^ 16)) with hq | hq
    · rwa [min_eq_left hq] at hm
    · rw [min_eq_right hq] at hm
      norm_num at hm
  · rintro rfl
    norm_num

open Classical in
/-- The same single original-source construction supplies relative annular data
and arbitrary-index packing for the full zero set of T = K ∩ B₂(o), together
with its unchanged finite parent markers. All choices still precede the map. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_rectifiable_zero
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 2) \
                  ⋃ j, range (f j)) = 0) ∧
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < (∞ : ℝ≥0∞)) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 2 ∩
                      {x | min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_rectifiable d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hν
  let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
  let Couter : ℝ := 2 * (163840000 * (1 + 4 * (49 / 64 : ℝ) / r₀)) ^ d
  have hCouter : 0 < Couter := by dsimp only [Couter, r₀]; positivity
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker + Couter,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, add_pos hCmarker hCouter, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hfullCover, halpha, hplane, hdata, hgeometry, hterminal⟩ := hgram
    right
    right
    refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hfullCover, halpha, hplane, hdata, hgeometry, ?_⟩
    have hupperOuter := hdata.2.2.2.2.1
    have hB₂ := hdata.2.2.2.2.2.2.2.1
    have hreg : _ ≤ (1 / 100000 : ℝ≥0) := NNReal.coe_le_coe.mp
      (hB₂.trans (min_le_left (1 / 100000 : ℝ) (δann / 200)))
    obtain ⟨w, s, J, hparent, hJ, hcover, B, E, F,
      hinventory, hcount, hcountLabels, hoff, hsum, hB, hE, hFsum, hpacking⟩ := hterminal
    refine ⟨w, s, J, hparent, hJ, hcover, B, E, F,
      hinventory, hcount, hcountLabels, hoff, hsum, hB, hE, hFsum, ?_⟩
    intro I z t hdisj hwindow hmeet
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
    let Fscale : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    let εmid := Fscale * εann
    let ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
    let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
    let Z := K ∩ ball o 2 ∩ {x | c x = 0}
    let Ctest : Set I := {i | (ball (z i) (t i / 2) ∩ Z).Nonempty}
    have hcarrier :=
      D.tsum_pow_le_dimensional_of_disjoint_balls_half_meet_fourfold_limitMap_in_original_two_ball
        hF hreg hupperOuter o a ha (fun i : Ctest => z i) (fun i => t i)
        (fun i j hij => hdisj (fun he => hij (Subtype.ext he)))
        (by
          intro i
          obtain ⟨p, hp, hz⟩ := i.property
          exact ⟨p, hp, hz.1⟩)
        (fun i => hwindow i)
    have hcarrier' : (∑' i : Ctest, ENNReal.ofReal (t i) ^ k) ≤
        ENNReal.ofReal Couter := by
      simpa only [Couter, r₀, finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat] using hcarrier
    have hmarker := hpacking (fun i : ↥(Ctestᶜ) => z i) (fun i => t i)
      (fun i j hij => hdisj (fun he => hij (Subtype.ext he)))
      (fun i => hwindow i) (by
        intro i
        obtain ⟨p, hp, hz | hq⟩ := hmeet i
        · have hcz : c p = 0 :=
            (capped_reduced_cutoff_eq_zero_iff (c p)).mp hz.2
          exact (i.property ⟨p, hp, hz.1, hcz⟩).elim
        · exact ⟨p, hp, Or.inr hq⟩)
    have hsplit : (∑' i : Ctest, ENNReal.ofReal (t i) ^ k) +
        (∑' i : ↥(Ctestᶜ), ENNReal.ofReal (t i) ^ k) =
          ∑' i, ENNReal.ofReal (t i) ^ k :=
      ENNReal.summable.tsum_add_tsum_compl
        (f := fun i => ENNReal.ofReal (t i) ^ k) ENNReal.summable
    rw [← hsplit]
    calc
      _ ≤ ENNReal.ofReal Couter + ENNReal.ofReal Cmarker := add_le_add hcarrier' hmarker
      _ = ENNReal.ofReal (Cmarker + Couter) := by
        rw [ENNReal.ofReal_add hCmarker.le hCouter.le]
        exact add_comm _ _

open Classical in
/-- Retain the original public contract on the same construction. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_assigned_full_zero
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < (∞ : ℝ≥0∞)) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 2 ∩
                      {x | min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_rectifiable_zero d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, _hfullCover, hrest⟩ := hgram
    exact Or.inr (Or.inr ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hrest⟩)


open Classical in
/-- Forget only the two retained assigned-plane scalar bounds on the same
construction; the original public contract is unchanged. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_zero_packing
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < (∞ : ℝ≥0∞)) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 2 ∩
                      {x | min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_assigned_full_zero d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, _halpha, _hplane, hrest⟩ := hgram
    exact Or.inr (Or.inr ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hrest⟩)

end DeGiorgi
end

/-!
# The literal raw tube of the same original-source annular data

A sibling of the full-zero-packing producer. Its one invocation
retains every witness, parameter, terminal inventory and packing bound.
A new conjunct gives Borelness of the raw tube/complement and exact agreement
with the ambient complement on the original unit ball. No raw openness or
full-outer-ball equality with the ambient complement is claimed.

-/

open Set Metric MeasureTheory Filter EuclideanGeometry
open scoped NNReal ENNReal Topology
noncomputable section
open scoped ContDiff
namespace DeGiorgi

open Classical in
/-- One original-source construction retains its full-zero-set packing and all
relative annular data, with the additional literal raw-complement interface.
The new set statements leave the carrier and terminal balls unchanged. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_rectifiable_raw
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ →
            AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 2) \
                  ⋃ j, range (f j)) = 0) ∧
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (∀ x ∈ range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball a 4,
              ∀ r : ℝ, 0 < r → 2 * cv ((1 / 2 : ℝ) • (x - a)) < r → r ≤ 4 →
              let Q := (L ((1 / 2 : ℝ) • (x - a)) (r / 2)).map
                ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) a).toAffineMap.comp
                  (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) 2))
              Module.finrank ℝ Q.direction = k ∧
                weakSymmetryEnergy hu Q.direction x r < δann ∧
                hausdorffEDist
                  (range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball x r)
                  ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball x r) ≤
                    ENNReal.ofReal
                      ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) * r)) ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) <
                              (∞ : ℝ≥0∞)) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let Uraw := ⋃ x ∈ T, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Araw := ball o 2 \ Uraw
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             MeasurableSet Uraw ∧ MeasurableSet Araw ∧
               Araw ∩ ball o 1 = A ∩ ball o 1 ∧
               ball o 1 ⊆ Araw ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 2 ∩
                      {x | min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_rectifiable_zero d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hfullCover, halpha, hplane, hdata, hgeometry, hterminal⟩ := hgram
    right
    right
    refine ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hfullCover, halpha, hplane, ?_, hdata, hgeometry, ?_, hterminal⟩
    · intro x hx r hr hcr hr4
      obtain ⟨_, _, _, _, _, _, hsmall, _, h8, hback, hfine, _⟩ := hdata
      let Fscale : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
      let ε₀ := (2 : ℝ) ^ (d + 1) * (Fscale * εann)
      let ξshift := (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)
      have hε₀ : 0 < ε₀ := by dsimp only [ε₀, Fscale]; positivity
      have hξ : 0 ≤ ξshift := by dsimp only [ξshift]; positivity
      have hglobal : weakSymmetryEnergy hu P₀ a 8 < 7 * g :=
        h8.trans_le (by linarith only [hg])
      apply assigned_physical_plane_score_and_approximation o a hu hstat ha P₀ hP₀
        hξ hglobal henergy L hF D hsmall hback ?_ hplane hx hr hcr hr4
      intro z s hs hscap hcs
      obtain ⟨y, P, w, hGood, hyz, hq, hP, _hmin, hn, hS, hshift, _hw, _hfit, hL⟩ :=
        hfine z s hs hscap hcs
      refine ⟨y, P, w, hGood.1, ?_, hP, hS, hn, ?_, hL⟩
      · linarith only [hyz, hq]
      · have hχsq : (Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2 =
            12 * ((k : ℝ) + 1) * g / ε₀ := Real.sq_sqrt (by positivity)
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hξ hs.le)).mp
        calc
          ‖w - y‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * s) ^ 2 * g / ε₀ :=
            hshift
          _ = (ξshift * s) ^ 2 := by
            dsimp only [ξshift]
            simp only [mul_pow, hχsq]
            ring
    · obtain ⟨_htop, _hgraph, _hanalytic, _hclip, _hρlip, hK,
        _hcontc, hcontρ, _hcpos, hρbounds, _hscale, _hclosedU, _hopen,
        _htube, _hdecomp, hcover⟩ := hgeometry
      have hraw := Metric.measurableSet_biUnion_closedBall_inter_ball_of_continuousOn
        (o := o) (R := (2 : ℝ)) hK hcontρ.continuousOn
        (fun y _ => (hρbounds y).2)
      have heq := Metric.ball_sdiff_biUnion_closedBall_inter_ball_inter_eq
        (K := range (fun p => a + (4 : ℝ) • D.limitMap hF p))
        (o := o) (R := (2 : ℝ)) (r := (1 : ℝ))
        (fun y _ => (hρbounds y).2)
        (by norm_num : (1 : ℝ) + (2 * (1 / (10 : ℝ) ^ 16)) / 100 ≤ 2)
      refine ⟨hraw, isOpen_ball.measurableSet.diff hraw, heq, ?_⟩
      intro y hy
      rcases hcover hy with (hyA | hyZ) | hyT
      · exact Or.inl (Or.inl (heq.symm.subset ⟨hyA, hy⟩).1)
      · exact Or.inl (Or.inr hyZ)
      · exact Or.inr hyT

open Classical in
/-- Retain the original public contract on the same construction. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_assigned_raw
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ →
            AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
            (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
              2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
                (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
                ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
                  ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
            (∀ x ∈ range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball a 4,
              ∀ r : ℝ, 0 < r → 2 * cv ((1 / 2 : ℝ) • (x - a)) < r → r ≤ 4 →
              let Q := (L ((1 / 2 : ℝ) • (x - a)) (r / 2)).map
                ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) a).toAffineMap.comp
                  (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) 2))
              Module.finrank ℝ Q.direction = k ∧
                weakSymmetryEnergy hu Q.direction x r < δann ∧
                hausdorffEDist
                  (range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball x r)
                  ((Q : Set (EuclideanSpace ℝ (Fin d))) ∩ ball x r) ≤
                    ENNReal.ofReal
                      ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) * r)) ∧
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) <
                              (∞ : ℝ≥0∞)) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let Uraw := ⋃ x ∈ T, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Araw := ball o 2 \ Uraw
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             MeasurableSet Uraw ∧ MeasurableSet Araw ∧
               Araw ∩ ball o 1 = A ∩ ball o 1 ∧
               ball o 1 ⊆ Araw ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 2 ∩
                      {x | min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_full_rectifiable_raw d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, _hfullCover, hrest⟩ := hgram
    exact Or.inr (Or.inr ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hrest⟩)


open Classical in
/-- Forget the two retained scalar bounds and the explicit assigned-plane clause
on the same construction; the original public contract is unchanged. -/
theorem exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_raw_tube
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ν : ℝ}, 0 < δann → 0 < εann → 0 < ν →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    let r₀ : ℝ := (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128
    let H : ℝ → ℝ := fun A => (5 : ℝ) ^ d *
      ((80000 : ℝ) ^ d * (1 + (1 + 10 * (A + 1) ^ 2) ^ d) *
        (1 + 4 * (33 / 64 : ℝ) / r₀) ^ d * (2 * (3200 : ℝ) ^ d))
    let ηlocal := ν / (2 * (H 400 + 1))
    ∃ α C_local : ℝ, ∃ Ncolor : ℕ, ∃ g η h ξ C b ξ_local Cmarker : ℝ,
      0 < α ∧ α ≤ 1 / 32 ∧ 0 < C_local ∧ Ncolor ≤ 5 ^ d ∧
      0 < g ∧ 0 < η ∧ 0 < h ∧ 0 < ξ ∧ 0 < C ∧
      0 < b ∧ b ≤ g / 2 ∧ 0 < ξ_local ∧ 0 < Cmarker ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ → ∀ k : ℕ, k < d →
      let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
      (
        ∃ r > (0 : ℝ), r ≤ 1 / 32 ∧
          ∃ E F : Finset (EuclideanSpace ℝ (Fin d)),
            Disjoint E F ∧
            (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball o 1 ∧
            ball o 1 ⊆ ⋃ z ∈ E ∪ F, ball z r ∧
            (∀ z ∈ E ∪ F, ball z (20 * r) ⊆ ball o 20) ∧
            (∀ z ∈ E, sSup ((fun y => regularizedDirichletEnergy hu y (16 * r)) ''
              ball z r) < M - ξ) ∧
            (∑ _z ∈ E, r ^ k) ≤ C ∧ (∑ _z ∈ F, r ^ k) < ν ∧
            ∀ {I : Type*} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
              {R : ℝ}, 0 ≤ R →
              Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
              (∀ i, (ball (x i) (s i / 2) ∩
                (↑(E ∪ F) : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) →
              (∀ i, ball (x i) (s i) ⊆ ball o R) →
              ∑' i, ENNReal.ofReal (s i) ^ k ≤
                ENNReal.ofReal C * ENNReal.ofReal R ^ k
      ) ∨
        (∃ a ∈ ball o 1, ball o 1 ⊆ ball a 5 ∧
          IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          (5 : ℝ) ^ k ≤ (5 : ℝ) ^ d) ∨
        (∃ (a : EuclideanSpace ℝ (Fin d))
          (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          a ∈ ball o 1 ∧ Module.finrank ℝ P₀ = k ∧
          regularizedDirichletEnergy hu a 16 ≤ M ∧
          M - h ≤ regularizedDirichletEnergy hu a 1 ∧
          weakSymmetryEnergy hu P₀ a 4 < η ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 ∧
          have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
          have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
            (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
            (P₀ : Set (EuclideanSpace ℝ (Fin d)))
          have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
          have q := fun x r => if cv x < r then r
            else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
          ∃ L : EuclideanSpace ℝ (Fin d) → ℝ →
            AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
            (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
              (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
          ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
            (IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
              Measure (EuclideanSpace ℝ (Fin d))).restrict
                (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
            (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
              ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
              (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
                Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
                  (fun z => cv ((2 : ℝ) • z) / 2)
                  (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
                  y t ((10 : ℝ) ^ 13) ^ 2
                    ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                      ∂(Measure.sphericalHausdorffMeasure k :
                        Measure (EuclideanSpace ℝ (Fin d))).restrict
                          (range (D.limitMap hF) ∩
                            ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) <
                              (∞ : ℝ≥0∞)) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
                  ⋃ j, range (f j)) = 0) ∧
            (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
              (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
                  ⋃ j, range (f j)) = 0) ∧
            (∀ x ∈ range (D.limitMap hF),
              x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
              ∀ R : ℝ, 0 < R →
                R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (range (D.limitMap hF) ∩ ball x R) ≤
                  (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
            (∀ m : ℕ, 2 ≤ m →
              ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
              ∀ r : ℝ, 0 < r →
                r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
              (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
                (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
            Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
            (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
             have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
             have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
             have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
             have B₁ := F B₀
             have B₂ := F B₁
             ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
            weakSymmetryEnergy hu P₀ a 8 < g ∧
            (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
            (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
              ∃ (z : EuclideanSpace ℝ (Fin d))
                (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
                windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                    k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
                Module.finrank ℝ P = k ∧
                (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
                  (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                    ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
                w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
                ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
                w ∈ ball x r ∧
                (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
                  (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                      (24 * ((k : ℝ) + 1))) *
                    (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                      ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                    ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                      (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                        regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
                L x r = AffineSubspace.mk' w P) ∧
            have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
            ∀ x ∈ K ∩ ball a 4,
              0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
              (0 < c x →
                0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
                  regularizedDirichletEnergy hu x 8 -
                    regularizedDirichletEnergy hu x (ρ x) < δann) ∧
              (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
                  regularizedDirichletEnergy hu x 8 - density < δann) ∧
              ∀ r : ℝ, ρ x < r → r ≤ 4 →
                IsQuantitativelySymmetric hu k δann x r ∧
                  ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                  ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                    Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                    hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                      ENNReal.ofReal (δann * r)) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             (∃ f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
               Topology.IsClosedEmbedding f ∧ range f = K ∧
               IsOpen {p | f p ∈ ball o 2} ∧
               range (fun p : {p | f p ∈ ball o 2} => f p) = T) ∧
             (∀ x ∈ T, 0 < ρ x →
               ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
                 (q : EuclideanSpace ℝ (Fin d)),
                 letI : NormedSpace ℝ P := P.normedSpace
                 letI : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
                 letI : NormedAddCommGroup (P →L[ℝ] Pᗮ) := inferInstance
                 letI : NormedSpace ℝ (P →L[ℝ] Pᗮ) := inferInstance
                 Module.finrank ℝ P = k ∧
                 (orthogonalProjection (AffineSubspace.mk' q P) x :
                   EuclideanSpace ℝ (Fin d)) = q ∧
                 ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (ρ x)) ∧
                   (fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                     (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ⊆ K ∧
                   T ∩ ball x (ρ x) =
                     ((fun v : P => q + (v : EuclideanSpace ℝ (Fin d)) +
                       (G v : EuclideanSpace ℝ (Fin d))) '' ball 0 (ρ x) ∩
                         ball x (ρ x)) ∩ ball o 2 ∧
                   dist q x ≤ δann * ρ x ∧
                   ∀ v ∈ ball (0 : P) (ρ x),
                     ‖G v‖ + ρ x * ‖fderiv ℝ G v‖ +
                       (ρ x) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δann * ρ x) ∧
             (∀ x ∈ T,
               0 ≤ ρ x ∧ ρ x = c x / 100 ∧
               (0 < ρ x → |regularizedDirichletEnergy hu x 4 -
                 regularizedDirichletEnergy hu x (ρ x)| < δann) ∧
               (ρ x = 0 → ∃ density : ℝ, 0 ≤ density ∧
                 Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
                 |regularizedDirichletEnergy hu x 4 - density| < δann) ∧
               ∀ r : ℝ, ρ x < r → ball x r ⊆ ball o 2 →
                 IsQuantitativelySymmetric hu k δann x r ∧
                   ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
                   ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                     Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                     hausdorffEDist (T ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                       ENNReal.ofReal (δann * r)) ∧
             LipschitzWith 2 c ∧ LipschitzWith (1 / 50) ρ ∧
             IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
               (∀ x, 0 ≤ c x) ∧
               (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧
               (∀ z, c (a + (4 : ℝ) • z) = 4 * (cv ((2 : ℝ) • z) / 2)) ∧
               IsClosed U ∧ IsOpen A ∧
               U ∩ ball o 1 = (⋃ x ∈ T, closedBall x (ρ x)) ∩ ball o 1 ∧
               U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus) ∧
            (let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
             let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
             let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
             let T := K ∩ ball o 2
             let U := ⋃ x ∈ K, closedBall x (ρ x)
             let Uraw := ⋃ x ∈ T, closedBall x (ρ x)
             let A := ball o 2 \ U
             let Araw := ball o 2 \ Uraw
             let Z := K ∩ ball o 1 ∩ {x | c x = 0}
             let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
               dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
             MeasurableSet Uraw ∧ MeasurableSet Araw ∧
               Araw ∩ ball o 1 = A ∩ ball o 1 ∧
               ball o 1 ⊆ Araw ∪ Z ∪ Tplus) ∧
            let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
            let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
            let T := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
              dist y x ≤ min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100}
            let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
            let ρlow := min (1 / 32 : ℝ) ((b / 2) / (8 * (Λloc + 1)))
            ∃ (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
              (s : EuclideanSpace ℝ (Fin d) → ℝ)
              (J : Fin Ncolor → Set (EuclideanSpace ℝ (Fin d))),
              (∀ y ∈ T, w y ∈ K ∧ 0 < c (w y) ∧
                c (w y) ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
                dist y (w y) ≤ c (w y) / 100 ∧ 0 < s y ∧ s y ≤ 1 / 2 ∧
                ball y (4 * s y) ⊆ ball o 20) ∧
              (∀ i, J i ⊆ T ∧ (J i).Countable ∧
                (J i).PairwiseDisjoint (fun y => closedBall y (s y / 2))) ∧
              (T ⊆ ⋃ i, ⋃ y ∈ J i, ball y (s y / 2)) ∧
              let P := Σ i : Fin Ncolor, {y // y ∈ J i}
              let Low := {p : P | s p.2.1 = (c (w p.2.1) / 50) * ρlow ∧
                ball p.2.1 (20 * s p.2.1) ⊆ ball o 20 ∧
                sSup ((fun z => regularizedDirichletEnergy hu z (16 * s p.2.1)) ''
                  ball p.2.1 (s p.2.1)) < M - b / 2}
              ∃ B E F : P → Finset (EuclideanSpace ℝ (Fin d)),
                let re := fun p : P => @ite ℝ (p ∈ Low) (Classical.propDecidable _)
                  (s p.2.1) (s p.2.1 * α)
                let Q := fun p : P => B p ∪ (E p ∪ F p)
                (∀ p : P,
                  (Q p : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball p.2.1 (s p.2.1) ∧
                  (Q p).card ≤ max 1 ⌈(C_local + ηlocal) / α ^ d⌉₊ ∧
                  Disjoint (B p) (E p ∪ F p) ∧ Disjoint (E p) (F p) ∧
                  ball p.2.1 (s p.2.1) ⊆
                    ((⋃ z ∈ B p, ball z (2 * s p.2.1)) ∪
                      (⋃ z ∈ E p, ball z (re p))) ∪
                        (⋃ z ∈ F p, ball z (s p.2.1 * α)) ∧
                  (∀ z ∈ B p,
                    IsQuantitativelySymmetric hu (k + 1) ε₀ z (2 * (2 * s p.2.1)) ∧
                      ball z (4 * s p.2.1) ⊆ ball o 20) ∧
                  (∀ z ∈ E p, ball z (20 * re p) ⊆ ball o 20 ∧
                    sSup ((fun v => regularizedDirichletEnergy hu v (16 * re p)) ''
                      ball z (re p)) < M - ξ) ∧
                  (∀ z ∈ F p, ball z (20 * (s p.2.1 * α)) ⊆ ball o 20)) ∧
                (⋃ p, (Q p : Set (EuclideanSpace ℝ (Fin d)))).Countable ∧
                Countable (Σ p : P, {z // z ∈ Q p}) ∧
                (∀ p : P, dist p.2.1 (w p.2.1) ≤
                  max 4 (1 / (2 * ρlow)) * s p.2.1 ∧
                  w p.2.1 ∈ K ∩ ball a (129 / 64)) ∧
                (∑' p : P, ENNReal.ofReal (s p.2.1) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) + ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ B p, ENNReal.ofReal (2 * s p.2.1) ^ k) ≤
                  (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ E p, ENNReal.ofReal (re p) ^ k) ≤
                  ENNReal.ofReal (H (50 / ρlow)) +
                    ENNReal.ofReal C_local * ENNReal.ofReal (H 400) ∧
                (∑' p : P, ∑ _z ∈ F p, ENNReal.ofReal (s p.2.1 * α) ^ k) <
                  ENNReal.ofReal ν ∧
                ∀ {I : Type*} (z : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
                  Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
                  (∀ i, ball (z i) (t i) ⊆ ball o 4) →
                  (∀ i, (ball (z i) (t i / 2) ∩
                    ((K ∩ ball o 2 ∩
                      {x | min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100 = 0}) ∪
                      ⋃ p : P, (Q p : Set (EuclideanSpace ℝ (Fin d))))).Nonempty) →
                  ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal Cmarker) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_original_source_first_gram_annular_data_assigned_raw d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ν hδann hεann hν
  obtain ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
      hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
      hξ_local, hCmarker, hcases⟩ := hparameters Λ hΛ hδann hεann hν
  refine ⟨α, C_local, Ncolor, g, η, h, ξ, C, b, ξ_local, Cmarker,
    hα, hα32, hC_local, hNcolor, hg, hη, hh, hξ, hC, hb, hbg,
    hξ_local, hCmarker, ?_⟩
  intro n u o hu hstat henergy k hkd
  rcases hcases n u o hu hstat henergy k hkd with hcover | hhigher | hgram
  · exact Or.inl hcover
  · exact Or.inr (Or.inl hhigher)
  · obtain ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, _halpha, _hplane, _hassigned, hrest⟩ := hgram
    exact Or.inr (Or.inr ⟨a, P₀, ha, hP₀, hupper, hnear, hscore, hhigh,
      L, hF, D, hrest⟩)

end DeGiorgi
end
