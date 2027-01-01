/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.EnergyNearPlane
import HarmonicMaps.QuantitativeStratification.AnnularFamily
import HarmonicMaps.QuantitativeStratification.WindowedAnnularStopping
import HarmonicMaps.Analysis.Sobolev.EnergyDensityLimit
import HarmonicMaps.Geometry.Reifenberg.LimitMap
import HarmonicMaps.Geometry.Reifenberg.WitnessRadiusLimit
import HarmonicMaps.Topology.MetricSpace.ClosedVariableTube
import HarmonicMaps.Topology.MetricSpace.ReducedCutoffTube
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Reduced tubes and shared selected-family energy certificates

The original public signatures are retained.

The same witness envelope, selected planes, normalized family and actual limit
are retained. Closedness is derived for the globally capped tube. Interior cap
restoration supplies the fallback normal bound; actual strict Good queries
supply uniform fine energy and the genuine zero-radius limiting density.
The original physical baseline and both geometric dilations remain explicit.
These are inputs to annular pinching, not the full annular theorem.

Source: Chow--Jiang--Naber, Chapters8 and9, closed reduced tubes and anchored
and fine energy estimates, working book v56.

The bounded-window results correspond to Chow--Jiang--Naber, working book v69,
Chapter9, `p:annular_decomp:interior_window_pinching` and
`l:annular_decomp:interior_window_endpoint`.

The shared shifted-witness argument also gives the positive-subcap and
zero-cutoff lower estimates for the actual Gram family, working book v85,
Chapter9, `l:annular_decomp:gram_limit_fine_energy`. The Good deficit, score
tolerance and retained anchor displacement remain separate. Full Gram-family
pinching and all-radii symmetry are subsequent obligations.
-/
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The actual ambient image has a closed globally capped reduced tube. -/
theorem annular_limit_reduced_tube_closed
    (hv : ∀ j, MemW1pWitness 2 (fun y => v y j) Ω)
    (P₀ : Submodule ℝ E) (k : ℕ) (δg ε M : ℝ) (a : E) :
    let R : ℝ := 1 / (10 : ℝ) ^ 16
    let cv := witnessRadiusEnvelope (1 / 2) R
      (annularGoodRadius hv (ball (0 : E) 3) k δg ε M) (P₀ : Set E)
    let cn := fun z : E => cv ((2 : ℝ) • z) / 2
    ∀ {M₁ M₂ : ℝ≥0} (data : Reifenberg.CutoffData cn M₁ M₂)
      {Δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
      (hF : IsReifenbergSubspaceFamily k Δ cn L),
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      let K := range (fun p => a + (4 : ℝ) • data.limitMap hF p)
      let c := fun x : E => 2 * cv ((1 / 2 : ℝ) • (x - a))
      let ρ := fun x : E => min (c x) (2 * R) / 100
      let tube := ⋃ y ∈ K, closedBall y (ρ y)
      IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
        (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * R) / 100) ∧
        (∀ z, c (a + (4 : ℝ) • z) = 4 * cn z) ∧
        IsClosed tube ∧ IsOpen (ball a 4 \ tube) ∧
        tube ∩ ball a 3 =
          (⋃ y ∈ K ∩ ball a 4, closedBall y (ρ y)) ∩ ball a 3 := by
  dsimp only
  intro M₁ M₂ data Δ L hF hsmall
  let R : ℝ := 1 / (10 : ℝ) ^ 16
  let Good := annularGoodRadius hv (ball (0 : E) 3) k δg ε M
  let cv := witnessRadiusEnvelope (1 / 2) R Good (P₀ : Set E)
  let cn := fun z : E => cv ((2 : ℝ) • z) / 2
  let K := range (fun p => a + (4 : ℝ) • data.limitMap hF p)
  let c := fun x : E => 2 * cv ((1 / 2 : ℝ) • (x - a))
  let ρ := fun x : E => min (c x) (2 * R) / 100
  let tube := ⋃ y ∈ K, closedBall y (ρ y)
  change IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
    (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * R) / 100) ∧
    (∀ z, c (a + (4 : ℝ) • z) = 4 * cn z) ∧
    IsClosed tube ∧ IsOpen (ball a 4 \ tube) ∧
    tube ∩ ball a 3 =
      (⋃ y ∈ K ∩ ball a 4, closedBall y (ρ y)) ∩ ball a 3
  have hclosedScale : IsClosedMap (fun z : E => a + (4 : ℝ) • z) :=
    (isClosedMap_add_left a).comp
      (isClosedMap_smul_of_ne_zero (by norm_num : (4 : ℝ) ≠ 0))
  have hK : IsClosed K :=
    (hclosedScale.comp (data.limitMap_isProperMap hF hsmall).isClosedMap).isClosed_range
  have hcv : Continuous cv :=
    (lipschitzWith_witnessRadiusEnvelope (1 / 2) R Good (P₀ : Set E)).continuous
  have hc : Continuous c := continuous_const.mul (hcv.comp (by fun_prop))
  have hρ : Continuous ρ := (hc.min continuous_const).div_const 100
  have hρbounds (x : E) : 0 ≤ ρ x ∧ ρ x ≤ (2 * R) / 100 := by
    have hc0 : 0 ≤ c x := mul_nonneg (by norm_num)
      (witnessRadiusEnvelope_nonneg (1 / 2) R Good (P₀ : Set E) _)
    constructor
    · exact div_nonneg (le_min hc0 (by norm_num [R])) (by norm_num)
    · exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hscale (z : E) : c (a + (4 : ℝ) • z) = 4 * cn z := by
    dsimp only [c, cn]
    rw [add_sub_cancel_left, smul_smul]
    norm_num only [show (1 / 2 : ℝ) * 4 = 2 by norm_num]
    ring
  have htube : IsClosed tube :=
    Metric.isClosed_biUnion_closedBall_of_continuousOn hK hρ.continuousOn
      (fun y _ => (hρbounds y).2)
  have hmargin : 3 + (2 * R) / 100 ≤ 4 := by norm_num [R]
  exact ⟨hK, hc, hρ, hρbounds, hscale, htube, isOpen_ball.sdiff htube,
    Metric.biUnion_closedBall_inter_ball_eq (fun y _ => (hρbounds y).2) hmargin⟩

end DeGiorgi

namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Physical theta-eight pinching on the actual fourfold limit image. The
normal residual is derived from the normalized family, not assumed small.
The cap in the source-rescaled coordinates and the physical test radius
remain separate. -/
theorem IsDomainStationary.regularizedDirichletEnergy_pinching_on_fourfold_normalized_limit
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (a x : E) (P : Submodule ℝ E) {τv σ M ξ Λ δ : ℝ}
    (hτv : 0 < τv) (hτv2 : τv < 2) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hx : ‖x - a‖ < 4) (h16 : ball a 16 ⊆ Ω)
    (hΛ : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    (hupper : regularizedDirichletEnergy hu a 16 ≤ M)
    (hanchor : M - ξ ≤ regularizedDirichletEnergy hu a 1)
    (hscore : weakSymmetryEnergy hu P a 8 ≤ δ)
    (Good : E → ℝ → Prop) {M₁ M₂ : ℝ≥0} {k : ℕ} {Δ : ℝ≥0}
    {L : E → ℝ → AffineSubspace ℝ E}
    (D : Reifenberg.CutoffData (fun z =>
      witnessRadiusEnvelope (1 / 2) τv Good (P : Set E) ((2 : ℝ) • z) / 2) M₁ M₂)
    (hF : IsReifenbergSubspaceFamily k Δ (fun z =>
      witnessRadiusEnvelope (1 / 2) τv Good (P : Set E) ((2 : ℝ) • z) / 2)
      (fun z r => (L ((2 : ℝ) • z) (2 * r)).map
        (AffineMap.homothety (0 : E) (1 / 2))))
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (hfallback : ∀ z r, τv ≤ r → L z r = P.toAffineSubspace)
    (hxrange : (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF)) :
    let α := (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)
    let J := Real.sqrt Λ * Real.sqrt
      (32 * (volume.real (ball a 8) / 64 * δ) + 2 * (4 * α * τv) ^ 2 * Λ)
    let Kσ := (σ ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ))) / (1 - 16 ^ (-(d : ℝ)))
    let Krad := ((d : ℝ) / 4) / ((14 : ℝ) ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ)))
    0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x σ ∧
      regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x σ ≤
        Kσ * ξ + 28 * Real.sqrt Λ * Real.sqrt (Krad * ξ) +
          (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * J := by
  dsimp only
  have h8 : ball a 8 ⊆ Ω := (ball_subset_ball (by norm_num)).trans h16
  have hΛ0 : 0 ≤ Λ := (integral_nonneg (weakEnergyDensity_nonneg hu)).trans hΛ
  have hT := (integral_weakTangentialEnergyDensity_le_weakSymmetryEnergy hu P a
    (by norm_num : (0 : ℝ) < 8) h8).trans
      (mul_le_mul_of_nonneg_left hscore
        (div_nonneg measureReal_nonneg (sq_nonneg (8 : ℝ))))
  norm_num only [show (8 : ℝ) ^ 2 = 64 by norm_num] at hT
  have hw : (1 / 2 : ℝ) • (x - a) ∈ ball (0 : E) 2 := by
    rw [mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hx]
  have hwRange : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (x - a)) ∈
      range (D.limitMap hF) := by
    simpa only [smul_smul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
      using hxrange
  have hoff := D.normal_offset_le_twice_cap_on_normalized_limit Good P hF hsmall
    hτv hτv2 hfallback hwRange hw
  rw [map_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hoff
  have hnormal : ‖Pᗮ.starProjection (x - a)‖ ≤
      4 * ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) * τv := by
    linarith only [hoff]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnormal 2
  have hnormalSq := mul_le_mul_of_nonneg_right hsq hΛ0
  have hQ : 32 * (∫ y in ball a 8, weakTangentialEnergyDensity hu P y) +
      2 * ‖Pᗮ.starProjection (x - a)‖ ^ 2 * Λ ≤
      32 * (volume.real (ball a 8) / 64 * δ) +
        2 * (4 * ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) *
          (Δ : ℝ)) * τv) ^ 2 * Λ := by
    nlinarith only [hT, hnormalSq]
  have hJ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg Λ)
  have hcoef : 0 ≤ 1 / 2 + 4 * σ ^ (1 - (d : ℝ)) := by positivity
  have hh := h.regularizedDirichletEnergy_pinching_near_plane_of_anchor
    hd hΩ hΩb a x P hσ hσ1 hx h16 hΛ hupper hanchor
  dsimp only at hh
  exact ⟨hh.1, hh.2.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hJ hcoef) _)⟩

end DeGiorgi

namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem scaled_average_at_annular_fine_center
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (h4 : ball (0 : E) 4 ⊆ Ω)
    {z : E} (hz : z ∈ ball (0 : E) 3) {r Λ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ) :
    r ^ 2 * (⨍ y in ball z r, weakEnergyDensity hu y) ≤
      (volume.real (ball (0 : E) 1))⁻¹ * Λ := by
  have hball1 : ball z 1 ⊆ Ω := by
    apply (ball_subset_ball' (y := (0 : E)) ?_).trans h4
    have hh : dist z 0 < 3 := hz
    linarith only [hh]
  have hlocal := h.scaled_average_weakEnergyDensity_le_total_energy hΩ z hr hr1 hball1
  simp only [Real.one_rpow, mul_one] at hlocal
  exact hlocal.trans (mul_le_mul_of_nonneg_left henergy
    (inv_nonneg.mpr ENNReal.toReal_nonneg))

section ShiftedCertifiedSelectedFamily

variable {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
  (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} {δ σ ξ M Λ : ℝ}
  {Good : EuclideanSpace ℝ (Fin d) → ℝ → Prop}
  {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}

variable (L : EuclideanSpace ℝ (Fin d) → ℝ →
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
  (hF :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
  (D : Reifenberg.CutoffData (fun x => witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    Good
    (P₀ : Set (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • x) / 2) M₁ M₂)
  (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
  (hfine :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    ∀ (x : EuclideanSpace ℝ (Fin d)) r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x < r →
      ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (w : EuclideanSpace ℝ (Fin d)),
        z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3 ∧ M - δ ≤ regularizedDirichletEnergy hu z r ∧
        dist z x < r / 2 ∧ weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < σ ∧
        w - z ∈ Pᗮ ∧ ‖w - z‖ ≤ ξ * r ∧ L x r = AffineSubspace.mk' w P)

include hsmall hfine in
private theorem actual_annular_strict_query_energy_lower_of_shifted_certificates
    (h : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : E) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2)
    {a q : ℝ} (ha : 0 < a) (haq : a ≤ q) (hqa : q ≤ 3 * a / 2)
    (hcr : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good (P₀ : Set E)) x < q) (hqcap : q
      < 1 / (10 : ℝ) ^ 16) :
    M - δ - ((16 * volume.real (ball (0 : E) 1) * (150 * (10 : ℝ) ^ 16) ^ d) * (σ + Real.sqrt
      ((volume.real (ball (0 : E) 1))⁻¹ * Λ) * Real.sqrt (σ + (((33000 * (Reifenberg.graphBound M₁
      M₂ : ℝ) + 4) * (Δ : ℝ)) + ξ) ^ 2 * ((volume.real (ball (0 : E) 1))⁻¹ * Λ)))) ≤
      regularizedDirichletEnergy hu x (a / 100) := by
  have hq : 0 < q := ha.trans_le haq
  obtain ⟨z, P, w, hz3, hgood, hz, hs, hn, hshift, hL⟩ := hfine x q hq hqcap hcr
  have hH : (1 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
  have hHq : 0 < (10 : ℝ) ^ 16 * q := mul_pos (by norm_num) hq
  have hHq1 : (10 : ℝ) ^ 16 * q < 1 := by
    have hh := (lt_div_iff₀ (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 16)).mp hqcap
    simpa only [mul_comm] using hh
  have houter : ball z ((10 : ℝ) ^ 16 * q) ⊆ Ω := by
    apply (ball_subset_ball' (y := (0 : E)) ?_).trans h4
    have hh : dist z 0 < 3 := hz3
    linarith only [hh, hHq1]
  have hscaled : ((10 : ℝ) ^ 16 * q) ^ 2 *
      (⨍ y in ball z ((10 : ℝ) ^ 16 * q), weakEnergyDensity hu y) ≤ ((volume.real (ball (0 : E)
        1))⁻¹ * Λ) :=
    scaled_average_at_annular_fine_center h hΩ h4 hz3 hHq hHq1.le henergy
  have hoff : infDist x (L x q : Set E) ≤ ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ :
    ℝ)) * q :=
    D.infDist_physical_plane_le_of_mem_normalized_limit hF hsmall hx hx2 hcr
      (hqcap.trans (by norm_num : (1 / (10 : ℝ) ^ 16) < 4))
  have hdist : dist x z ≤ q / 2 := by simpa only [dist_comm] using hz.le
  have hnear : infDist x (AffineSubspace.mk' w P : Set E) ≤
      ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) * q := by
    simpa only [hL] using hoff
  have hnormal : infDist x (AffineSubspace.mk' z P : Set E) ≤
      (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) + ξ) * q := by
    rw [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal] at hnear ⊢
    have hxz : x - z = (x - w) + (w - z) := by abel
    rw [hxz, map_add, Submodule.starProjection_eq_self_iff.mpr hn]
    exact (norm_add_le _ _).trans ((add_le_add hnear hshift).trans_eq (by ring))
  have htransport := h.regularizedDirichletEnergy_lower_near_plane_uniform
    hd hΩ hΩb z x P hH ha haq hqa houter hdist hnormal hs.le hscaled
  linarith only [htransport, hgood]

include hsmall hfine in
/-- On an actual limit, positive subcap stopping gives a reduced-radius energy
lower bound from genuine selected energy witnesses at strict queries. The
witness predicate, its envelope, selected planes and limit are fixed throughout.
The Good energy deficit, symmetry score and retained normal-shift coefficient
are independent. No symmetry-window or witness-rank assumption is needed. -/
theorem IsDomainStationary.regularizedDirichletEnergy_lower_on_limit_of_shifted_energy_witnesses
    (h : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : E) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hc0 : 0 < (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set E)) x)
    (hccap : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good (P₀ : Set E)) x < 1 / (10 :
      ℝ) ^ 16) :
    M - δ - ((16 * volume.real (ball (0 : E) 1) * (150 * (10 : ℝ) ^ 16) ^ d) * (σ + Real.sqrt
      ((volume.real (ball (0 : E) 1))⁻¹ * Λ) * Real.sqrt (σ + (((33000 * (Reifenberg.graphBound M₁
      M₂ : ℝ) + 4) * (Δ : ℝ)) + ξ) ^ 2 * ((volume.real (ball (0 : E) 1))⁻¹ * Λ)))) ≤
      regularizedDirichletEnergy hu x ((witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set E)) x / 100) := by
  let q := min (3 * (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good (P₀ : Set E)) x / 2)
    (((witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    Good (P₀ : Set E)) x + 1 / (10 : ℝ) ^ 16) / 2)
  have hcr : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good (P₀ : Set E)) x < q := lt_min
    (by linarith only [hc0]) (by linarith only
    [hccap])
  have hqcap : q < 1 / (10 : ℝ) ^ 16 :=
    (min_le_right _ _).trans_lt (by linarith only [hccap])
  have hqc : q ≤ 3 * (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good (P₀ : Set E)) x / 2
    := min_le_left _ _
  exact actual_annular_strict_query_energy_lower_of_shifted_certificates
    (P₀ := P₀) (L := L) (hF := hF)
    (D := D) (hsmall := hsmall) (hfine := hfine)
    h hd hΩ hΩb h4 henergy hx hx2 hc0 hcr.le hqc hcr hqcap

include hsmall hfine in
/-- At a zero of the actual witness envelope, selected positive-radius energy
witnesses give a lower bound for the genuine limiting energy density. Existence
of the density follows from stationarity; no limiting assertion is an input. -/
theorem
  IsDomainStationary.exists_regularizedEnergy_density_lower_on_limit_of_shifted_energy_witnesses
    (h : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : E) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hczero : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set E)) x = 0) :
    ∃ density : ℝ, 0 ≤ density ∧
      Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
      M - δ - ((16 * volume.real (ball (0 : E) 1) * (150 * (10 : ℝ) ^ 16) ^ d) * (σ + Real.sqrt
        ((volume.real (ball (0 : E) 1))⁻¹ * Λ) * Real.sqrt (σ + (((33000 * (Reifenberg.graphBound
        M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) + ξ) ^ 2 * ((volume.real (ball (0 : E) 1))⁻¹ * Λ)))) ≤ density
    := by
  have hballx : ball x 1 ⊆ Ω := by
    apply (ball_subset_ball' (y := (0 : E)) ?_).trans h4
    have hh : dist x 0 < 2 := hx2
    linarith only [hh]
  obtain ⟨density, hnonneg, hdensity⟩ :=
    h.exists_regularizedEnergy_density hΩ hΩb x (by norm_num : (0 : ℝ) < 1) hballx
  refine ⟨density, hnonneg, hdensity, ?_⟩
  apply ge_of_tendsto hdensity
  filter_upwards [Ioo_mem_nhdsGT
    (by norm_num : (0 : ℝ) < (1 / (10 : ℝ) ^ 16) / 100)] with r hr
  let q := 100 * r
  have hq : 0 < q := mul_pos (by norm_num) hr.1
  have hcr : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good (P₀ : Set E)) x < q := by rwa
    [hczero]
  have hqcap : q < 1 / (10 : ℝ) ^ 16 := by
    dsimp only [q]
    linarith only [hr.2]
  have hqq : q ≤ 3 * q / 2 := by linarith only [hq]
  have hh := actual_annular_strict_query_energy_lower_of_shifted_certificates
    (P₀ := P₀) (L := L) (hF := hF)
    (D := D) (hsmall := hsmall) (hfine := hfine)
    h hd hΩ hΩb h4 henergy hx hx2 hq le_rfl hqq hcr hqcap
  simpa only [q, mul_div_cancel_left₀ r (by norm_num : (100 : ℝ) ≠ 0)] using hh

end ShiftedCertifiedSelectedFamily

section CertifiedSelectedFamily

variable {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
  (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} {δ M Λ : ℝ}
  {Good : EuclideanSpace ℝ (Fin d) → ℝ → Prop}
  {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}

variable (L : EuclideanSpace ℝ (Fin d) → ℝ →
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
  (hF :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
  (D : Reifenberg.CutoffData (fun x => witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    Good
    (P₀ : Set (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • x) / 2) M₁ M₂)
  (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
  (hfine :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    ∀ (x : EuclideanSpace ℝ (Fin d)) r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x < r →
      ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3 ∧ M - δ ≤ regularizedDirichletEnergy hu z r ∧
        dist z x < r / 2 ∧ weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < δ ∧
        L x r = AffineSubspace.mk' z P)

include hsmall hfine in
/-- On an actual limit, positive subcap stopping gives a reduced-radius energy
lower bound from genuine selected energy witnesses at strict queries. The
witness predicate, its envelope, selected planes and limit are fixed throughout.
No symmetry-window or witness-rank assumption is needed by this estimate. -/
theorem
  IsDomainStationary.regularizedDirichletEnergy_lower_on_limit_of_energy_witnesses
    (h : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : E) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hc0 : 0 < (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set E)) x)
    (hccap : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) Good (P₀ : Set E)) x < 1 / (10 :
      ℝ) ^ 16) :
    M - δ - ((16 * volume.real (ball (0 : E) 1) * (150 * (10 : ℝ) ^ 16) ^ d) * (δ + Real.sqrt
      ((volume.real (ball (0 : E) 1))⁻¹ * Λ) * Real.sqrt (δ + ((33000 * (Reifenberg.graphBound M₁
      M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2 * ((volume.real (ball (0 : E) 1))⁻¹ * Λ)))) ≤
      regularizedDirichletEnergy hu x ((witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set E)) x / 100) := by
  simpa only [add_zero] using
    (IsDomainStationary.regularizedDirichletEnergy_lower_on_limit_of_shifted_energy_witnesses
      (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall)
      (σ := δ) (ξ := 0)
      (hfine := fun x r hr hrcap hcr => by
        obtain ⟨z, P, hz3, hgood, hz, hs, hL⟩ := hfine x r hr hrcap hcr
        exact ⟨z, P, z, hz3, hgood, hz, hs, by simp, by simp, hL⟩)
      h hd hΩ hΩb h4 henergy hx hx2 hc0 hccap)

include hsmall hfine in
/-- At a zero of the actual witness envelope, selected positive-radius energy
witnesses give a lower bound for the genuine limiting energy density. Existence
of the density follows from stationarity; no limiting assertion is an input. -/
theorem
  IsDomainStationary.exists_regularizedEnergy_density_lower_on_limit_of_energy_witnesses
    (h : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : E) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hczero : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set E)) x = 0) :
    ∃ density : ℝ, 0 ≤ density ∧
      Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
      M - δ - ((16 * volume.real (ball (0 : E) 1) * (150 * (10 : ℝ) ^ 16) ^ d) * (δ + Real.sqrt
        ((volume.real (ball (0 : E) 1))⁻¹ * Λ) * Real.sqrt (δ + ((33000 * (Reifenberg.graphBound
        M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2 * ((volume.real (ball (0 : E) 1))⁻¹ * Λ)))) ≤ density := by
  simpa only [add_zero] using
    (IsDomainStationary.exists_regularizedEnergy_density_lower_on_limit_of_shifted_energy_witnesses
      (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall)
      (σ := δ) (ξ := 0)
      (hfine := fun x r hr hrcap hcr => by
        obtain ⟨z, P, hz3, hgood, hz, hs, hL⟩ := hfine x r hr hrcap hcr
        exact ⟨z, P, z, hz3, hgood, hz, hs, by simp, by simp, hL⟩)
      h hd hΩ hΩb h4 henergy hx hx2 hczero)

end CertifiedSelectedFamily

section SelectedFamily

variable {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
  (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} {δ ε M Λ : ℝ}
  {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}

variable (L : EuclideanSpace ℝ (Fin d) → ℝ →
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
  (hF :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (annularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k δ ε M)
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
  (D : Reifenberg.CutoffData (fun x => witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (annularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k δ ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • x) / 2) M₁ M₂)
  (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
  (hfine :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (annularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k δ ε M)
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    ∀ (x : EuclideanSpace ℝ (Fin d)) r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
      ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        annularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k δ ε M z
          (if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)) ∧
        dist z x <
          (if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)) / 2 ∧
        (if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)) ≤ 3 * r / 2 ∧
        Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < δ ∧
        L x r = AffineSubspace.mk' z P)

include hsmall hfine in
/-- The original all-source public energy conclusion, through the shared certificate proof. -/
theorem IsDomainStationary.regularizedDirichletEnergy_lower_on_actual_annular_limit
    (h : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : E) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hc0 : 0 < (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (annularGoodRadius hu (ball (0 : E) 3) k δ ε M) (P₀ : Set E)) x)
    (hccap : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) (annularGoodRadius hu (ball (0 :
      E) 3) k δ ε M) (P₀ : Set E)) x < 1 / (10 : ℝ) ^ 16) :
    M - δ - ((16 * volume.real (ball (0 : E) 1) * (150 * (10 : ℝ) ^ 16) ^ d) * (δ + Real.sqrt
      ((volume.real (ball (0 : E) 1))⁻¹ * Λ) * Real.sqrt (δ + ((33000 * (Reifenberg.graphBound M₁
      M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2 * ((volume.real (ball (0 : E) 1))⁻¹ * Λ)))) ≤
      regularizedDirichletEnergy hu x ((witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (annularGoodRadius hu (ball (0 : E) 3) k δ ε M) (P₀ : Set E)) x / 100) := by
  exact IsDomainStationary.regularizedDirichletEnergy_lower_on_limit_of_energy_witnesses
    (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall)
    (hfine := fun x r hr hrcap hcr => by
      obtain ⟨z, P, hg, hz, _hbuffer, _hP, hs, hL⟩ := hfine x r hr hrcap hcr.le
      simp only [ite_eq_left hcr] at hg hz
      exact ⟨z, P, hg.1, hg.2.2, hz, hs, hL⟩)
    h hd hΩ hΩb h4 henergy hx hx2 hc0 hccap

include hsmall hfine in
/-- The original all-source public energy conclusion, through the shared certificate proof. -/
theorem IsDomainStationary.exists_regularizedEnergy_density_lower_on_actual_annular_limit
    (h : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : E) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hczero : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (annularGoodRadius hu (ball (0 : E) 3) k δ ε M) (P₀ : Set E)) x = 0) :
    ∃ density : ℝ, 0 ≤ density ∧
      Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
      M - δ - ((16 * volume.real (ball (0 : E) 1) * (150 * (10 : ℝ) ^ 16) ^ d) * (δ + Real.sqrt
        ((volume.real (ball (0 : E) 1))⁻¹ * Λ) * Real.sqrt (δ + ((33000 * (Reifenberg.graphBound
        M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2 * ((volume.real (ball (0 : E) 1))⁻¹ * Λ)))) ≤ density := by
  exact IsDomainStationary.exists_regularizedEnergy_density_lower_on_limit_of_energy_witnesses
    (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall)
    (hfine := fun x r hr hrcap hcr => by
      obtain ⟨z, P, hg, hz, _hbuffer, _hP, hs, hL⟩ := hfine x r hr hrcap hcr.le
      simp only [ite_eq_left hcr] at hg hz
      exact ⟨z, P, hg.1, hg.2.2, hz, hs, hL⟩)
    h hd hΩ hΩb h4 henergy hx hx2 hczero

end SelectedFamily

section WindowedSelectedFamily

variable {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
  (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} {δ ε M Λ : ℝ}
  {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}

variable (L : EuclideanSpace ℝ (Fin d) → ℝ →
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
  (hF :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M)
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
  (D : Reifenberg.CutoffData (fun x => witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • x) / 2) M₁ M₂)
  (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
  (hfine :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M)
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    ∀ (x : EuclideanSpace ℝ (Fin d)) r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
      ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M z
          (if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)) ∧
        dist z x <
          (if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)) / 2 ∧
        (if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)) ≤ 3 * r / 2 ∧
        Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < δ ∧
        L x r = AffineSubspace.mk' z P)

include hsmall hfine in
/-- The same selected-family energy conclusion for the bounded construction. -/
theorem IsDomainStationary.regularizedDirichletEnergy_lower_on_actual_windowed_annular_limit
    (h : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : E) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hc0 : 0 < (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε M) (P₀ : Set E)) x)
    (hccap : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16) (windowedAnnularGoodRadius hu
      (ball (0 : E) 3) 1 k δ ε M) (P₀ : Set E)) x < 1 / (10 : ℝ) ^ 16) :
    M - δ - ((16 * volume.real (ball (0 : E) 1) * (150 * (10 : ℝ) ^ 16) ^ d) * (δ + Real.sqrt
      ((volume.real (ball (0 : E) 1))⁻¹ * Λ) * Real.sqrt (δ + ((33000 * (Reifenberg.graphBound M₁
      M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2 * ((volume.real (ball (0 : E) 1))⁻¹ * Λ)))) ≤
      regularizedDirichletEnergy hu x ((witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε M) (P₀ : Set E)) x / 100) := by
  exact IsDomainStationary.regularizedDirichletEnergy_lower_on_limit_of_energy_witnesses
    (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall)
    (hfine := fun x r hr hrcap hcr => by
      obtain ⟨z, P, hg, hz, _hbuffer, _hP, hs, hL⟩ := hfine x r hr hrcap hcr.le
      simp only [ite_eq_left hcr] at hg hz
      exact ⟨z, P, hg.1, hg.2.2, hz, hs, hL⟩)
    h hd hΩ hΩb h4 henergy hx hx2 hc0 hccap

include hsmall hfine in
/-- The same selected-family energy conclusion for the bounded construction. -/
theorem IsDomainStationary.exists_regularizedEnergy_density_lower_on_actual_windowed_annular_limit
    (h : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : E) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hczero : (witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε M) (P₀ : Set E)) x = 0) :
    ∃ density : ℝ, 0 ≤ density ∧
      Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
      M - δ - ((16 * volume.real (ball (0 : E) 1) * (150 * (10 : ℝ) ^ 16) ^ d) * (δ + Real.sqrt
        ((volume.real (ball (0 : E) 1))⁻¹ * Λ) * Real.sqrt (δ + ((33000 * (Reifenberg.graphBound
        M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2 * ((volume.real (ball (0 : E) 1))⁻¹ * Λ)))) ≤ density := by
  exact IsDomainStationary.exists_regularizedEnergy_density_lower_on_limit_of_energy_witnesses
    (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall)
    (hfine := fun x r hr hrcap hcr => by
      obtain ⟨z, P, hg, hz, _hbuffer, _hP, hs, hL⟩ := hfine x r hr hrcap hcr.le
      simp only [ite_eq_left hcr] at hg hz
      exact ⟨z, P, hg.1, hg.2.2, hz, hs, hL⟩)
    h hd hΩ hΩb h4 henergy hx hx2 hczero

end WindowedSelectedFamily
section SelectedGramFamily

variable {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
  (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {k : ℕ} {δ ε M Λ : ℝ}
  {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}

local notation "H" => (10 : ℝ) ^ 16
local notation "τ" => 1 / H

variable (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
  (hF : IsReifenbergSubspaceFamily k Δ (fun x => (witnessRadiusEnvelope (1 / 2) τ
    (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M) (P₀ : Set
    (EuclideanSpace ℝ (Fin d)))) ((2 : ℝ) • x) / 2)
    (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
      (AffineMap.homothety (0 : (EuclideanSpace ℝ (Fin d))) (1 / 2))))
  (D : Reifenberg.CutoffData (fun x => (witnessRadiusEnvelope (1 / 2) τ (windowedAnnularGoodRadius
    hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))) ((2
    : ℝ) • x) / 2) M₁ M₂)
  (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
  (hfine : ∀ x r, 0 < r → r < τ → (witnessRadiusEnvelope (1 / 2) τ (windowedAnnularGoodRadius hu
    (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))) x ≤ r
    →
    ∃ (z : (EuclideanSpace ℝ (Fin d))) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w :
      (EuclideanSpace ℝ (Fin d))),
      (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M) z (if
        (witnessRadiusEnvelope (1 / 2) τ (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ
        (Fin d)) 3) 1 k δ ε M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))) x < r then r else min (3 * r /
        2) ((r + τ) / 2)) ∧
      dist z x < (if (witnessRadiusEnvelope (1 / 2) τ (windowedAnnularGoodRadius hu (ball (0 :
        EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))) x < r then r
        else min (3 * r / 2) ((r + τ) / 2)) / 2 ∧
      (if (witnessRadiusEnvelope (1 / 2) τ (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ
        (Fin d)) 3) 1 k δ ε M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))) x < r then r else min (3 * r /
        2) ((r + τ) / 2)) ≤ 3 * r / 2 ∧
      Module.finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
        (∫ y in ball z (H * r), weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball z (H * r), weakTangentialEnergyDensity hu Q y) ∧
      w - z ∈ Pᗮ ∧ weakSymmetryEnergy hu P z (H * r) < 7 * δ ∧
      ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * δ / ε ∧
      w ∈ ball x r ∧
      (∀ y ∈ ball z (H * r / 2),
        (ε * volume.real (ball (0 : (EuclideanSpace ℝ (Fin d))) 2) / (24 * ((k : ℝ) + 1))) *
            (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 / (H * r / 2) ^
              2) ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu y (4 * (H * r / 2)) -
              regularizedDirichletEnergy hu y (H * r / 2))) ∧
      L x r = AffineSubspace.mk' w P)

include hfine in
private theorem gram_strict_energy_witnesses (hε : 0 < ε) :
    ∀ (x : EuclideanSpace ℝ (Fin d)) r, 0 < r → r < τ →
      witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d))) x < r →
      ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (w : EuclideanSpace ℝ (Fin d)),
        z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3 ∧
        M - δ ≤ regularizedDirichletEnergy hu z r ∧
        dist z x < r / 2 ∧ weakSymmetryEnergy hu P z (H * r) < 7 * δ ∧
        w - z ∈ Pᗮ ∧ ‖w - z‖ ≤ (H * Real.sqrt (12 * ((k : ℝ) + 1) * δ / ε)) * r ∧
        L x r = AffineSubspace.mk' w P := by
  intro x r hr hrcap hcr
  obtain ⟨z, P, w, hg, hz, _hq, _hP, _hmin, hn, hs, hshift, _hw, _hfit, hL⟩ :=
    hfine x r hr hrcap hcr.le
  simp only [ite_eq_left hcr] at hg hz
  have hδ : 0 < δ := by
    have hh := (weakSymmetryEnergy_nonneg hu P z (H * r)).trans_lt hs
    linarith only [hh]
  have hχsq : (Real.sqrt (12 * ((k : ℝ) + 1) * δ / ε)) ^ 2 =
      12 * ((k : ℝ) + 1) * δ / ε := Real.sq_sqrt (by positivity)
  refine ⟨z, P, w, hg.1, hg.2.2, hz, hs, hn, ?_, hL⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * δ / ε := hshift
    _ = ((H * Real.sqrt (12 * ((k : ℝ) + 1) * δ / ε)) * r) ^ 2 := by
      simp only [mul_pow, hχsq]
      ring

include hsmall hfine in
/-- Positive subcap energy for the actual limit of the retained Gram family.
The selected score center and shifted anchor remain those returned by the
constructor, and the Good energy deficit remains δ rather than 7δ. -/
theorem IsDomainStationary.regularizedDirichletEnergy_lower_on_gram_annular_limit
    (h : IsDomainStationary hu) (hd : 0 < d) (hε : 0 < ε)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : (EuclideanSpace ℝ (Fin d))) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : (EuclideanSpace ℝ (Fin d))} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : (EuclideanSpace ℝ (Fin d))) 2) (hc0 : 0 < (witnessRadiusEnvelope (1 / 2) τ
      (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M) (P₀ : Set
      (EuclideanSpace ℝ (Fin d)))) x) (hccap : (witnessRadiusEnvelope (1 / 2) τ
      (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M) (P₀ : Set
      (EuclideanSpace ℝ (Fin d)))) x < τ) :
    M - δ - ((16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (150 * H) ^ d) * (7 * δ +
      Real.sqrt ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * Λ) * Real.sqrt (7 * δ +
      (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) + H * (Real.sqrt (12 * ((k : ℝ) +
      1) * δ / ε))) ^ 2 * ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * Λ)))) ≤
      regularizedDirichletEnergy hu x ((witnessRadiusEnvelope (1 / 2) τ (windowedAnnularGoodRadius
      hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))) x
      / 100) := by
  exact IsDomainStationary.regularizedDirichletEnergy_lower_on_limit_of_shifted_energy_witnesses
    (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall)
    (σ := 7 * δ) (ξ := H * Real.sqrt (12 * ((k : ℝ) + 1) * δ / ε))
    (hfine := gram_strict_energy_witnesses (P₀ := P₀) (L := L) (hfine := hfine) hε)
    h hd hΩ hΩb h4 henergy hx hx2 hc0 hccap

include hsmall hfine in
/-- At zero cutoff the same Gram family has a genuine stationary limiting
density with the same uniform lower bound. No density or limiting-energy
conclusion is an input. -/
theorem IsDomainStationary.exists_regularizedEnergy_density_lower_on_gram_annular_limit
    (h : IsDomainStationary hu) (hd : 0 < d) (hε : 0 < ε)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (h4 : ball (0 : (EuclideanSpace ℝ (Fin d))) 4 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    {x : (EuclideanSpace ℝ (Fin d))} (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : (EuclideanSpace ℝ (Fin d))) 2) (hczero : (witnessRadiusEnvelope (1 / 2) τ
      (windowedAnnularGoodRadius
      hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k δ ε M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))) x
      = 0) :
    ∃ density : ℝ, 0 ≤ density ∧
      Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
      M - δ - ((16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (150 * H) ^ d) * (7 * δ +
        Real.sqrt ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * Λ) * Real.sqrt (7 * δ +
        (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) + H * (Real.sqrt (12 * ((k : ℝ)
        + 1) * δ / ε))) ^ 2 * ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * Λ)))) ≤
        density := by
  exact
    IsDomainStationary.exists_regularizedEnergy_density_lower_on_limit_of_shifted_energy_witnesses
    (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall)
    (σ := 7 * δ) (ξ := H * Real.sqrt (12 * ((k : ℝ) + 1) * δ / ε))
    (hfine := gram_strict_energy_witnesses (P₀ := P₀) (L := L) (hfine := hfine) hε)
    h hd hΩ hΩb h4 henergy hx hx2 hczero

end SelectedGramFamily
end DeGiorgi
end

/-!
# The original-ball decomposition for one actual bounded-envelope limit

The closed tube uses the entire actual fourfold image. Its equality with the
tube over the radius-two truncation is asserted only in the radius-one ball.
The positive-tube set is exactly the one used by terminal selection. No
annular-region, full outer-ball equality or ambient local-flatness is asserted.
The shared primary uses an arbitrary witness predicate, so the bounded Good
specialization does not identify its envelope with the old all-source one.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace DeGiorgi

/-- One actual witness-envelope construction gives a closed ambient reduced
tube, the exact interior truncation identity, and the zero/positive tube split.
The displayed margin is the only relation between the cap and the query balls. -/
theorem annular_limit_reduced_tube_decomposition_of_witness_envelope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (Good : E → ℝ → Prop) (S : Set E) {τ : ℝ} (hτ : 0 ≤ τ)
    (hmargin : 1 + (2 * τ) / 100 ≤ 2) (a o : E) :
    let cv := witnessRadiusEnvelope (1 / 2) τ Good S
    let cn := fun z : E => cv ((2 : ℝ) • z) / 2
    ∀ {M₁ M₂ : ℝ≥0} (D : Reifenberg.CutoffData cn M₁ M₂)
      {k : ℕ} {Δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
      (hF : IsReifenbergSubspaceFamily k Δ cn L),
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
      let c := fun x : E => 2 * cv ((1 / 2 : ℝ) • (x - a))
      let ρ := fun x : E => min (c x) (2 * τ) / 100
      let U := ⋃ x ∈ K, closedBall x (ρ x)
      let A := ball o 2 \ U
      let Z := K ∩ ball o 1 ∩ {x | c x = 0}
      let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
        dist y x ≤ min (c x) (2 * τ) / 100}
      IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
        (∀ x, 0 ≤ c x) ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * τ) / 100) ∧
        (∀ z, c (a + (4 : ℝ) • z) = 4 * cn z) ∧
        IsClosed U ∧ IsOpen A ∧
        U ∩ ball o 1 = (⋃ x ∈ K ∩ ball o 2, closedBall x (ρ x)) ∩ ball o 1 ∧
        U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus := by
  dsimp only
  intro M₁ M₂ D k Δ L hF hsmall
  let cv := witnessRadiusEnvelope (1 / 2) τ Good S
  let cn := fun z : E => cv ((2 : ℝ) • z) / 2
  let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
  let c := fun x : E => 2 * cv ((1 / 2 : ℝ) • (x - a))
  let ρ := fun x : E => min (c x) (2 * τ) / 100
  let U := ⋃ x ∈ K, closedBall x (ρ x)
  let A := ball o 2 \ U
  let Z := K ∩ ball o 1 ∩ {x | c x = 0}
  let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
    dist y x ≤ min (c x) (2 * τ) / 100}
  change IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
    (∀ x, 0 ≤ c x) ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * τ) / 100) ∧
    (∀ z, c (a + (4 : ℝ) • z) = 4 * cn z) ∧
    IsClosed U ∧ IsOpen A ∧
    U ∩ ball o 1 = (⋃ x ∈ K ∩ ball o 2, closedBall x (ρ x)) ∩ ball o 1 ∧
    U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus
  have hclosedScale : IsClosedMap (fun z : E => a + (4 : ℝ) • z) :=
    (isClosedMap_add_left a).comp
      (isClosedMap_smul_of_ne_zero (by norm_num : (4 : ℝ) ≠ 0))
  have hK : IsClosed K :=
    (hclosedScale.comp (D.limitMap_isProperMap hF hsmall).isClosedMap).isClosed_range
  have hcv : Continuous cv :=
    (lipschitzWith_witnessRadiusEnvelope (1 / 2) τ Good S).continuous
  have hc : Continuous c := continuous_const.mul (hcv.comp (by fun_prop))
  have hρ : Continuous ρ := (hc.min continuous_const).div_const 100
  have hc0 (x : E) : 0 ≤ c x := mul_nonneg (by norm_num)
    (witnessRadiusEnvelope_nonneg (1 / 2) τ Good S _)
  have hτ2 : 0 ≤ 2 * τ := mul_nonneg (by norm_num) hτ
  have hρbounds (x : E) : 0 ≤ ρ x ∧ ρ x ≤ (2 * τ) / 100 := by
    constructor
    · exact div_nonneg (le_min (hc0 x) hτ2) (by norm_num)
    · exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hscale (z : E) : c (a + (4 : ℝ) • z) = 4 * cn z := by
    dsimp only [c, cn]
    rw [add_sub_cancel_left, smul_smul]
    norm_num only [show (1 / 2 : ℝ) * 4 = 2 by norm_num]
    ring
  have hU : IsClosed U :=
    Metric.isClosed_biUnion_closedBall_of_continuousOn hK hρ.continuousOn
      (fun x _ => (hρbounds x).2)
  have htrunc : U ∩ ball o 1 =
      (⋃ x ∈ K ∩ ball o 2, closedBall x (ρ x)) ∩ ball o 1 :=
    Metric.biUnion_closedBall_inter_ball_eq (fun x _ => (hρbounds x).2) hmargin
  have hsplit : U ∩ ball o 1 = Z ∪ Tplus := by
    ext y
    constructor
    · rintro ⟨hyU, hyball⟩
      obtain ⟨x, hx⟩ := mem_iUnion.mp hyU
      obtain ⟨hxK, hyx⟩ := mem_iUnion.mp hx
      by_cases hcx : 0 < c x
      · exact Or.inr ⟨hyball, x, hxK, hcx, hyx⟩
      · have hczero : c x = 0 := le_antisymm (le_of_not_gt hcx) (hc0 x)
        have hρzero : ρ x = 0 := by
          dsimp only [ρ]
          rw [hczero, min_eq_left hτ2, zero_div]
        have hyxeq : y = x := dist_le_zero.mp (by
          change dist y x ≤ ρ x at hyx
          simpa only [hρzero] using hyx)
        subst y
        exact Or.inl ⟨⟨hxK, hyball⟩, hczero⟩
    · intro hy
      rcases hy with hy | hy
      · refine ⟨mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy.1.1, ?_⟩⟩, hy.1.2⟩
        exact mem_closedBall_self (hρbounds y).1
      · obtain ⟨hyball, x, hxK, _hcx, hyx⟩ := hy
        exact ⟨mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxK, hyx⟩⟩, hyball⟩
  refine ⟨hK, hc, hρ, hc0, hρbounds, hscale, hU, isOpen_ball.sdiff hU,
    htrunc, hsplit, ?_⟩
  intro y hy
  by_cases hyU : y ∈ U
  · have hh : y ∈ Z ∪ Tplus := hsplit ▸ And.intro hyU hy
    rcases hh with hz | hp
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hp
  · exact Or.inl (Or.inl ⟨ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hy, hyU⟩)

/-- The literal bounded-Good envelope of the actual normalized family has an
open ambient complement and the exact original-unit-ball decomposition. The
predicate and cutoff are unchanged, and the outer truncated tube is not claimed
closed or equal to the ambient tube throughout the radius-two ball. -/
theorem windowed_annular_limit_original_ball_decomposition
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j, MemW1pWitness 2 (fun x => v x j) Ω)
    (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (g ε M : ℝ) (a o : EuclideanSpace ℝ (Fin d)) :
    let τ : ℝ := 1 / (10 : ℝ) ^ 16
    let cv := witnessRadiusEnvelope (1 / 2) τ
      (windowedAnnularGoodRadius hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
        1 k g ε M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    let cn := fun z : EuclideanSpace ℝ (Fin d) => cv ((2 : ℝ) • z) / 2
    ∀ {M₁ M₂ : ℝ≥0} (D : Reifenberg.CutoffData cn M₁ M₂)
      {Δ : ℝ≥0}
      {L : EuclideanSpace ℝ (Fin d) → ℝ →
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
      (hF : IsReifenbergSubspaceFamily k Δ cn L),
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
      let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
      let ρ := fun x => min (c x) (2 * τ) / 100
      let U := ⋃ x ∈ K, closedBall x (ρ x)
      let A := ball o 2 \ U
      let Z := K ∩ ball o 1 ∩ {x | c x = 0}
      let Tplus := {y | y ∈ ball o 1 ∧ ∃ x ∈ K, 0 < c x ∧
        dist y x ≤ min (c x) (2 * τ) / 100}
      IsClosed K ∧ Continuous c ∧ Continuous ρ ∧
        (∀ x, 0 ≤ c x) ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ (2 * τ) / 100) ∧
        (∀ z, c (a + (4 : ℝ) • z) = 4 * cn z) ∧
        IsClosed U ∧ IsOpen A ∧
        U ∩ ball o 1 = (⋃ x ∈ K ∩ ball o 2, closedBall x (ρ x)) ∩ ball o 1 ∧
        U ∩ ball o 1 = Z ∪ Tplus ∧ ball o 1 ⊆ A ∪ Z ∪ Tplus := by
  dsimp only
  intro M₁ M₂ D Δ L hF hsmall
  exact annular_limit_reduced_tube_decomposition_of_witness_envelope
    (windowedAnnularGoodRadius hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
      1 k g ε M) (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    (by norm_num : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 16)
    (by norm_num : (1 : ℝ) + (2 * (1 / (10 : ℝ) ^ 16)) / 100 ≤ 2) a o D hF hsmall

end DeGiorgi
end
