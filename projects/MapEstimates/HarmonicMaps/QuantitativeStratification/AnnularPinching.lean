/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularLimit
import HarmonicMaps.QuantitativeStratification.EnlargedAnnularFamily
import HarmonicMaps.Analysis.Sobolev.EnergyScaling
import HarmonicMaps.Analysis.Sobolev.EnergyMeasureScaling
import HarmonicMaps.Geometry.Reifenberg.StoppingRegularity

/-!
# Shared pinching proof for actual raw and Gram families

Both original raw-family public types are retained. The Gram-family producer
uses the same private analytic proof with its own family error, fine score
and retained normal displacement. Its complete public certificate is preserved.

Uniform cutoff budgets and tolerances precede the map, target, plane, anchor
and baseline. The high anchor supplies radial smallness. The true pullback
source and original baseline are retained. Positive-cutoff energy and the
actual zero-cutoff density are controlled on the same selected limit.
Caller caps allow additional estimates without changing that family. The
exact two-transition budget supplies the stopping-graph theorem's hypothesis.

Source: Chow--Jiang--Naber, Chapter9,
`p:annular_decomp:constructed_energy_pinching` and
`p:annular_decomp:constructed_physical_graph`, working book v57.
No annular coverage, truncation extension or packing is asserted here.

The bounded-window results correspond to Chow--Jiang--Naber, working book v69,
Chapter9, `p:annular_decomp:interior_window_pinching` and
`l:annular_decomp:interior_window_endpoint`.

The same analytic engine now gives pinching on the actual Gram family,
working book v86, Chapter9, `p:annular_decomp:gram_window_pinching`.
Its Good deficit, selected score and normal displacement remain distinct;
all-radii symmetry and upper mass are subsequent obligations.
The dimension-only fixed-budget primaries correspond to working v90,
Chapter9, `p:annular_decomp:gram_window_pinching` and
`p:annular_decomp:gram_window_joint`. Legacy types are exact specializations.

-/

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi

private def pinchingDelta (d : ℕ) (ε g : ℝ) : ℝ :=
  40000 * (10 : ℝ) ^ 13 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε)

private def pinchingAlpha (d : ℕ) (G ε g : ℝ) : ℝ :=
  (33000 * G + 4) * pinchingDelta d ε g

private def pinchingJ (d : ℕ) (G Λ ε g : ℝ) : ℝ :=
  Real.sqrt Λ * Real.sqrt
    (32 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 8) / 64 * g) +
      2 * (4 * pinchingAlpha d G ε g * (1 / (10 : ℝ) ^ 16)) ^ 2 * Λ)

private def pinchingFineLoss (d : ℕ) (G Λ ε g : ℝ) : ℝ :=
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let L := ω⁻¹ * ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)
  g + (16 * ω * (150 * (10 : ℝ) ^ 16) ^ d) *
    (g + Real.sqrt L * Real.sqrt (g + (pinchingAlpha d G ε g) ^ 2 * L))

private def pinchingScaleCoefficient (d : ℕ) : ℝ :=
  let σ : ℝ := 2 * (1 / (10 : ℝ) ^ 16) / 100
  (σ ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ))) / (1 - 16 ^ (-(d : ℝ)))

private def pinchingRadialCoefficient (d : ℕ) (q : ℝ) : ℝ :=
  ((d : ℝ) / 4) / (q ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ)))

private def pinchingAnchorLoss (d : ℕ) (Λ h : ℝ) : ℝ :=
  pinchingScaleCoefficient d * h +
    28 * Real.sqrt Λ * Real.sqrt (pinchingRadialCoefficient d 14 * h)

private def pinchingGeometryLoss (d : ℕ) (G Λ ε g : ℝ) : ℝ :=
  let σ : ℝ := 2 * (1 / (10 : ℝ) ^ 16) / 100
  pinchingFineLoss d G Λ ε g +
    (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * pinchingJ d G Λ ε g

private theorem pinching_radial_coefficient_pos {d : ℕ} (hd : 0 < d)
    {q : ℝ} (hq : 0 < q) (hq16 : q < 16) :
    0 < pinchingRadialCoefficient d q := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < q ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ)) := sub_pos.mpr
    (Real.rpow_lt_rpow_of_neg hq hq16 (neg_neg_of_pos hd'))
  exact div_pos (div_pos hd' (by norm_num)) hden

private theorem pinching_scale_coefficient_nonneg {d : ℕ} (hd : 0 < d) :
    0 ≤ pinchingScaleCoefficient d := by
  let σ : ℝ := 2 * (1 / (10 : ℝ) ^ 16) / 100
  have hσ : 0 < σ := by norm_num [σ]
  have hσ16 : σ ≤ 16 := by norm_num [σ]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < 1 - (16 : ℝ) ^ (-(d : ℝ)) := by
    simpa only [Real.one_rpow] using sub_pos.mpr
      (Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 16) (neg_neg_of_pos hd'))
  have hnum : 0 ≤ σ ^ (-(d : ℝ)) - (16 : ℝ) ^ (-(d : ℝ)) := sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hσ hσ16 (neg_nonpos.mpr (Nat.cast_nonneg d)))
  exact div_nonneg hnum hden.le

private theorem exists_positive_in_nhds {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝 (0 : ℝ), P t) : ∃ t : ℝ, 0 < t ∧ P t := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨r / 2, by positivity, hb ?_⟩
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
  linarith only [hr]

private theorem exists_pinching_good_tolerance (d : ℕ) (G B Λ : ℝ)
    {ε ζ gmax αmax δgraph : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
    (hgmax : 0 < gmax) (hαmax : 0 < αmax) (hδgraph : 0 < δgraph) :
    ∃ g : ℝ, 0 < g ∧ g ≤ gmax ∧ pinchingAlpha d G ε g ≤ αmax ∧
      1024 * (4 : ℝ) ^ d * g ≤ ε * (1 / (10 : ℝ) ^ 16) ^ 2 ∧
      (20000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d * g ≤ ε ∧
      G * pinchingDelta d ε g ≤ 1 / 100000 ∧
      B * pinchingDelta d ε g ≤ min (1 / 100000) (δgraph / 200) ∧
      pinchingGeometryLoss d G Λ ε g < ζ / 2 := by
  have hl : Tendsto (fun g : ℝ => 1024 * (4 : ℝ) ^ d * g) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_id : Tendsto (fun g : ℝ => g) (𝓝 0) (𝓝 0)).const_mul
        (1024 * (4 : ℝ) ^ d)
  have hc : Tendsto (fun g : ℝ => (20000 : ℝ) ^ 2 *
      (8 * (10 : ℝ) ^ 13) ^ d * g) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_id : Tendsto (fun g : ℝ => g) (𝓝 0) (𝓝 0)).const_mul
        ((20000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d)
  have hgd : ContinuousAt (fun g : ℝ => G * pinchingDelta d ε g) 0 := by
    unfold pinchingDelta
    fun_prop
  have hgt : Tendsto (fun g : ℝ => G * pinchingDelta d ε g) (𝓝 0) (𝓝 0) := by
    simpa [pinchingDelta] using hgd.tendsto
  have hfd : ContinuousAt (pinchingGeometryLoss d G Λ ε) 0 := by
    unfold pinchingGeometryLoss pinchingFineLoss pinchingJ pinchingAlpha pinchingDelta
    fun_prop
  have hft : Tendsto (pinchingGeometryLoss d G Λ ε) (𝓝 0) (𝓝 0) := by
    simpa [pinchingGeometryLoss, pinchingFineLoss, pinchingJ,
      pinchingAlpha, pinchingDelta] using hfd.tendsto
  have ha : ContinuousAt (pinchingAlpha d G ε) 0 := by
    unfold pinchingAlpha pinchingDelta
    fun_prop
  have hat : Tendsto (pinchingAlpha d G ε) (𝓝 0) (𝓝 0) := by
    simpa [pinchingAlpha, pinchingDelta] using ha.tendsto
  have hcap : ∀ᶠ g in 𝓝 (0 : ℝ), g < gmax :=
    tendsto_id.eventually_lt_const hgmax
  have hbd : ContinuousAt (fun g : ℝ => B * pinchingDelta d ε g) 0 := by
    unfold pinchingDelta
    fun_prop
  have hbt : Tendsto (fun g : ℝ => B * pinchingDelta d ε g) (𝓝 0) (𝓝 0) := by
    simpa [pinchingDelta] using hbd.tendsto
  have hregbound : 0 < min (1 / 100000 : ℝ) (δgraph / 200) :=
    lt_min (by norm_num) (div_pos hδgraph (by norm_num))
  obtain ⟨g, hg, hreg, hgcapped, hαcapped, hgl, hgc, hgg, hgf⟩ :=
    exists_positive_in_nhds ((hbt.eventually_lt_const hregbound).and
      (hcap.and ((hat.eventually_lt_const hαmax).and
        ((hl.eventually_lt_const (by positivity : 0 < ε * (1 / (10 : ℝ) ^ 16) ^ 2)).and
          ((hc.eventually_lt_const hε).and
            ((hgt.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 100000)).and
              (hft.eventually_lt_const (by positivity : 0 < ζ / 2))))))))
  exact ⟨g, hg, hgcapped.le, hαcapped.le, hgl.le, hgc.le, hgg.le, hreg.le, hgf⟩

private theorem exists_pinching_anchor_tolerance (d : ℕ) (Λ : ℝ)
    {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∃ h : ℝ, 0 < h ∧ pinchingRadialCoefficient d 10 * h < η ∧
      pinchingAnchorLoss d Λ h < ζ / 2 := by
  have hr : Tendsto (fun h : ℝ => pinchingRadialCoefficient d 10 * h)
      (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_id : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0)).const_mul
        (pinchingRadialCoefficient d 10)
  have hc : ContinuousAt (pinchingAnchorLoss d Λ) 0 := by
    unfold pinchingAnchorLoss
    fun_prop
  have ht : Tendsto (pinchingAnchorLoss d Λ) (𝓝 0) (𝓝 0) := by
    simpa [pinchingAnchorLoss] using hc.tendsto
  obtain ⟨h, hh, hrad, hloss⟩ := exists_positive_in_nhds
    ((hr.eventually_lt_const hη).and
      (ht.eventually_lt_const (by positivity : 0 < ζ / 2)))
  exact ⟨h, hh, hrad, hloss⟩

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem producer_pullback_source (o a : EuclideanSpace ℝ (Fin d)) :
    (fun y => a + (2 : ℝ) • y) ⁻¹' ball o 20 =
      ball ((1 / 2 : ℝ) • (o - a)) 10 := by
  have hcenter : a + (2 : ℝ) • ((1 / 2 : ℝ) • (o - a)) = o := by
    simp only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    abel
  simpa only [hcenter, show (2 : ℝ) * 10 = 20 by norm_num] using
    Metric.preimage_add_smul_ball a ((1 / 2 : ℝ) • (o - a))
      (by norm_num : (0 : ℝ) < 2) 10

private theorem producer_integral_energy_compAddSmul
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (∫ y in (fun z => a + r • z) ⁻¹' Ω,
      weakEnergyDensity (fun j => (hu j).compAddSmul a hr.ne') y) =
      r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakEnergyDensity hu y := by
  simp_rw [weakEnergyDensity_compAddSmul]
  rw [integral_const_mul, integral_comp_add_smul volume
    (weakEnergyDensity hu) a hr.ne' Ω, finrank_euclideanSpace_fin, smul_eq_mul]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hr d)),
    Real.rpow_sub hr, Real.rpow_two, Real.rpow_natCast]
  ring

private theorem producer_tendsto_energy_of_compAddSmul
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (a y : EuclideanSpace ℝ (Fin d)) {r density : ℝ} (hr : 0 < r)
    (hlim : Tendsto
      (regularizedDirichletEnergy (fun j => (hu j).compAddSmul a hr.ne') y)
      (𝓝[>] 0) (𝓝 density)) :
    Tendsto (regularizedDirichletEnergy hu (a + r • y))
      (𝓝[>] 0) (𝓝 density) := by
  have ht : Tendsto (fun t : ℝ => t / r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [id_eq, zero_div] using
        ((continuous_id.div_const r).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hr
  apply (hlim.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hcancel : r * (t / r) = t := by field_simp [hr.ne']
  have heq := regularizedDirichletEnergy_compAddSmul hu a y hr (div_pos ht hr)
  simpa only [Function.comp_def, hcancel] using heq

/- The actual family error, Good deficit, selected score and normal shift are
independent inputs to this private scalar bookkeeping. -/
private def pinchingJWithError (d : ℕ) (G Λ Δ g : ℝ) : ℝ :=
  Real.sqrt Λ * Real.sqrt
    (32 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 8) / 64 * g) +
      2 * (4 * ((33000 * G + 4) * Δ) * (1 / (10 : ℝ) ^ 16)) ^ 2 * Λ)

private def pinchingFineLossWithError (d : ℕ) (G Λ Δ δ s ξ : ℝ) : ℝ :=
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let L := ω⁻¹ * ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)
  δ + (16 * ω * (150 * (10 : ℝ) ^ 16) ^ d) *
    (s + Real.sqrt L * Real.sqrt (s + (((33000 * G + 4) * Δ) + ξ) ^ 2 * L))

private def pinchingGeometryLossWithError (d : ℕ) (G Λ Δ g δ s ξ : ℝ) : ℝ :=
  let σ : ℝ := 2 * (1 / (10 : ℝ) ^ 16) / 100
  pinchingFineLossWithError d G Λ Δ δ s ξ +
    (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * pinchingJWithError d G Λ Δ g

private theorem pinching_fine_loss_with_error_nonneg (d : ℕ) (G Λ Δ ξ : ℝ)
    {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    0 ≤ pinchingFineLossWithError d G Λ Δ δ s ξ := by
  unfold pinchingFineLossWithError
  positivity

private theorem pinching_j_with_error_nonneg (d : ℕ) (G Λ Δ g : ℝ) :
    0 ≤ pinchingJWithError d G Λ Δ g := by
  unfold pinchingJWithError
  positivity

/- One post-construction proof serves all-source raw, bounded-window raw and
bounded-window Gram families. Only the actual envelope, family and retained
strict-query energy/score/shift witnesses enter this private engine. -/
private theorem pinching_on_selected_limit_of_shifted_energy_witnesses
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    {g δ s ξ ζ h M : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hh : 0 < h)
    {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
    (hbudget : pinchingAnchorLoss d Λ h +
      pinchingGeometryLossWithError d (Reifenberg.graphBound M₁ M₂) Λ Δ g δ s ξ < ζ)
    (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (o : EuclideanSpace ℝ (Fin d))
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
    (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (Good : EuclideanSpace ℝ (Fin d) → ℝ → Prop)
    (hstationary : IsDomainStationary hu) (ha : a ∈ ball o 1)
    (henergy : (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ)
    (hupper : regularizedDirichletEnergy hu a 16 ≤ M)
    (hanchor : M - h ≤ regularizedDirichletEnergy hu a 1)
    (h8 : weakSymmetryEnergy hu P₀ a 8 < g) :
    let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
    let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    ∀ (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
      (hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
      (D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂),
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x < r →
        ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
          (w : EuclideanSpace ℝ (Fin d)),
          z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3 ∧
          M - δ ≤ regularizedDirichletEnergy hw z r ∧
          dist z x < r / 2 ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < s ∧
          w - z ∈ Pᗮ ∧ ‖w - z‖ ≤ ξ * r ∧ L x r = AffineSubspace.mk' w P) →
      let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
      let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
      let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
      ∀ x ∈ K ∩ ball a 4,
        0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
        (0 < c x →
          0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
            regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
        (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
          Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
          0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
            regularizedDirichletEnergy hu x 8 - density < ζ) := by
  dsimp only
  intro L hF D hsmall hback hfine
  let G : ℝ := Reifenberg.graphBound M₁ M₂
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let Ωw := (fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹' ball o 20
  let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    Good (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  have h16 : ball a 16 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hdist : dist a o < 1 := ha
    linarith only [hdist]
  have hwstationary := hstationary.compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  have hΩw : MeasurableSet Ωw := measurableSet_ball.preimage (by fun_prop)
  have hΩwb : Bornology.IsBounded Ωw := by
    rw [show Ωw = ball ((1 / 2 : ℝ) • (o - a)) 10 from producer_pullback_source o a]
    exact isBounded_ball
  have h4w : ball (0 : EuclideanSpace ℝ (Fin d)) 4 ⊆ Ωw := by
    have hp : (fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹'
        ball a 8 = ball 0 4 := by
      simpa only [smul_zero, add_zero, show (2 : ℝ) * 4 = 8 by norm_num] using
        Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 2) 4
    rw [← hp]
    exact preimage_mono ((ball_subset_ball (by norm_num : (8 : ℝ) ≤ 16)).trans h16)
  let Λw : ℝ := (2 : ℝ) ^ (2 - (d : ℝ)) * Λ
  have henergyw : (∫ y in Ωw, weakEnergyDensity hw y) ≤ Λw := by
    rw [producer_integral_energy_compAddSmul hu a (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left henergy (Real.rpow_nonneg (by norm_num) _)
  let σ : ℝ := 2 * (1 / (10 : ℝ) ^ 16) / 100
  have hσ : 0 < σ := by norm_num [σ]
  have hσ1 : σ ≤ 1 := by norm_num [σ]
  have hK : 0 ≤ pinchingScaleCoefficient d := pinching_scale_coefficient_nonneg hd
  have hJ0 : 0 ≤ pinchingJWithError d G Λ Δ g := pinching_j_with_error_nonneg d G Λ Δ g
  have hFine0 : 0 ≤ pinchingFineLossWithError d G Λ Δ δ s ξ :=
    pinching_fine_loss_with_error_nonneg d G Λ Δ ξ hδ hs
  have hC : 1 / 2 ≤ 1 / 2 + 4 * σ ^ (1 - (d : ℝ)) :=
    le_add_of_nonneg_right (by positivity)
  intro x hx
  rcases hx with ⟨hxrange, hxball⟩
  rcases hxrange with ⟨p, hp⟩
  have hphysicalRange : (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF) := by
    refine ⟨p, ?_⟩
    rw [← hp, add_sub_cancel_left, smul_smul]
    norm_num
  let y : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (x - a)
  have hxy : a + (2 : ℝ) • y = x := by
    simp only [y, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    abel
  have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    have hxn : ‖x - a‖ < 4 := by simpa only [mem_ball, dist_eq_norm] using hxball
    rw [mem_ball, dist_zero_right]
    change ‖(1 / 2 : ℝ) • (x - a)‖ < 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hxn]
  have hyrange : (1 / 2 : ℝ) • y ∈ range (D.limitMap hF) := by
    simpa only [y, smul_smul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
      using hphysicalRange
  have hcv0 : 0 ≤ cv y := witnessRadiusEnvelope_nonneg _ _ _ _ _
  have hcvcap : cv y ≤ 1 / (10 : ℝ) ^ 16 :=
    D.physical_witnessRadiusEnvelope_le_cap_on_normalized_limit
      Good
      P₀ hF hsmall (by norm_num) hback hyrange hy
  have hcap : 2 * cv y ≤ 2 * (1 / (10 : ℝ) ^ 16) :=
    mul_le_mul_of_nonneg_left hcvcap (by norm_num)
  have hradius : min (2 * cv y) (2 * (1 / (10 : ℝ) ^ 16)) / 100 =
      2 * cv y / 100 := by rw [min_eq_left hcap]
  have hxn : ‖x - a‖ < 4 := by simpa only [mem_ball, dist_eq_norm] using hxball
  have hball8 : ball x 8 ⊆ ball o 20 := by
    apply (ball_subset_ball' (y := a) ?_).trans h16
    rw [dist_eq_norm]
    linarith only [hxn]
  have hnormal := D.normal_offset_le_twice_cap_on_normalized_limit
    Good
    P₀ hF hsmall (by norm_num : (0 : ℝ) < 1 / (10 : ℝ) ^ 16)
    (by norm_num : 1 / (10 : ℝ) ^ 16 < 2) hback hyrange hy
  have hnormalPhysical : ‖P₀ᗮ.starProjection (x - a)‖ ≤
      4 * ((33000 * G + 4) * (Δ : ℝ)) * (1 / (10 : ℝ) ^ 16) := by
    change ‖P₀ᗮ.starProjection ((1 / 2 : ℝ) • (x - a))‖ ≤
      2 * ((33000 * G + 4) * (Δ : ℝ)) * (1 / (10 : ℝ) ^ 16) at hnormal
    rw [map_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hnormal
    linarith only [hnormal]
  have hvol : volume.real (ball a 8) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 8) := by
    simp only [measureReal_def, Measure.addHaar_ball_center]
  have hT := (integral_weakTangentialEnergyDensity_le_weakSymmetryEnergy hu P₀ a
    (by norm_num : (0 : ℝ) < 8)
    ((ball_subset_ball (by norm_num : (8 : ℝ) ≤ 16)).trans h16)).trans
      (mul_le_mul_of_nonneg_left h8.le
        (div_nonneg measureReal_nonneg (sq_nonneg (8 : ℝ))))
  norm_num only [show (8 : ℝ) ^ 2 = 64 by norm_num] at hT
  rw [hvol] at hT
  have hnormalSq := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnormalPhysical)).mpr
      hnormalPhysical) hΛ0
  have hQ : 32 * (∫ z in ball a 8, weakTangentialEnergyDensity hu P₀ z) +
      2 * ‖P₀ᗮ.starProjection (x - a)‖ ^ 2 * Λ ≤
        32 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 8) / 64 * g) +
          2 * (4 * ((33000 * G + 4) * (Δ : ℝ)) * (1 / (10 : ℝ) ^ 16)) ^ 2 * Λ := by
    nlinarith only [hT, hnormalSq]
  have hJ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg Λ)
  have hupperAt := hstationary.regularizedDirichletEnergy_upper_near_plane_of_anchor
    hd isOpen_ball isBounded_ball a x P₀ hxn h16 henergy hupper hanchor
  dsimp only at hupperAt
  have hupperBound : regularizedDirichletEnergy hu x 8 ≤ M +
      28 * Real.sqrt Λ * Real.sqrt (pinchingRadialCoefficient d 14 * h) +
        pinchingJWithError d G Λ Δ g / 2 := by
    have hhalf := div_le_div_of_nonneg_right hJ (by norm_num : (0 : ℝ) ≤ 2)
    exact hupperAt.trans (add_le_add le_rfl hhalf)
  change 0 ≤ 2 * cv y ∧ 2 * cv y ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧ _
  refine ⟨mul_nonneg (by norm_num) hcv0, hcap, ?_, ?_⟩
  · intro hcpos
    change 0 ≤ regularizedDirichletEnergy hu x 8 -
        regularizedDirichletEnergy hu x
          (min (2 * cv y) (2 * (1 / (10 : ℝ) ^ 16)) / 100) ∧ _
    rw [hradius]
    change 0 < 2 * cv y at hcpos
    have hcvpos : 0 < cv y := by linarith only [hcpos]
    have hρpos : 0 < 2 * cv y / 100 := by positivity
    have hρσ : 2 * cv y / 100 ≤ σ :=
      div_le_div_of_nonneg_right hcap (by norm_num)
    have hρ8 : 2 * cv y / 100 ≤ 8 := hρσ.trans (hσ1.trans (by norm_num))
    refine ⟨sub_nonneg.mpr (hstationary.monotoneOn_regularizedDirichletEnergy
      measurableSet_ball isBounded_ball x hball8 ⟨hρpos, hρ8⟩
      ⟨by norm_num, le_rfl⟩ hρ8), ?_⟩
    rcases lt_or_eq_of_le hcvcap with hcvlt | hcveq
    · have hlower :=
        hwstationary.regularizedDirichletEnergy_lower_on_limit_of_shifted_energy_witnesses
        (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall) (hfine := hfine)
        (δ := δ) (σ := s) (ξ := ξ) (Λ := Λw) hd hΩw hΩwb h4w henergyw hyrange hy hcvpos hcvlt
      have heq : regularizedDirichletEnergy hw y (cv y / 100) =
          regularizedDirichletEnergy hu x (2 * cv y / 100) := by
        have hhscale := regularizedDirichletEnergy_compAddSmul hu a y
          (by norm_num : (0 : ℝ) < 2) (div_pos hcvpos (by norm_num : (0 : ℝ) < 100))
        simpa only [hw, hxy, show 2 * (cv y / 100) = 2 * cv y / 100 by ring]
          using hhscale
      rw [heq] at hlower
      have hlo : M - pinchingFineLossWithError d G Λ Δ δ s ξ ≤
          regularizedDirichletEnergy hu x (2 * cv y / 100) := by
        change M - δ - (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (150 * (10 : ℝ) ^ 16) ^ d) *
          (s + Real.sqrt ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * Λw) *
            Real.sqrt (s + (((33000 * G + 4) * (Δ : ℝ)) + ξ) ^ 2 *
              ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * Λw))) ≤ _
          at hlower
        dsimp only [pinchingFineLossWithError]
        dsimp only [Λw] at hlower
        linarith only [hlower]
      have hJcoef := mul_le_mul_of_nonneg_right hC hJ0
      have hKh : 0 ≤ pinchingScaleCoefficient d * h := mul_nonneg hK hh.le
      have htotal : regularizedDirichletEnergy hu x 8 -
          regularizedDirichletEnergy hu x (2 * cv y / 100) ≤
            pinchingAnchorLoss d Λ h + pinchingGeometryLossWithError d G Λ Δ g δ s ξ := by
        change _ ≤ pinchingScaleCoefficient d * h +
          28 * Real.sqrt Λ * Real.sqrt (pinchingRadialCoefficient d 14 * h) +
          (pinchingFineLossWithError d G Λ Δ δ s ξ +
            (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * pinchingJWithError d G Λ Δ g)
        nlinarith only [hlo, hupperBound, hJcoef, hKh]
      exact htotal.trans_lt hbudget
    · have hpinch :=
        hstationary.regularizedDirichletEnergy_pinching_on_fourfold_normalized_limit
          hd isOpen_ball isBounded_ball a x P₀
          (by norm_num : (0 : ℝ) < 1 / (10 : ℝ) ^ 16)
          (by norm_num : 1 / (10 : ℝ) ^ 16 < 2) hσ hσ1 hxn h16
          henergy hupper hanchor h8.le
          Good
          D hF hsmall hback hphysicalRange
      have hbound : regularizedDirichletEnergy hu x 8 -
          regularizedDirichletEnergy hu x σ ≤ pinchingAnchorLoss d Λ h +
            (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * pinchingJWithError d G Λ Δ g := by
        have hraw := hpinch.2
        change regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x σ ≤
          pinchingAnchorLoss d Λ h +
            (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) *
              (Real.sqrt Λ * Real.sqrt (32 * (volume.real (ball a 8) / 64 * g) +
                2 * (4 * ((33000 * G + 4) * (Δ : ℝ)) *
                  (1 / (10 : ℝ) ^ 16)) ^ 2 * Λ)) at hraw
        rw [hvol] at hraw
        exact hraw
      rw [hcveq]
      change regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x σ < ζ
      change pinchingAnchorLoss d Λ h +
        (pinchingFineLossWithError d G Λ Δ δ s ξ +
          (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * pinchingJWithError d G Λ Δ g) < ζ at hbudget
      calc
        _ ≤ pinchingAnchorLoss d Λ h +
            (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * pinchingJWithError d G Λ Δ g := hbound
        _ ≤ pinchingAnchorLoss d Λ h +
            (pinchingFineLossWithError d G Λ Δ δ s ξ +
              (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * pinchingJWithError d G Λ Δ g) :=
          add_le_add le_rfl (le_add_of_nonneg_left hFine0)
        _ < ζ := hbudget
  · intro hczero
    change 2 * cv y = 0 at hczero
    have hcvzero : cv y = 0 := by linarith only [hczero]
    obtain ⟨density, hdensity0, hlim, hlower⟩ :=
      hwstationary.exists_regularizedEnergy_density_lower_on_limit_of_shifted_energy_witnesses
        (P₀ := P₀) (L := L) (hF := hF) (D := D) (hsmall := hsmall) (hfine := hfine)
        (δ := δ) (σ := s) (ξ := ξ) (Λ := Λw) hd hΩw hΩwb h4w henergyw hyrange hy hcvzero
    have hlimPhysical : Tendsto (regularizedDirichletEnergy hu x)
        (𝓝[>] 0) (𝓝 density) := by
      have ht := producer_tendsto_energy_of_compAddSmul hu a y
        (by norm_num : (0 : ℝ) < 2) hlim
      simpa only [hxy] using ht
    have hlo : M - pinchingFineLossWithError d G Λ Δ δ s ξ ≤ density := by
      change M - δ - (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (150 * (10 : ℝ) ^ 16) ^ d) *
        (s + Real.sqrt ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * Λw) *
          Real.sqrt (s + (((33000 * G + 4) * (Δ : ℝ)) + ξ) ^ 2 *
            ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ * Λw))) ≤ density
        at hlower
      dsimp only [pinchingFineLossWithError]
      dsimp only [Λw] at hlower
      linarith only [hlower]
    have hdensityUpper : density ≤ regularizedDirichletEnergy hu x 8 := by
      apply le_of_tendsto hlimPhysical
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 8)] with r hr
      exact hstationary.monotoneOn_regularizedDirichletEnergy measurableSet_ball
        isBounded_ball x hball8 ⟨hr.1, hr.2.le⟩ ⟨by norm_num, le_rfl⟩ hr.2.le
    have hJcoef := mul_le_mul_of_nonneg_right hC hJ0
    have hKh : 0 ≤ pinchingScaleCoefficient d * h := mul_nonneg hK hh.le
    have htotal : regularizedDirichletEnergy hu x 8 - density ≤
        pinchingAnchorLoss d Λ h + pinchingGeometryLossWithError d G Λ Δ g δ s ξ := by
      change _ ≤ pinchingScaleCoefficient d * h +
        28 * Real.sqrt Λ * Real.sqrt (pinchingRadialCoefficient d 14 * h) +
        (pinchingFineLossWithError d G Λ Δ δ s ξ +
          (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * pinchingJWithError d G Λ Δ g)
      nlinarith only [hlo, hupperBound, hJcoef, hKh]
    exact ⟨density, hdensity0, hlimPhysical, sub_nonneg.mpr hdensityUpper,
      htotal.trans_lt hbudget⟩

private theorem pinching_on_selected_limit_of_energy_witnesses
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    {g ε ζ h M : ℝ} (hg : 0 < g) (hh : 0 < h)
    {M₁ M₂ : ℝ≥0}
    (hbudget : pinchingAnchorLoss d Λ h +
      pinchingGeometryLoss d (Reifenberg.graphBound M₁ M₂) Λ ε g < ζ)
    (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (o : EuclideanSpace ℝ (Fin d))
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
    (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (Good : EuclideanSpace ℝ (Fin d) → ℝ → Prop)
    (hstationary : IsDomainStationary hu) (ha : a ∈ ball o 1)
    (henergy : (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ)
    (hupper : regularizedDirichletEnergy hu a 16 ≤ M)
    (hanchor : M - h ≤ regularizedDirichletEnergy hu a 1)
    (h8 : weakSymmetryEnergy hu P₀ a 8 < g) :
    let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
    let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    let Δ := Real.toNNReal (pinchingDelta d ε g)
    ∀ (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
      (hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
      (D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂),
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x < r →
        ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 3 ∧
          M - g ≤ regularizedDirichletEnergy hw z r ∧
          dist z x < r / 2 ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
          L x r = AffineSubspace.mk' z P) →
      let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
      let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
      let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
      ∀ x ∈ K ∩ ball a 4,
        0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
        (0 < c x →
          0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
            regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
        (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
          Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
          0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
            regularizedDirichletEnergy hu x 8 - density < ζ) := by
  dsimp only
  intro L hF D hsmall hback hfine
  have hΔ : (Real.toNNReal (pinchingDelta d ε g) : ℝ) = pinchingDelta d ε g :=
    Real.coe_toNNReal _ (by unfold pinchingDelta; positivity)
  have hbudget' : pinchingAnchorLoss d Λ h +
      pinchingGeometryLossWithError d (Reifenberg.graphBound M₁ M₂) Λ
        (Real.toNNReal (pinchingDelta d ε g)) g g g 0 < ζ := by
    simpa only [pinchingGeometryLossWithError, pinchingFineLossWithError,
      pinchingJWithError, hΔ, add_zero, pinchingGeometryLoss, pinchingFineLoss,
      pinchingJ, pinchingAlpha] using hbudget
  refine pinching_on_selected_limit_of_shifted_energy_witnesses
    d hd Λ hΛ0 (δ := g) (s := g) (ξ := 0) hg.le hg.le hh hbudget'
    n u o hu a P₀ k Good hstationary ha henergy hupper hanchor h8
    L hF D hsmall hback ?_
  intro x r hr hrcap hcr
  obtain ⟨z, P, hz, he, hdist, hscore, hL⟩ := hfine x r hr hrcap hcr
  refine ⟨z, P, z, hz, he, hdist, hscore, ?_, ?_, hL⟩
  · simp only [sub_self, Submodule.zero_mem]
  · simp only [sub_self, norm_zero, zero_mul, le_refl]

/-- Uniform budgets and positive tolerances produce one actual enlarged family
whose reduced positive-cutoff energy, or genuine zero-cutoff density, is within
ζ of theta-eight on the SAME physical limit. The original source and baseline
are retained. Positive caller caps on g and the actual approximation coefficient
allow later same-family estimates. A requested positive graph tolerance is
budgeted against the exact two-transition constant for this same cutoff data.
This theorem asserts neither annular coverage, graph extension across a
truncation boundary, nor packing. -/
theorem exists_annular_limit_energy_pinching_parameters
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    {ε ζ gmax αmax δgraph : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
    (hgmax : 0 < gmax) (hαmax : 0 < αmax) (hδgraph : 0 < δgraph) :
    ∃ M₁ M₂ : ℝ≥0, ∃ g η h : ℝ, 0 < g ∧ g ≤ gmax ∧ 0 < η ∧ 0 < h ∧
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) *
        (Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
          Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε)) : ℝ) ≤ αmax ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      let Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
        Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε))
      let q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         let B₁ := F B₀
         let B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δgraph / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
            annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
              k g ε M z (q x r) ∧
            dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
            L x r = AffineSubspace.mk' z P) ∧
        let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) := by
  obtain ⟨M₁, M₂, hdata⟩ :=
    Reifenberg.exists_cutoffData (E := EuclideanSpace ℝ (Fin d))
  let G : ℝ := Reifenberg.graphBound M₁ M₂
  let B : ℝ≥0 :=
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂
  obtain ⟨g, hg, hgcapped, hαcapped, hlocalize, hcompare, hgraph, hreg, hgeometry⟩ :=
    exists_pinching_good_tolerance d G B Λ hε hζ hgmax hαmax hδgraph
  obtain ⟨η, hη, hbuild⟩ := exists_pos_enlarged_annular_reifenberg_threshold
    (d := d) Λ hg hlocalize hcompare
  obtain ⟨h, hh, hradial, hanchorLoss⟩ :=
    exists_pinching_anchor_tolerance d Λ hη hζ
  refine ⟨M₁, M₂, g, η, h, hg, hgcapped, hη, hh, ?_, ?_⟩
  · change (33000 * G + 4) * (Real.toNNReal (pinchingDelta d ε g) : ℝ) ≤ αmax
    rw [Real.coe_toNNReal _ (by unfold pinchingDelta; positivity)]
    exact hαcapped
  intro n u o hu a P₀ k M hstationary ha hP₀ henergy hupper hanchor hscore
  have h16 : ball a 16 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hdist : dist a o < 1 := ha
    linarith only [hdist]
  have hrad := hstationary.radial_energy_le_of_anchor hd measurableSet_ball
    isBounded_ball a (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) < 16) h16 hupper hanchor
  have hradSmall : (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η :=
    hrad.trans_lt hradial
  obtain ⟨h8, hfamily⟩ := hbuild n u o hu a P₀ k hstationary ha hP₀
    henergy hscore hradSmall
  obtain ⟨L, hF, hback, hfinePhysical⟩ := hfamily M
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let Δ : ℝ≥0 := Real.toNNReal (pinchingDelta d ε g)
  let q := fun x r => if cv x < r then r
    else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
  have hΔ : (Δ : ℝ) = pinchingDelta d ε g :=
    Real.coe_toNNReal _ (by unfold pinchingDelta; positivity)
  have hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 := by
    apply NNReal.coe_le_coe.mp
    change G * (Δ : ℝ) ≤ (1 / 100000 : ℝ)
    rw [hΔ]
    exact hgraph
  have hregularity : ((B * Δ : ℝ≥0) : ℝ) ≤
      min (1 / 100000 : ℝ) (δgraph / 200) := by
    rw [NNReal.coe_mul, hΔ]
    exact hreg
  obtain ⟨D⟩ := hdata (fun z => cv ((2 : ℝ) • z) / 2)
  have hDsource : (fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹'
      ball a 6 = ball 0 3 := by
    simpa only [smul_zero, add_zero, show (2 : ℝ) * 3 = 6 by norm_num] using
      Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 2) 3
  have hfine : ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
      ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
          k g ε M z (q x r) ∧
        dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
        Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
        L x r = AffineSubspace.mk' z P := by
    intro x r hr hrcap hcr
    obtain ⟨z, P, hgood, hdist, hqr, hrank, hsym, hplane⟩ :=
      hfinePhysical x r hr hrcap hcr
    have hq : 0 < q x r := by
      change dist z x < q x r / 2 at hdist
      linarith only [hdist, dist_nonneg (x := z) (y := x)]
    have hgoodw : annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
        k g ε M z (q x r) := by
      have ht := (annularGoodRadius_compAddSmul_iff hu (ball a 6) k g ε M a z
        (by norm_num : (0 : ℝ) < 2) hq).mpr hgood
      simpa only [hw, hDsource] using ht
    have hsymw : weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g := by
      simpa only [hw, weakSymmetryEnergy_compAddSmul hu P a z
        (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) ^ 16 * r)] using hsym
    exact ⟨z, P, hgoodw, hdist, hqr, hrank, hsymw, hplane⟩
  refine ⟨L, hF, D, hsmall, hregularity, h8, hback, hfine, ?_⟩
  have hbudget : pinchingAnchorLoss d Λ h + pinchingGeometryLoss d G Λ ε g < ζ := by
    linarith only [hanchorLoss, hgeometry]
  exact pinching_on_selected_limit_of_energy_witnesses d hd Λ hΛ0 hg hh hbudget
    n u o hu a P₀ k
    (annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε M)
    hstationary ha henergy hupper hanchor h8 L hF D hsmall hback
    (fun x r hr hrcap hcr => by
      obtain ⟨z, P, hg, hz, _hq, _hP, hs, hL⟩ := hfine x r hr hrcap hcr.le
      have hcr' : cv x < r := hcr
      simp only [q, ite_eq_left hcr'] at hg hz
      exact ⟨z, P, hg.1, hg.2.2, hz, hs, hL⟩)

/-- Uniform budgets and positive tolerances produce one actual bounded-window enlarged family
whose reduced positive-cutoff energy, or genuine zero-cutoff density, is within
ζ of theta-eight on the SAME physical limit. The original source and baseline
are retained. Positive caller caps on g and the actual approximation coefficient
allow later same-family estimates. A requested positive graph tolerance is
budgeted against the exact two-transition constant for this same cutoff data.
This theorem asserts neither annular coverage, graph extension across a
truncation boundary, nor packing. -/
theorem exists_windowed_annular_limit_energy_pinching_parameters
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    {ε ζ gmax αmax δgraph : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
    (hgmax : 0 < gmax) (hαmax : 0 < αmax) (hδgraph : 0 < δgraph) :
    ∃ M₁ M₂ : ℝ≥0, ∃ g η h : ℝ, 0 < g ∧ g ≤ gmax ∧ 0 < η ∧ 0 < h ∧
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) *
        (Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
          Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε)) : ℝ) ≤ αmax ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      let Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
        Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε))
      let q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         let B₁ := F B₀
         let B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δgraph / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z (q x r) ∧
            dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
            L x r = AffineSubspace.mk' z P) ∧
        let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) := by
  obtain ⟨M₁, M₂, hdata⟩ :=
    Reifenberg.exists_cutoffData (E := EuclideanSpace ℝ (Fin d))
  let G : ℝ := Reifenberg.graphBound M₁ M₂
  let B : ℝ≥0 :=
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂
  obtain ⟨g, hg, hgcapped, hαcapped, hlocalize, hcompare, hgraph, hreg, hgeometry⟩ :=
    exists_pinching_good_tolerance d G B Λ hε hζ hgmax hαmax hδgraph
  obtain ⟨η, hη, hbuild⟩ := exists_pos_enlarged_windowed_annular_reifenberg_threshold
    (d := d) Λ hg hlocalize hcompare
  obtain ⟨h, hh, hradial, hanchorLoss⟩ :=
    exists_pinching_anchor_tolerance d Λ hη hζ
  refine ⟨M₁, M₂, g, η, h, hg, hgcapped, hη, hh, ?_, ?_⟩
  · change (33000 * G + 4) * (Real.toNNReal (pinchingDelta d ε g) : ℝ) ≤ αmax
    rw [Real.coe_toNNReal _ (by unfold pinchingDelta; positivity)]
    exact hαcapped
  intro n u o hu a P₀ k M hstationary ha hP₀ henergy hupper hanchor hscore
  have h16 : ball a 16 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hdist : dist a o < 1 := ha
    linarith only [hdist]
  have hrad := hstationary.radial_energy_le_of_anchor hd measurableSet_ball
    isBounded_ball a (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) < 16) h16 hupper hanchor
  have hradSmall : (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η :=
    hrad.trans_lt hradial
  obtain ⟨h8, hfamily⟩ := hbuild n u o hu a P₀ k hstationary ha hP₀
    henergy hscore hradSmall
  obtain ⟨L, hF, hback, hfinePhysical⟩ := hfamily M
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let Δ : ℝ≥0 := Real.toNNReal (pinchingDelta d ε g)
  let q := fun x r => if cv x < r then r
    else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
  have hΔ : (Δ : ℝ) = pinchingDelta d ε g :=
    Real.coe_toNNReal _ (by unfold pinchingDelta; positivity)
  have hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 := by
    apply NNReal.coe_le_coe.mp
    change G * (Δ : ℝ) ≤ (1 / 100000 : ℝ)
    rw [hΔ]
    exact hgraph
  have hregularity : ((B * Δ : ℝ≥0) : ℝ) ≤
      min (1 / 100000 : ℝ) (δgraph / 200) := by
    rw [NNReal.coe_mul, hΔ]
    exact hreg
  obtain ⟨D⟩ := hdata (fun z => cv ((2 : ℝ) • z) / 2)
  have hDsource : (fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹'
      ball a 6 = ball 0 3 := by
    simpa only [smul_zero, add_zero, show (2 : ℝ) * 3 = 6 by norm_num] using
      Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 2) 3
  have hfine : ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
      ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
        windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
          k g ε M z (q x r) ∧
        dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
        Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
        L x r = AffineSubspace.mk' z P := by
    intro x r hr hrcap hcr
    obtain ⟨z, P, hgood, hdist, hqr, hrank, hsym, hplane⟩ :=
      hfinePhysical x r hr hrcap hcr
    have hq : 0 < q x r := by
      change dist z x < q x r / 2 at hdist
      linarith only [hdist, dist_nonneg (x := z) (y := x)]
    have hgoodw : windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
        k g ε M z (q x r) := by
      have ht := (windowedAnnularGoodRadius_compAddSmul_iff hu (ball a 6) 1 k g ε M a z
        (by norm_num : (0 : ℝ) < 2) hq).mpr (by simpa only [mul_one] using hgood)
      simpa only [hw, hDsource] using ht
    have hsymw : weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g := by
      simpa only [hw, weakSymmetryEnergy_compAddSmul hu P a z
        (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) ^ 16 * r)] using hsym
    exact ⟨z, P, hgoodw, hdist, hqr, hrank, hsymw, hplane⟩
  refine ⟨L, hF, D, hsmall, hregularity, h8, hback, hfine, ?_⟩
  have hbudget : pinchingAnchorLoss d Λ h + pinchingGeometryLoss d G Λ ε g < ζ := by
    linarith only [hanchorLoss, hgeometry]
  exact pinching_on_selected_limit_of_energy_witnesses d hd Λ hΛ0 hg hh hbudget
    n u o hu a P₀ k
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    hstationary ha henergy hupper hanchor h8 L hF D hsmall hback
    (fun x r hr hrcap hcr => by
      obtain ⟨z, P, hg, hz, _hq, _hP, hs, hL⟩ := hfine x r hr hrcap hcr.le
      have hcr' : cv x < r := hcr
      simp only [q, ite_eq_left hcr'] at hg hz
      exact ⟨z, P, hg.1, hg.2.2, hz, hs, hL⟩)

private def gramPinchingChi (k : ℕ) (ε g : ℝ) : ℝ :=
  Real.sqrt (12 * ((k : ℝ) + 1) * g / ε)

private def gramPinchingDelta (d k : ℕ) (ε g : ℝ) : ℝ :=
  (10 : ℝ) ^ 13 *
    (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε) +
      16 * (10 : ℝ) ^ 16 * gramPinchingChi k ε g)

private def gramPinchingAlpha (d k : ℕ) (G ε g : ℝ) : ℝ :=
  (33000 * G + 4) * gramPinchingDelta d k ε g

private def gramPinchingEffectiveOffset (d k : ℕ) (G ε g : ℝ) : ℝ :=
  gramPinchingAlpha d k G ε g + (10 : ℝ) ^ 16 * gramPinchingChi k ε g

private def gramPinchingJ (d k : ℕ) (G Λ ε g : ℝ) : ℝ :=
  Real.sqrt Λ * Real.sqrt
    (32 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 8) / 64 * g) +
      2 * (4 * gramPinchingAlpha d k G ε g * (1 / (10 : ℝ) ^ 16)) ^ 2 * Λ)

private def gramPinchingFineLoss (d k : ℕ) (G Λ ε g : ℝ) : ℝ :=
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let L := ω⁻¹ * ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)
  g + (16 * ω * (150 * (10 : ℝ) ^ 16) ^ d) *
    (7 * g + Real.sqrt L *
      Real.sqrt (7 * g + (gramPinchingEffectiveOffset d k G ε g) ^ 2 * L))

private def gramPinchingGeometryLoss (d k : ℕ) (G Λ ε g : ℝ) : ℝ :=
  let σ : ℝ := 2 * (1 / (10 : ℝ) ^ 16) / 100
  gramPinchingFineLoss d k G Λ ε g +
    (1 / 2 + 4 * σ ^ (1 - (d : ℝ))) * gramPinchingJ d k G Λ ε g

private theorem exists_gram_pinching_good_tolerance (d : ℕ) (G B Λ : ℝ)
    {ε ζ gmax αmax δgraph : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
    (hgmax : 0 < gmax) (hαmax : 0 < αmax) (hδgraph : 0 < δgraph) :
    ∃ g : ℝ, 0 < g ∧ g ≤ gmax ∧
      1024 * (4 : ℝ) ^ d * g ≤ ε * (1 / (10 : ℝ) ^ 16) ^ 2 ∧
      (40000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d * (7 * g) ≤ ε ∧
      ∀ k : ℕ, k < d →
        gramPinchingEffectiveOffset d k G ε g ≤ αmax ∧
        3072 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16) ^ 2 * g ≤ ε ∧
        G * gramPinchingDelta d k ε g ≤ 1 / 100000 ∧
        B * gramPinchingDelta d k ε g ≤ min (1 / 100000) (δgraph / 200) ∧
        gramPinchingGeometryLoss d k G Λ ε g < ζ / 2 := by
  have hl : Tendsto (fun g : ℝ => 1024 * (4 : ℝ) ^ d * g) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_id : Tendsto (fun g : ℝ => g) (𝓝 0) (𝓝 0)).const_mul
        (1024 * (4 : ℝ) ^ d)
  have hc : Tendsto (fun g : ℝ => (40000 : ℝ) ^ 2 *
      (8 * (10 : ℝ) ^ 13) ^ d * (7 * g)) (𝓝 0) (𝓝 0) := by
    have ht := (tendsto_id : Tendsto (fun g : ℝ => g) (𝓝 0) (𝓝 0)).const_mul
      ((40000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d * 7)
    simpa only [id_eq, mul_zero, mul_assoc] using ht
  have hregbound : 0 < min (1 / 100000 : ℝ) (δgraph / 200) :=
    lt_min (by norm_num) (div_pos hδgraph (by norm_num))
  have hrank : ∀ k : Fin d, ∀ᶠ g in 𝓝 (0 : ℝ),
      gramPinchingEffectiveOffset d k G ε g < αmax ∧
      3072 * ((k.val : ℝ) + 1) * ((10 : ℝ) ^ 16) ^ 2 * g < ε ∧
      G * gramPinchingDelta d k ε g < 1 / 100000 ∧
      B * gramPinchingDelta d k ε g < min (1 / 100000) (δgraph / 200) ∧
      gramPinchingGeometryLoss d k G Λ ε g < ζ / 2 := by
    intro k
    have ha : ContinuousAt (gramPinchingEffectiveOffset d k G ε) 0 := by
      unfold gramPinchingEffectiveOffset gramPinchingAlpha gramPinchingDelta gramPinchingChi
      fun_prop
    have hat : Tendsto (gramPinchingEffectiveOffset d k G ε) (𝓝 0) (𝓝 0) := by
      simpa [gramPinchingEffectiveOffset, gramPinchingAlpha,
        gramPinchingDelta, gramPinchingChi] using ha.tendsto
    have hs : Tendsto (fun g : ℝ =>
        3072 * ((k.val : ℝ) + 1) * ((10 : ℝ) ^ 16) ^ 2 * g) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        (tendsto_id : Tendsto (fun g : ℝ => g) (𝓝 0) (𝓝 0)).const_mul
          (3072 * ((k.val : ℝ) + 1) * ((10 : ℝ) ^ 16) ^ 2)
    have hgd : ContinuousAt (fun g : ℝ => G * gramPinchingDelta d k ε g) 0 := by
      unfold gramPinchingDelta gramPinchingChi
      fun_prop
    have hgt : Tendsto (fun g : ℝ => G * gramPinchingDelta d k ε g) (𝓝 0) (𝓝 0) := by
      simpa [gramPinchingDelta, gramPinchingChi] using hgd.tendsto
    have hbd : ContinuousAt (fun g : ℝ => B * gramPinchingDelta d k ε g) 0 := by
      unfold gramPinchingDelta gramPinchingChi
      fun_prop
    have hbt : Tendsto (fun g : ℝ => B * gramPinchingDelta d k ε g) (𝓝 0) (𝓝 0) := by
      simpa [gramPinchingDelta, gramPinchingChi] using hbd.tendsto
    have hfd : ContinuousAt (gramPinchingGeometryLoss d k G Λ ε) 0 := by
      unfold gramPinchingGeometryLoss gramPinchingFineLoss gramPinchingJ
        gramPinchingEffectiveOffset gramPinchingAlpha gramPinchingDelta gramPinchingChi
      fun_prop
    have hft : Tendsto (gramPinchingGeometryLoss d k G Λ ε) (𝓝 0) (𝓝 0) := by
      simpa [gramPinchingGeometryLoss, gramPinchingFineLoss, gramPinchingJ,
        gramPinchingEffectiveOffset, gramPinchingAlpha, gramPinchingDelta,
        gramPinchingChi] using hfd.tendsto
    exact (hat.eventually_lt_const hαmax).and ((hs.eventually_lt_const hε).and
      ((hgt.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 100000)).and
        ((hbt.eventually_lt_const hregbound).and
          (hft.eventually_lt_const (by positivity : 0 < ζ / 2)))))
  have hall := Filter.eventually_all.mpr hrank
  obtain ⟨g, hg, hcap, hlocal, hcompare, hranks⟩ := exists_positive_in_nhds
    ((tendsto_id.eventually_lt_const hgmax).and
      ((hl.eventually_lt_const (by positivity : 0 < ε * (1 / (10 : ℝ) ^ 16) ^ 2)).and
        ((hc.eventually_lt_const hε).and hall)))
  refine ⟨g, hg, hcap.le, hlocal.le, hcompare.le, ?_⟩
  intro k hk
  obtain ⟨ha, hs, hgraph, hreg, hloss⟩ := hranks ⟨k, hk⟩
  exact ⟨ha.le, hs.le, hgraph.le, hreg.le, hloss⟩

private theorem gram_pinching_on_selected_limit
    (d : ℕ) (hd : 0 < d) (k : ℕ) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    {g ε ζ h M : ℝ} (hg : 0 < g) (hε : 0 < ε) (hh : 0 < h)
    {M₁ M₂ : ℝ≥0}
    (hbudget : pinchingAnchorLoss d Λ h +
      gramPinchingGeometryLoss d k (Reifenberg.graphBound M₁ M₂) Λ ε g < ζ)
    (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (o : EuclideanSpace ℝ (Fin d))
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
    (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hstationary : IsDomainStationary hu) (ha : a ∈ ball o 1)
    (henergy : (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ)
    (hupper : regularizedDirichletEnergy hu a 16 ≤ M)
    (hanchor : M - h ≤ regularizedDirichletEnergy hu a 1)
    (h8 : weakSymmetryEnergy hu P₀ a 8 < g) :
    let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
    let Good := windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M
    let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    let Δ := Real.toNNReal (gramPinchingDelta d k ε g)
    let q := fun x r => if cv x < r then r
      else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
    ∀ (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
      (hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
      (D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂),
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          Good z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                  regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
      let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
      let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
      ∀ x ∈ K ∩ ball a 4,
        0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
        (0 < c x →
          0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
            regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
        (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
          Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
          0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
            regularizedDirichletEnergy hu x 8 - density < ζ) := by
  dsimp only
  intro L hF D hsmall hback hfine
  let G : ℝ := Reifenberg.graphBound M₁ M₂
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let Good := windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M
  let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    Good (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  have hΔ : (Real.toNNReal (gramPinchingDelta d k ε g) : ℝ) =
      gramPinchingDelta d k ε g :=
    Real.coe_toNNReal _ (by unfold gramPinchingDelta gramPinchingChi; positivity)
  have hbudget' : pinchingAnchorLoss d Λ h +
      pinchingGeometryLossWithError d G Λ (Real.toNNReal (gramPinchingDelta d k ε g))
        g g (7 * g) ((10 : ℝ) ^ 16 * gramPinchingChi k ε g) < ζ := by
    simpa only [pinchingGeometryLossWithError, pinchingFineLossWithError,
      pinchingJWithError, hΔ, gramPinchingGeometryLoss, gramPinchingFineLoss,
      gramPinchingJ, gramPinchingEffectiveOffset, gramPinchingAlpha] using hbudget
  refine pinching_on_selected_limit_of_shifted_energy_witnesses
    d hd Λ hΛ0 (δ := g) (s := 7 * g)
    (ξ := (10 : ℝ) ^ 16 * gramPinchingChi k ε g) hg.le (by positivity) hh hbudget'
    n u o hu a P₀ k Good hstationary ha henergy hupper hanchor h8
    L hF D hsmall hback ?_
  intro x r hr hrcap hcr
  obtain ⟨z, P, w, hgood, hz, _hq, _hP, _hmin, hn, hscore, hshift, _hw, _hfit, hL⟩ :=
    hfine x r hr hrcap hcr.le
  have hq : (if cv x < r then r
      else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)) = r := ite_eq_left hcr
  have hgood' : Good z r := (congrArg (Good z) hq).mp hgood
  have hz' : dist z x < r / 2 :=
    (congrArg (fun t : ℝ => dist z x < t / 2) hq).mp hz
  have hχsq : (Real.sqrt (12 * ((k : ℝ) + 1) * g / ε)) ^ 2 =
      12 * ((k : ℝ) + 1) * g / ε := Real.sq_sqrt (by positivity)
  refine ⟨z, P, w, hgood'.1, hgood'.2.2, hz', hscore, hn, ?_, hL⟩
  dsimp only [gramPinchingChi]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε := hshift
    _ = (((10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε)) * r) ^ 2 := by
      simp only [mul_pow, hχsq]
      ring

/-- Uniform pre-map choices produce energy pinching on the actual enlarged
bounded-window Gram family. The exact rank-dependent family error, the caller
cap on its effective raw-plane offset, and the same selected affine anchors
are retained. The fine tuple also retains tangential minimization and pointwise
spatial fit for future estimates. Positive subcap energy, the cap case, and the
actual zero-cutoff density are proved on this one limit carrier. No all-radii
symmetry, earlier-carrier identity, terminal cover, or packing is asserted.
The cutoff bounds depend only on the dimension and precede all tolerances. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_energy_pinching
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {ε ζ gmax αmax δgraph : ℝ}, 0 < ε → 0 < ζ →
      0 < gmax → 0 < αmax → 0 < δgraph →
    ∃ g η h : ℝ, 0 < g ∧ g ≤ gmax ∧ 0 < η ∧ 0 < h ∧
      (∀ k : ℕ, k < d →
        (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) *
          (Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε))) : ℝ) +
          (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε) ≤ αmax) ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      let Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε)))
      let q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         let B₁ := F B₀
         let B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δgraph / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) := by
  obtain ⟨M₁, M₂, hdata⟩ :=
    Reifenberg.exists_cutoffData (E := EuclideanSpace ℝ (Fin d))
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ0 ε ζ gmax αmax δgraph hε hζ hgmax hαmax hδgraph
  let G : ℝ := Reifenberg.graphBound M₁ M₂
  let B : ℝ≥0 :=
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
    let B₁ := F B₀
    let B₂ := F B₁
    B₂
  obtain ⟨g, hg, hgcapped, hlocalize, hcompare, hrank⟩ :=
    exists_gram_pinching_good_tolerance d G B Λ hε hζ hgmax hαmax hδgraph
  obtain ⟨η, hη, hpropagate⟩ := exists_pos_weakSymmetryEnergy_enlarged_threshold (d := d) Λ hg
  obtain ⟨h, hh, hradial, hanchorLoss⟩ :=
    exists_pinching_anchor_tolerance d Λ hη hζ
  refine ⟨g, η, h, hg, hgcapped, hη, hh, ?_, ?_⟩
  · intro k hk
    change (33000 * G + 4) * (Real.toNNReal (gramPinchingDelta d k ε g) : ℝ) +
      (10 : ℝ) ^ 16 * gramPinchingChi k ε g ≤ αmax
    rw [Real.coe_toNNReal _ (by unfold gramPinchingDelta gramPinchingChi; positivity)]
    exact (hrank k hk).1
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore
  obtain ⟨_hα, hshift, hgraph, hreg, hgeometry⟩ := hrank k hk
  have h16 : ball a 16 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hdist : dist a o < 1 := ha
    linarith only [hdist]
  have hrad := hstationary.radial_energy_le_of_anchor hd measurableSet_ball
    isBounded_ball a (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) < 16) h16 hupper hanchor
  have hradSmall : (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η :=
    hrad.trans_lt hradial
  have h8 := hpropagate n u o hu a P₀ hstationary ha henergy hscore hradSmall
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let Ωw := (fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹' ball o 20
  have hwstationary := hstationary.compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  have hΩw : MeasurableSet Ωw := measurableSet_ball.preimage (by fun_prop)
  have hΩwb : Bornology.IsBounded Ωw := by
    rw [show Ωw = ball ((1 / 2 : ℝ) • (o - a)) 10 from producer_pullback_source o a]
    exact isBounded_ball
  have h11w : ball (0 : EuclideanSpace ℝ (Fin d)) (11 / 2) ⊆ Ωw := by
    have hp : (fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹'
        ball a 11 = ball 0 (11 / 2) := by
      simpa only [smul_zero, add_zero, show (2 : ℝ) * (11 / 2) = 11 by norm_num] using
        Metric.preimage_add_smul_ball a 0 (by norm_num : (0 : ℝ) < 2) (11 / 2)
    rw [← hp]
    exact preimage_mono ((ball_subset_ball (by norm_num : (11 : ℝ) ≤ 16)).trans h16)
  have hglobalw : weakSymmetryEnergy hw P₀ 0 4 < g := by
    simpa only [hw, weakSymmetryEnergy_compAddSmul hu P₀ a 0
      (by norm_num : (0 : ℝ) < 2) 4, smul_zero, add_zero,
      show (2 : ℝ) * 4 = 8 by norm_num] using h8
  obtain ⟨L, hF, hback, hfine⟩ :=
    exists_windowed_annular_gram_reifenberg_subspace_family
      hwstationary hΩw hΩwb P₀ hk hP₀ (M := M) h11w hglobalw hlocalize hcompare hshift
  let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let Δ : ℝ≥0 := Real.toNNReal (gramPinchingDelta d k ε g)
  have hΔ : (Δ : ℝ) = gramPinchingDelta d k ε g :=
    Real.coe_toNNReal _ (by unfold gramPinchingDelta gramPinchingChi; positivity)
  have hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 := by
    apply NNReal.coe_le_coe.mp
    change G * (Δ : ℝ) ≤ (1 / 100000 : ℝ)
    rw [hΔ]
    exact hgraph
  have hregularity : ((B * Δ : ℝ≥0) : ℝ) ≤
      min (1 / 100000 : ℝ) (δgraph / 200) := by
    rw [NNReal.coe_mul, hΔ]
    exact hreg
  obtain ⟨D⟩ := hdata (fun z => cv ((2 : ℝ) • z) / 2)
  refine ⟨L, hF, D, hsmall, hregularity, h8, hback, hfine, ?_⟩
  have hbudget : pinchingAnchorLoss d Λ h +
      gramPinchingGeometryLoss d k G Λ ε g < ζ := by
    linarith only [hanchorLoss, hgeometry]
  exact gram_pinching_on_selected_limit d hd k Λ hΛ0 hg hε hh hbudget
    n u o hu a P₀ hstationary ha henergy hupper hanchor h8 L hF D hsmall hback hfine

/-- The original energy-parameter contract is the thin specialization of the
fixed-cutoff-bound primary. Its public type and complete actual output are
unchanged. -/
theorem exists_windowed_annular_gram_limit_energy_pinching_parameters
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    {ε ζ gmax αmax δgraph : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
    (hgmax : 0 < gmax) (hαmax : 0 < αmax) (hδgraph : 0 < δgraph) :
    ∃ M₁ M₂ : ℝ≥0, ∃ g η h : ℝ, 0 < g ∧ g ≤ gmax ∧ 0 < η ∧ 0 < h ∧
      (∀ k : ℕ, k < d →
        (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) *
          (Real.toNNReal ((10 : ℝ) ^ 13 *
            (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε) +
              16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε))) : ℝ) +
          (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε) ≤ αmax) ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      let Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε)))
      let q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         let B₁ := F B₀
         let B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δgraph / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_energy_pinching d hd
  exact ⟨M₁, M₂, hparameters Λ hΛ0 hε hζ hgmax hαmax hδgraph⟩

end DeGiorgi
end
