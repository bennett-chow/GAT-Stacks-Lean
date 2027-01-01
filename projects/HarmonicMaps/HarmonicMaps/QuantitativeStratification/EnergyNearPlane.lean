/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyDrop
import HarmonicMaps.Analysis.Sobolev.RegularizedSpatialEnergy
import HarmonicMaps.Analysis.Sobolev.MovingSpatialEnergy
import HarmonicMaps.QuantitativeStratification.EnergySymmetry
import HarmonicMaps.Analysis.Sobolev.ScaledWeakEnergy
import HarmonicMaps.Geometry.AffineDistance

/-!
# Energy transport near a symmetry plane

A genuine high-energy anchor supplies the enlarged outer-window estimate.
Fine radii instead use local symmetry, scaled local energy, and the actual
normal residual; their error is uniform when the compared radii shrink together.
The arguments share local moving-center transport without dropping the normal
term or assuming an exact shifted upper energy baseline.

Source: Chow--Jiang--Naber, Chapter9, `l:annular_decomp:anchored_energy`,
`l:annular_decomp:fine_energy_transport`, and
`c:annular_decomp:fine_energy_uniform`, working book v56.
-/
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
private theorem integral_energy_ball_le_total
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    {a : E} {r : ℝ} (hb : Metric.ball a r ⊆ Ω) :
    (∫ y in Metric.ball a r, weakEnergyDensity hu y) ≤ ∫ y in Ω, weakEnergyDensity hu y :=
  setIntegral_mono_set (integrable_weakEnergyDensity hu)
    (Eventually.of_forall (weakEnergyDensity_nonneg hu)) (Eventually.of_forall fun _ hy => hb hy)

private theorem sqrt_scaled_product {p E₀ I Λ Q : ℝ} (hp : 0 ≤ p)
    (hE : E₀ ≤ Λ) (hI : I ≤ Q) :
    Real.sqrt (p * E₀) * Real.sqrt (p * I) ≤ p * (Real.sqrt Λ * Real.sqrt Q) := by
  calc
    _ ≤ Real.sqrt (p * Λ) * Real.sqrt (p * Q) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul hp, Real.sqrt_mul hp]
      calc
        _ = (Real.sqrt p) ^ 2 * (Real.sqrt Λ * Real.sqrt Q) := by ring
        _ = _ := by rw [Real.sq_sqrt hp]

private theorem local_directional_bound
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (a : E) (P : Submodule ℝ E) (w : E) {R L Λ : ℝ}
    (hR : Metric.ball a R ⊆ Ω) (hw : ‖w‖ ≤ L)
    (hΛ : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ) :
    (∫ y in Metric.ball a R, ‖weakDifferential hu y w‖ ^ 2) ≤
      2 * L ^ 2 * (∫ y in Metric.ball a R, weakTangentialEnergyDensity hu P y) +
        2 * ‖Pᗮ.starProjection w‖ ^ 2 * Λ := by
  let hv := fun j => MemW1pWitness.restrict Metric.isOpen_ball hR (hu j)
  have hh := integral_weakDifferential_apply_sq_le_tangential_add_normal hv P w
  have he := (integral_energy_ball_le_total hu hR).trans hΛ
  have ht : 0 ≤ ∫ y in Metric.ball a R, weakTangentialEnergyDensity hu P y :=
    integral_nonneg (weakTangentialEnergyDensity_nonneg hu P)
  change (∫ y in Metric.ball a R, ‖weakDifferential hu y w‖ ^ 2) ≤
    2 * ‖w‖ ^ 2 * (∫ y in Metric.ball a R, weakTangentialEnergyDensity hu P y) +
      2 * ‖Pᗮ.starProjection w‖ ^ 2 * (∫ y in Metric.ball a R,
        weakEnergyDensity hu y) at hh
  have hsq : ‖w‖ ^ 2 ≤ L ^ 2 :=
    (sq_le_sq₀ (norm_nonneg w) ((norm_nonneg w).trans hw)).mpr hw
  have ht' := mul_le_mul_of_nonneg_right hsq ht
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg ‖Pᗮ.starProjection w‖)
  nlinarith only [hh, ht', he']

/-- The lower anchored estimate at every admissible radius at least τ. The
normal projection is exactly the distance to the affine plane a+P. -/
theorem IsDomainStationary.regularizedDirichletEnergy_lower_near_plane_of_anchor
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (a x : E) (P : Submodule ℝ E) {τ r M ξ Λ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hx : ‖x - a‖ < 4)
    (h16 : Metric.ball a 16 ⊆ Ω) (hτr : τ ≤ r) (hrball : Metric.ball x r ⊆ Ω)
    (hΛ : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    (hupper : regularizedDirichletEnergy hu a 16 ≤ M)
    (hanchor : M - ξ ≤ regularizedDirichletEnergy hu a 1) :
    let T := ∫ y in Metric.ball a 8, weakTangentialEnergyDensity hu P y
    let J := Real.sqrt Λ * Real.sqrt (32 * T + 2 * ‖Pᗮ.starProjection (x - a)‖ ^ 2 * Λ)
    M - (τ ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ))) /
        (1 - 16 ^ (-(d : ℝ))) * ξ - 4 * τ ^ (1 - (d : ℝ)) * J ≤
      regularizedDirichletEnergy hu x r := by
  dsimp only
  have h8 : Metric.ball a 8 ⊆ Ω := (Metric.ball_subset_ball (by norm_num)).trans h16
  have hcenter := h.norm_regularizedDirichletEnergy_sub_center_le_local
    hΩ.measurableSet a (x - a) hτ h8
    (by linarith only [hx, hτ1])
  rw [show a + (x - a) = x by abel] at hcenter
  have hE := (integral_energy_ball_le_total hu h8).trans hΛ
  have hI := local_directional_bound hu a P (x - a) h8 hx.le hΛ
  norm_num only [show 2 * (4 : ℝ) ^ 2 = 32 by norm_num] at hI
  have hscale := sqrt_scaled_product (Real.rpow_nonneg hτ.le (2 - (d : ℝ))) hE hI
  have hpow : τ ^ (2 - (d : ℝ)) / τ = τ ^ (1 - (d : ℝ)) := by
    calc
      _ = τ ^ (2 - (d : ℝ)) / τ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = τ ^ ((2 - (d : ℝ)) - 1) := (Real.rpow_sub hτ _ _).symm
      _ = _ := by congr 1; ring
  have hcomp : ‖regularizedDirichletEnergy hu x τ - regularizedDirichletEnergy hu a τ‖ ≤
      4 * τ ^ (1 - (d : ℝ)) * (Real.sqrt Λ * Real.sqrt
        (32 * (∫ y in Metric.ball a 8, weakTangentialEnergyDensity hu P y) +
          2 * ‖Pᗮ.starProjection (x - a)‖ ^ 2 * Λ)) := by
    apply hcenter.trans
    calc
      _ = (4 / τ) * (Real.sqrt (τ ^ (2 - (d : ℝ)) *
          ∫ y in Metric.ball a 8, weakEnergyDensity hu y) *
        Real.sqrt (τ ^ (2 - (d : ℝ)) *
          ∫ y in Metric.ball a 8, ‖weakDifferential hu y (x - a)‖ ^ 2)) := by ring
      _ ≤ (4 / τ) * (τ ^ (2 - (d : ℝ)) * (Real.sqrt Λ * Real.sqrt
          (32 * (∫ y in Metric.ball a 8, weakTangentialEnergyDensity hu P y) +
            2 * ‖Pᗮ.starProjection (x - a)‖ ^ 2 * Λ))) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by rw [← hpow]; ring
  have hbase := h.regularizedDirichletEnergy_lower_of_anchor hd hΩ.measurableSet hΩb
    a hτ hτ1 (by norm_num : (1 : ℝ) < 16) h16 hupper hanchor
  simp only [Real.one_rpow] at hbase
  have hmono := h.monotoneOn_regularizedDirichletEnergy hΩ.measurableSet hΩb x hrball
    ⟨hτ, hτr⟩ ⟨hτ.trans_le hτr, le_rfl⟩ hτr
  have hlo := (abs_le.mp (show |regularizedDirichletEnergy hu x τ -
      regularizedDirichletEnergy hu a τ| ≤ _ from hcomp)).1
  linarith only [hbase, hlo, hmono]

private theorem contraction_coefficient (d : ℕ) :
    4 * (8 : ℝ) ^ (1 - (d : ℝ)) * (1 / 8 : ℝ) ^ (-(d : ℝ)) * (1 - 1 / 8) = 28 := by
  have hq : (1 / 8 : ℝ) ^ (-(d : ℝ)) = (8 : ℝ) ^ (d : ℝ) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have hp : (8 : ℝ) ^ (1 - (d : ℝ)) * (8 : ℝ) ^ (d : ℝ) = 8 := by
    rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
  rw [hq]
  calc
    _ = 4 * ((8 : ℝ) ^ (1 - (d : ℝ)) * (8 : ℝ) ^ (d : ℝ)) * (7 / 8) := by ring
    _ = 28 := by rw [hp]; norm_num

/-- The actual anchor supplies an upper bound at shifted centers. In particular
this does not postulate the generally false exact inequality θ₈(x)≤M. -/
theorem IsDomainStationary.regularizedDirichletEnergy_upper_near_plane_of_anchor
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (a x : E) (P : Submodule ℝ E) {M ξ Λ : ℝ}
    (hx : ‖x - a‖ < 4) (h16 : Metric.ball a 16 ⊆ Ω)
    (hΛ : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    (hupper : regularizedDirichletEnergy hu a 16 ≤ M)
    (hanchor : M - ξ ≤ regularizedDirichletEnergy hu a 1) :
    let T := ∫ y in Metric.ball a 8, weakTangentialEnergyDensity hu P y
    let J := Real.sqrt Λ * Real.sqrt (32 * T + 2 * ‖Pᗮ.starProjection (x - a)‖ ^ 2 * Λ)
    let K := ((d : ℝ) / 4) / ((14 : ℝ) ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ)))
    regularizedDirichletEnergy hu x 8 ≤ M + 28 * Real.sqrt Λ * Real.sqrt (K * ξ) + J / 2 := by
  dsimp only
  let Q := 32 * (∫ y in Metric.ball a 8, weakTangentialEnergyDensity hu P y) +
    2 * ‖Pᗮ.starProjection (x - a)‖ ^ 2 * Λ
  let K := ((d : ℝ) / 4) / ((14 : ℝ) ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ)))
  let b := a + (1 / 8 : ℝ) • (x - a)
  have h8 : Metric.ball a 8 ⊆ Ω := (Metric.ball_subset_ball (by norm_num)).trans h16
  have h14 : Metric.ball a 14 ⊆ Ω := (Metric.ball_subset_ball (by norm_num)).trans h16
  have hE8 := (integral_energy_ball_le_total hu h8).trans hΛ
  have hE14 := (integral_energy_ball_le_total hu h14).trans hΛ
  have hI8 : (∫ y in Metric.ball a 8, ‖weakDifferential hu y (x - a)‖ ^ 2) ≤ Q := by
    simpa only [show 2 * (4 : ℝ) ^ 2 = 32 by norm_num] using
      local_directional_bound hu a P (x - a) h8 hx.le hΛ
  have hI14 : (∫ y in Metric.ball a 14,
      ‖weakDifferential hu y (y - a)‖ ^ 2) ≤ K * ξ :=
    h.radial_energy_le_of_anchor hd hΩ.measurableSet hΩb a (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 14) (by norm_num : (14 : ℝ) < 16) h16 hupper hanchor
  have heighth : ‖(1 / 8 : ℝ) • (x - a)‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    linarith only [hx]
  have hmove := h.norm_regularizedDirichletEnergy_sub_center_le_local hΩ.measurableSet a
    ((1 / 8 : ℝ) • (x - a)) (by norm_num : (0 : ℝ) < 1) h8
    (by linarith only [heighth])
  have hIeighth : (∫ y in Metric.ball a 8,
      ‖weakDifferential hu y ((1 / 8 : ℝ) • (x - a))‖ ^ 2) ≤ Q / 64 := by
    have heq : (∫ y in Metric.ball a 8,
        ‖weakDifferential hu y ((1 / 8 : ℝ) • (x - a))‖ ^ 2) =
        (1 / 64 : ℝ) * ∫ y in Metric.ball a 8,
          ‖weakDifferential hu y (x - a)‖ ^ 2 := by
      have hp (y : E) : ‖weakDifferential hu y ((1 / 8 : ℝ) • (x - a))‖ ^ 2 =
          (1 / 64 : ℝ) * ‖weakDifferential hu y (x - a)‖ ^ 2 := by
        rw [map_smul, norm_smul, mul_pow]
        norm_num
      simp_rw [hp]
      rw [integral_const_mul]
    rw [heq]
    nlinarith only [hI8]
  have hmove' : ‖regularizedDirichletEnergy hu b 1 - regularizedDirichletEnergy hu a 1‖ ≤
      Real.sqrt Λ * Real.sqrt Q / 2 := by
    simp only [Real.one_rpow, one_mul, div_one] at hmove
    apply hmove.trans
    calc
      _ ≤ 4 * Real.sqrt Λ * Real.sqrt (Q / 64) := by gcongr
      _ = _ := by rw [Real.sqrt_div' Q (by norm_num : (0 : ℝ) ≤ 64)]; norm_num; ring
  let hv := fun j => MemW1pWitness.restrict Metric.isOpen_ball h14 (hu j)
  have hs : IsDomainStationary hv := h.restrict hΩ.measurableSet Metric.isOpen_ball h14
  have hwindow : Metric.closedBall a (‖x - a‖ + 8) ⊆ Metric.ball a 14 :=
    Metric.closedBall_subset_ball (by linarith only [hx])
  have hbig : Metric.ball x 8 ⊆ Metric.ball a 14 := by
    apply Metric.ball_subset_ball'
    rw [dist_eq_norm]
    linarith only [hx]
  have hsmall : Metric.ball b 1 ⊆ Metric.ball a 14 := by
    apply Metric.ball_subset_ball'
    change 1 + dist (a + (1 / 8 : ℝ) • (x - a)) a ≤ 14
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith only [heighth]
  have hcontract := hs.norm_regularizedDirichletEnergy_sub_contract_center_le
    Metric.isOpen_ball Metric.isBounded_ball a x (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1) hwindow
  rw [show (1 / 8 : ℝ) * 8 = 1 by norm_num] at hcontract
  rw [regularizedDirichletEnergy_restrict hΩ.measurableSet Metric.isOpen_ball h14 hu x
      (by norm_num) hbig,
    regularizedDirichletEnergy_restrict hΩ.measurableSet Metric.isOpen_ball h14 hu b
      (by norm_num) hsmall] at hcontract
  have hcontract' : ‖regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu b 1‖ ≤
      28 * Real.sqrt Λ * Real.sqrt (K * ξ) := by
    apply hcontract.trans
    change 4 * (8 : ℝ) ^ (1 - (d : ℝ)) * (1 / 8 : ℝ) ^ (-(d : ℝ)) *
      Real.sqrt (∫ y in Metric.ball a 14, weakEnergyDensity hu y) *
        Real.sqrt (∫ y in Metric.ball a 14, ‖weakDifferential hu y (y - a)‖ ^ 2) *
          (1 - 1 / 8) ≤ _
    calc
      _ ≤ 4 * (8 : ℝ) ^ (1 - (d : ℝ)) * (1 / 8 : ℝ) ^ (-(d : ℝ)) *
          Real.sqrt Λ * Real.sqrt (K * ξ) * (1 - 1 / 8) := by gcongr
      _ = (4 * (8 : ℝ) ^ (1 - (d : ℝ)) * (1 / 8 : ℝ) ^ (-(d : ℝ)) *
          (1 - 1 / 8)) * Real.sqrt Λ * Real.sqrt (K * ξ) := by ring
      _ = _ := by rw [contraction_coefficient]
  have hbase : regularizedDirichletEnergy hu a 1 ≤ M :=
    (h.monotoneOn_regularizedDirichletEnergy hΩ.measurableSet hΩb a h16
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)).trans hupper
  have hmoveup := (le_abs_self (regularizedDirichletEnergy hu b 1 -
    regularizedDirichletEnergy hu a 1)).trans hmove'
  have hcontractup := (le_abs_self (regularizedDirichletEnergy hu x 8 -
    regularizedDirichletEnergy hu b 1)).trans hcontract'
  change regularizedDirichletEnergy hu x 8 ≤ M + 28 * Real.sqrt Λ * Real.sqrt (K * ξ) +
    Real.sqrt Λ * Real.sqrt Q / 2
  linarith only [hbase, hmoveup, hcontractup]

/-- Anchored pinching on the shifted ball, with the full normal residual and the
radial error supplied by the actual anchor. This applies also with τ replaced
by τ/100; there is no assertion at the totalized radius zero. -/
theorem IsDomainStationary.regularizedDirichletEnergy_pinching_near_plane_of_anchor
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (a x : E) (P : Submodule ℝ E) {τ M ξ Λ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hx : ‖x - a‖ < 4)
    (h16 : Metric.ball a 16 ⊆ Ω)
    (hΛ : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ)
    (hupper : regularizedDirichletEnergy hu a 16 ≤ M)
    (hanchor : M - ξ ≤ regularizedDirichletEnergy hu a 1) :
    let T := ∫ y in Metric.ball a 8, weakTangentialEnergyDensity hu P y
    let J := Real.sqrt Λ * Real.sqrt (32 * T + 2 * ‖Pᗮ.starProjection (x - a)‖ ^ 2 * Λ)
    let Kτ := (τ ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ))) / (1 - 16 ^ (-(d : ℝ)))
    let Krad := ((d : ℝ) / 4) / ((14 : ℝ) ^ (-(d : ℝ)) - 16 ^ (-(d : ℝ)))
    0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x τ ∧
      regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x τ ≤
        Kτ * ξ + 28 * Real.sqrt Λ * Real.sqrt (Krad * ξ) +
          (1 / 2 + 4 * τ ^ (1 - (d : ℝ))) * J := by
  dsimp only
  have hball8 : Metric.ball x 8 ⊆ Ω := by
    apply (Metric.ball_subset_ball' (y := a) ?_).trans h16
    rw [dist_eq_norm]
    linarith only [hx]
  have hballτ : Metric.ball x τ ⊆ Ω :=
    (Metric.ball_subset_ball (hτ1.trans (by norm_num : (1 : ℝ) ≤ 8))).trans hball8
  have hlo := h.regularizedDirichletEnergy_lower_near_plane_of_anchor
    hd hΩ hΩb a x P hτ hτ1 hx h16 le_rfl hballτ hΛ hupper hanchor
  have hhi := h.regularizedDirichletEnergy_upper_near_plane_of_anchor
    hd hΩ hΩb a x P hx h16 hΛ hupper hanchor
  dsimp only at hlo hhi
  constructor
  · exact sub_nonneg.mpr (h.monotoneOn_regularizedDirichletEnergy hΩ.measurableSet hΩb x hball8
      ⟨hτ, hτ1.trans (by norm_num)⟩ ⟨by norm_num, le_rfl⟩ (hτ1.trans (by norm_num)))
  · nlinarith only [hlo, hhi]

/-- Actual energy transport from a concentric reference radius to a nearby
center. The normal residual is retained, and every translation support lies
in the stated outer ball. This is useful when all radii shrink together. -/
theorem IsDomainStationary.regularizedDirichletEnergy_lower_near_plane_of_symmetry
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (z x : E) (P : Submodule ℝ E) {s r R δ : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (hrR : r ≤ R)
    (hball : Metric.ball z R ⊆ Ω) (hmargin : ‖x - z‖ + 2 * s ≤ R)
    (hscore : weakSymmetryEnergy hu P z R ≤ δ) :
    let E₀ := ∫ y in Metric.ball z R, weakEnergyDensity hu y
    let T := ∫ y in Metric.ball z R, weakTangentialEnergyDensity hu P y
    let J := Real.sqrt E₀ * Real.sqrt
      (2 * ‖x - z‖ ^ 2 * T + 2 * ‖Pᗮ.starProjection (x - z)‖ ^ 2 * E₀)
    regularizedDirichletEnergy hu z r -
        (8 * volume.real (Metric.ball (0 : E) 1) / (d : ℝ)) *
          ((R / s) ^ d - 1) * δ - 4 * s ^ (1 - (d : ℝ)) * J ≤
      regularizedDirichletEnergy hu x s := by
  dsimp only
  have hmove := h.norm_regularizedDirichletEnergy_sub_center_le_local hΩ z (x - z) hs hball hmargin
  rw [show z + (x - z) = x by abel] at hmove
  let hv := fun j => MemW1pWitness.restrict Metric.isOpen_ball hball (hu j)
  have hI := integral_weakDifferential_apply_sq_le_tangential_add_normal hv P (x - z)
  change (∫ y in Metric.ball z R, ‖weakDifferential hu y (x - z)‖ ^ 2) ≤
    2 * ‖x - z‖ ^ 2 * (∫ y in Metric.ball z R, weakTangentialEnergyDensity hu P y) +
      2 * ‖Pᗮ.starProjection (x - z)‖ ^ 2 *
        (∫ y in Metric.ball z R, weakEnergyDensity hu y) at hI
  have hscale := sqrt_scaled_product (Real.rpow_nonneg hs.le (2 - (d : ℝ)))
    (le_refl (∫ y in Metric.ball z R, weakEnergyDensity hu y)) hI
  have hpow : s ^ (2 - (d : ℝ)) / s = s ^ (1 - (d : ℝ)) := by
    calc
      _ = s ^ (2 - (d : ℝ)) / s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ ((2 - (d : ℝ)) - 1) := (Real.rpow_sub hs _ _).symm
      _ = _ := by congr 1; ring
  have hcomp : ‖regularizedDirichletEnergy hu x s - regularizedDirichletEnergy hu z s‖ ≤
      4 * s ^ (1 - (d : ℝ)) * (Real.sqrt
        (∫ y in Metric.ball z R, weakEnergyDensity hu y) * Real.sqrt
          (2 * ‖x - z‖ ^ 2 * (∫ y in Metric.ball z R, weakTangentialEnergyDensity hu P y) +
            2 * ‖Pᗮ.starProjection (x - z)‖ ^ 2 *
              (∫ y in Metric.ball z R, weakEnergyDensity hu y))) := by
    apply hmove.trans
    calc
      _ = (4 / s) * (Real.sqrt (s ^ (2 - (d : ℝ)) *
          ∫ y in Metric.ball z R, weakEnergyDensity hu y) *
        Real.sqrt (s ^ (2 - (d : ℝ)) *
          ∫ y in Metric.ball z R, ‖weakDifferential hu y (x - z)‖ ^ 2)) := by ring
      _ ≤ (4 / s) * (s ^ (2 - (d : ℝ)) * (Real.sqrt
          (∫ y in Metric.ball z R, weakEnergyDensity hu y) * Real.sqrt
            (2 * ‖x - z‖ ^ 2 * (∫ y in Metric.ball z R, weakTangentialEnergyDensity hu P y) +
              2 * ‖Pᗮ.starProjection (x - z)‖ ^ 2 *
                (∫ y in Metric.ball z R, weakEnergyDensity hu y)))) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by rw [← hpow]; ring
  have hdrop := h.regularizedDirichletEnergy_sub_le_symmetry
    hd hΩ hΩb P z hs (hsr.trans hrR) hball hscore
  have hmono := h.monotoneOn_regularizedDirichletEnergy hΩ hΩb z hball
    ⟨hs.trans_le hsr, hrR⟩ ⟨(hs.trans_le hsr).trans_le hrR, le_rfl⟩ hrR
  have hlo := (abs_le.mp (show |regularizedDirichletEnergy hu x s -
      regularizedDirichletEnergy hu z s| ≤ _ from hcomp)).1
  linarith only [hdrop, hmono, hlo]

private theorem fine_sqrt_product_le
    {p q e t a b δ Λ α : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (he0 : 0 ≤ e) (ht0 : 0 ≤ t) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ) (hα : 0 ≤ α)
    (ha : a ≤ q) (hb : b ≤ α * q) (he : e ≤ p * Λ) (ht : t ≤ p * δ) :
    Real.sqrt e * Real.sqrt (2 * a ^ 2 * t + 2 * b ^ 2 * e) ≤
      2 * q * p * Real.sqrt Λ * Real.sqrt (δ + α ^ 2 * Λ) := by
  have hs : 0 ≤ δ + α ^ 2 * Λ := add_nonneg hδ (mul_nonneg (sq_nonneg α) hΛ)
  have hQ : 0 ≤ 2 * a ^ 2 * t + 2 * b ^ 2 * e := by positivity
  have ha2 := (sq_le_sq₀ ha0 hq.le).mpr ha
  have hb2 := (sq_le_sq₀ hb0 (mul_nonneg hα hq.le)).mpr hb
  have hat := mul_le_mul ha2 ht ht0 (sq_nonneg q)
  have hbe := mul_le_mul hb2 he he0 (sq_nonneg (α * q))
  have hQbound : 2 * a ^ 2 * t + 2 * b ^ 2 * e ≤
      2 * q ^ 2 * p * (δ + α ^ 2 * Λ) := by
    nlinarith only [hat, hbe]
  have hproduct := mul_le_mul he hQbound hQ (mul_nonneg hp hΛ)
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by positivity : 0 ≤ 2 * q * p * Real.sqrt Λ * Real.sqrt (δ + α ^ 2 * Λ))).mp
  rw [mul_pow, Real.sq_sqrt he0, Real.sq_sqrt hQ]
  have hright : (2 * q * p * Real.sqrt Λ * Real.sqrt (δ + α ^ 2 * Λ)) ^ 2 =
      4 * q ^ 2 * p ^ 2 * Λ * (δ + α ^ 2 * Λ) := by
    simp only [mul_pow, Real.sq_sqrt hΛ, Real.sq_sqrt hs]
    ring
  rw [hright]
  have hnonneg := mul_nonneg (sq_nonneg q)
    (mul_nonneg (sq_nonneg p) (mul_nonneg hΛ hs))
  nlinarith only [hproduct, hnonneg]

private theorem fine_scale_coefficients
    (hd : 0 < d) {H c q ω : ℝ} (hH : 1 ≤ H) (hc : 0 < c)
    (hcq : c ≤ q) (hqc : q ≤ 3 * c / 2) (hω : 0 ≤ ω) :
    (8 * ω / (d : ℝ)) * (((H * q) / (c / 100)) ^ d - 1) ≤
        16 * ω * (150 * H) ^ d ∧
      8 * (c / 100) ^ (1 - (d : ℝ)) * q *
          (((H * q) ^ d * ω) / (H * q) ^ 2) ≤ 16 * ω * (150 * H) ^ d := by
  let s := c / 100
  let R := H * q
  have hq : 0 < q := hc.trans_le hcq
  have hs : 0 < s := div_pos hc (by norm_num)
  have hH0 : 0 ≤ H := (by norm_num : (0 : ℝ) ≤ 1).trans hH
  have hqR : q ≤ R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hH hq.le
  have hR : 0 < R := hq.trans_le hqR
  have hsq : s ≤ q := by dsimp only [s]; linarith only [hcq, hc]
  have hratio : R / s ≤ 150 * H := by
    apply (div_le_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_left hqc hH0
    dsimp only [R, s]
    nlinarith only [hh]
  have hratio0 : 0 ≤ R / s := div_nonneg hR.le hs.le
  have hpow := pow_le_pow_left₀ hratio0 hratio d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hbase : 0 ≤ 8 * ω := mul_nonneg (by norm_num) hω
  have hbig : 0 ≤ ω * (150 * H) ^ d := by positivity
  constructor
  · change (8 * ω / (d : ℝ)) * ((R / s) ^ d - 1) ≤ _
    calc
      _ ≤ (8 * ω / (d : ℝ)) * (R / s) ^ d :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (div_nonneg hbase hd0.le)
      _ ≤ (8 * ω) * (150 * H) ^ d :=
        mul_le_mul (div_le_self hbase hd1) hpow (pow_nonneg hratio0 _) hbase
      _ ≤ _ := by nlinarith only [hbig]
  · have hprod : s * q ≤ R ^ 2 := by
      simpa only [pow_two] using mul_le_mul (hsq.trans hqR) hqR hq.le hR.le
    have hfrac : s * q / R ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hR)).mpr hprod
    have hidentity : s ^ (1 - (d : ℝ)) * q * (R ^ d * ω / R ^ 2) =
        ω * (R / s) ^ d * (s * q / R ^ 2) := by
      rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_natCast, div_pow R s d]
      ring
    have hcoef : s ^ (1 - (d : ℝ)) * q * (R ^ d * ω / R ^ 2) ≤
        ω * (150 * H) ^ d := by
      rw [hidentity]
      calc
        _ ≤ ω * (R / s) ^ d := mul_le_of_le_one_right
          (mul_nonneg hω (pow_nonneg hratio0 _)) hfrac
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hω
    change 8 * s ^ (1 - (d : ℝ)) * q * (R ^ d * ω / R ^ 2) ≤ _
    nlinarith only [hcoef, hbig]

/-- Nearby radii and an actual affine-offset bound give a scale-uniform energy
loss. The local-energy input is the scaled Haar average, not an unscaled total
integral. All sign assumptions on the score, energy and offset tolerances follow
from the actual hypotheses. The parameter c is auxiliary and strictly positive;
no identification with a stopping cutoff is made by this theorem. -/
theorem IsDomainStationary.regularizedDirichletEnergy_lower_near_plane_uniform
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (z x : E) (P : Submodule ℝ E) {H c q δ Λ α : ℝ}
    (hH : 1 ≤ H) (hc : 0 < c) (hcq : c ≤ q) (hqc : q ≤ 3 * c / 2)
    (hball : ball z (H * q) ⊆ Ω) (hdist : dist x z ≤ q / 2)
    (hoff : infDist x (AffineSubspace.mk' z P : Set E) ≤ α * q)
    (hscore : weakSymmetryEnergy hu P z (H * q) ≤ δ)
    (henergy : (H * q) ^ 2 * (⨍ y in ball z (H * q), weakEnergyDensity hu y) ≤ Λ) :
    regularizedDirichletEnergy hu z q -
        (16 * volume.real (ball (0 : E) 1) * (150 * H) ^ d) *
          (δ + Real.sqrt Λ * Real.sqrt (δ + α ^ 2 * Λ)) ≤
      regularizedDirichletEnergy hu x (c / 100) := by
  let s := c / 100
  let R := H * q
  let ω := volume.real (ball (0 : E) 1)
  let V := volume.real (ball z R)
  let p := V / R ^ 2
  let e := ∫ y in ball z R, weakEnergyDensity hu y
  let t := ∫ y in ball z R, weakTangentialEnergyDensity hu P y
  let S := δ + α ^ 2 * Λ
  let C := 16 * ω * (150 * H) ^ d
  have hq : 0 < q := hc.trans_le hcq
  have hs : 0 < s := div_pos hc (by norm_num)
  have hqR : q ≤ R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hH hq.le
  have hR : 0 < R := hq.trans_le hqR
  have hsq : s ≤ q := by dsimp only [s]; linarith only [hcq, hc]
  have hdist' : ‖x - z‖ ≤ q / 2 := by simpa only [dist_eq_norm] using hdist
  have hmargin : ‖x - z‖ + 2 * s ≤ R := by
    dsimp only [s]
    linarith only [hdist', hcq, hqR, hq]
  have hnormal : ‖Pᗮ.starProjection (x - z)‖ ≤ α * q := by
    simpa only [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal] using hoff
  have hα : 0 ≤ α := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hnormal) hq
  have hδ : 0 ≤ δ := (weakSymmetryEnergy_nonneg hu P z R).trans hscore
  have hΛ : 0 ≤ Λ := (mul_nonneg (sq_nonneg R)
    (average_nonneg (weakEnergyDensity_nonneg hu))).trans henergy
  have he0 : 0 ≤ e := integral_nonneg (weakEnergyDensity_nonneg hu)
  have ht0 : 0 ≤ t := integral_nonneg (weakTangentialEnergyDensity_nonneg hu P)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume z hR).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hp : 0 ≤ p := div_nonneg hV.le (sq_nonneg R)
  have hω : 0 ≤ ω := ENNReal.toReal_nonneg
  have hvol : V = R ^ d * ω := by
    simp only [V, ω, measureReal_def, Measure.addHaar_ball_of_pos volume z hR,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
  have he : e ≤ p * Λ := by
    have henergy' : R ^ 2 * (V⁻¹ * e) ≤ Λ := by
      simpa only [R, V, e, setAverage_eq, smul_eq_mul] using henergy
    calc
      e = p * (R ^ 2 * (V⁻¹ * e)) := by
        dsimp only [p]
        field_simp [hR.ne', hV.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy' hp
  have ht : t ≤ p * δ := by
    have ht' := integral_weakTangentialEnergyDensity_le_weakSymmetryEnergy hu P z hR hball
    exact ht'.trans (mul_le_mul_of_nonneg_left hscore hp)
  have hJ := fine_sqrt_product_le hp hq he0 ht0 (norm_nonneg _) (norm_nonneg _)
    hδ hΛ hα (hdist'.trans (by linarith only [hq])) hnormal he ht
  have hcoef := fine_scale_coefficients hd hH hc hcq hqc hω
  have hdrop : (8 * ω / (d : ℝ)) * ((R / s) ^ d - 1) * δ ≤ C * δ :=
    mul_le_mul_of_nonneg_right hcoef.1 hδ
  have hmove : 4 * s ^ (1 - (d : ℝ)) *
      (Real.sqrt e * Real.sqrt (2 * ‖x - z‖ ^ 2 * t +
        2 * ‖Pᗮ.starProjection (x - z)‖ ^ 2 * e)) ≤
      C * (Real.sqrt Λ * Real.sqrt S) := by
    calc
      _ ≤ (4 * s ^ (1 - (d : ℝ))) *
          (2 * q * p * Real.sqrt Λ * Real.sqrt S) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = (8 * s ^ (1 - (d : ℝ)) * q * (R ^ d * ω / R ^ 2)) *
          (Real.sqrt Λ * Real.sqrt S) := by
        dsimp only [p]
        rw [hvol]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef.2
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hraw := h.regularizedDirichletEnergy_lower_near_plane_of_symmetry
    hd hΩ hΩb z x P hs hsq hqR hball hmargin hscore
  dsimp only at hraw
  change regularizedDirichletEnergy hu z q - C *
    (δ + Real.sqrt Λ * Real.sqrt S) ≤ regularizedDirichletEnergy hu x s
  change regularizedDirichletEnergy hu z q -
      (8 * ω / (d : ℝ)) * ((R / s) ^ d - 1) * δ -
      4 * s ^ (1 - (d : ℝ)) * (Real.sqrt e * Real.sqrt
        (2 * ‖x - z‖ ^ 2 * t + 2 * ‖Pᗮ.starProjection (x - z)‖ ^ 2 * e)) ≤
    regularizedDirichletEnergy hu x s at hraw
  nlinarith only [hraw, hdrop, hmove]


end DeGiorgi
