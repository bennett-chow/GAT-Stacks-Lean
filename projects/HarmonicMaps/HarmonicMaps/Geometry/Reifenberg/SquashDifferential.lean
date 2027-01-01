/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Squash
import HarmonicMaps.Geometry.Reifenberg.ExtendedProjection
import HarmonicMaps.Analysis.InnerProductSpace.WeightedProjectionImage
import HarmonicMaps.Analysis.InnerProductSpace.WeightedProjectionImageNormal

/-!
# Horizontal and normal derivatives of the actual stopped transition

Only the closed supports active at the evaluation point enter the plane
comparisons. Translating to a point of the actual reference plane gives affine
residuals normal to the compared planes. The estimates retain the local
coherence error and hold without a full-coverage assumption.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Split derivative bounds for the actual stopped transition, in coordinates
translated to a point of its actual reference plane. The horizontal bound is
quadratic when the plane gap and input normal height/slope have the same order;
the normal bound remains valid in the partial-coverage region. -/
theorem squash_fderiv_projection_bounds
    (hδ : (δ : ℝ) ≤ 1 / 16) (n : ℕ) {x : E} (hx : x ∈ ball (0 : E) 1)
    (hcx : c x ≤ 2 * (1 / 1000 : ℝ) ^ n) :
    let r := 2 * (1 / 1000 : ℝ) ^ n
    let A := extendedPlane c L (partitionScale d.cutoff n) x r
    let γ := 32 * (coherenceError (ball 0 1) c L x (2 * r) ((10 : ℝ) ^ 7)).toReal
    let D := 1000 * (M₁ : ℝ)
    ∀ (q : A) (z : E) (ε : ℝ), 0 ≤ ε →
      (q : E) ∈ ball x r → z ∈ ball x r →
      ‖A.direction.starProjection (z - q)‖ ≤ r →
      ‖(z - q) - A.direction.starProjection (z - q)‖ ≤ ε * r →
      ∀ (v ν : E), v ∈ A.direction → ν ∈ A.directionᗮ → ‖ν‖ ≤ ε * ‖v‖ →
      ‖A.direction.starProjection (fderiv ℝ (d.squash hF n) z (v + ν)) - v‖ ≤
          (γ ^ 2 + γ * ε + D * (1 + ε) * (2 * γ ^ 2 + γ * ε)) * ‖v‖ ∧
        ‖A.directionᗮ.starProjection (fderiv ℝ (d.squash hF n) z (v + ν))‖ ≤
          (ε + γ + γ ^ 2 * ε + D * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)) * ‖v‖ := by
  classical
  let r := 2 * (1 / 1000 : ℝ) ^ n
  let A := extendedPlane c L (partitionScale d.cutoff n) x r
  let γ := 32 * (coherenceError (ball 0 1) c L x (2 * r) ((10 : ℝ) ^ 7)).toReal
  let D := 1000 * (M₁ : ℝ)
  dsimp only
  intro q z ε hε hq hz hzh hzn v ν hv hν hνn
  let : Nonempty A := ⟨q⟩
  have hr : 0 < r := by dsimp [r]; positivity
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hσr : partitionScale d.cutoff n x ≤ r := by
    rw [d.scale_eq_of_cutoff_eq_one n (d.cutoff_core n x hx hcx).eq_of_nhds]
  have hσa (i : ↥(d.centers n)) : partitionScale d.cutoff n i ≤ r := by
    rw [d.scale_eq_of_cutoff_eq_one n (d.center_core n i.property)]
  let Q (i : ↥(d.centers n)) := extendedPlane c L (partitionScale d.cutoff n) i r
  let : ∀ i, Nonempty (Q i) := fun i =>
    hF.extendedPlane_nonempty (d.original_center hF n) hr (hσa i)
  let φ (i : ↥(d.centers n)) := d.weight n i
  let J := {i : ↥(d.centers n) // z ∈ tsupport (φ i)}
  let w := z - (q : E)
  let ψ (i : ↥(d.centers n)) (y : E) := φ i ((q : E) + y)
  let β (i : ↥(d.centers n)) := (orthogonalProjection (Q i) (q : E) : E) - q
  have hqw : (q : E) + w = z := by dsimp only [w]; abel
  have hβ (i : J) : β i ∈ (Q i).directionᗮ :=
    orthogonalProjection_vsub_mem_direction_orthogonal (Q i) (q : E)
  have hcomp (i : J) : ‖β i‖ ≤ γ * r ∧
      ‖A.direction.starProjection - (Q i).direction.starProjection‖ ≤ γ := by
    have hix : (i : E) ∈ ball x (10000 * r) := by
      have hs : dist z (i : E) ≤ 4 * (r / 1000) :=
        d.weight_support n i i.val.property i.property
      have ht := dist_triangle (i : E) z x
      rw [dist_comm (i : E) z] at ht
      change dist (i : E) x < 10000 * r
      have hzx : dist z x < r := hz
      linarith
    have hc := hF.extendedProjection_bounds hδ (d.original_center hF n) hx hr hσr
      (A := 10000) (by norm_num) (by norm_num) hix (hσa i)
      (by linarith : r / 10000 < r) (by linarith : r < 10000 * r) hq
    dsimp only at hc
    have hpq : (orthogonalProjection A (q : E) : E) = q :=
      orthogonalProjection_eq_self_iff.mpr q.property
    constructor
    · simpa only [Q, β, A, hpq, γ,
        show (1000 : ℝ) * 10000 = (10 : ℝ) ^ 7 by norm_num] using hc.1
    · simpa only [Q, A, γ, norm_sub_rev,
        show (1000 : ℝ) * 10000 = (10 : ℝ) ^ 7 by norm_num] using hc.2
  have hψD (i : ↥(d.centers n)) : fderiv ℝ (ψ i) w = fderiv ℝ (φ i) z := by
    dsimp only [ψ]
    rw [fderiv_comp_add_left, hqw]
  have hψvalue (i : ↥(d.centers n)) : ψ i w = φ i z := by simp only [ψ, hqw]
  have hψdiff (i : J) : DifferentiableAt ℝ (ψ i) w := by
    apply (differentiableAt_comp_add_left (q : E)).mpr
    exact ((d.weight_smooth n i i.val.property).differentiable (by norm_num)).differentiableAt
  have hsumJ : (∑ i : J, ψ i w) = d.cutoff n z := by
    simp_rw [hψvalue]
    have he : (∑ i : J, φ i z) = ∑ i : ↥(d.centers n), φ i z := by
      symm
      exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
        (fun i => φ i z) (fun i : J => φ i z) (fun _ _ => rfl)
        (fun i hi => image_eq_zero_of_notMem_tsupport hi)
    rw [he]
    exact (Finset.sum_coe_sort (d.centers n) (fun i => d.weight n i z)).trans
      (d.sum_weight n z)
  have hsum : (∑ i : J, |ψ i w|) ≤ 1 := by
    have hnonneg (i : J) : 0 ≤ ψ i w := d.weight_nonneg n i i.val.property _
    simp_rw [abs_of_nonneg (hnonneg _)]
    rw [hsumJ]
    exact (d.cutoff_range n z).2
  have hcut : r * ∑ i : J, ‖fderiv ℝ (ψ i) w‖ ≤ D := by
    simp_rw [hψD]
    have he : (∑ i : J, ‖fderiv ℝ (φ i) z‖) =
        ∑ i : ↥(d.centers n), ‖fderiv ℝ (φ i) z‖ := by
      symm
      exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
        (fun i => ‖fderiv ℝ (φ i) z‖) (fun i : J => ‖fderiv ℝ (φ i) z‖)
        (fun _ _ => rfl)
        (fun i hi => by rw [fderiv_of_notMem_tsupport ℝ hi, norm_zero])
    rw [he, Finset.sum_coe_sort (d.centers n) (fun i => ‖fderiv ℝ (d.weight n i) z‖)]
    have hb := (d.weight_budget n z).1
    change r * _ ≤ 1000 * (M₁ : ℝ)
    dsimp [r]
    linarith
  let τ : E → E := fun y => d.squash hF n ((q : E) + y) - q
  let τJ : E → E := fun y => y + ∑ i : J,
    ψ i y • ((Q i).direction.starProjection y + β i - y)
  have hres (i : ↥(d.centers n)) (y : E) :
      (orthogonalProjection (Q i) ((q : E) + y) : E) - ((q : E) + y) =
        (Q i).direction.starProjection y + β i - y := by
    rw [(Q i).orthogonalProjection_eq_starProjection_add ((q : E) + y)]
    dsimp only [β]
    rw [(Q i).orthogonalProjection_eq_starProjection_add (q : E), map_add]
    abel
  have hτformula (y : E) : τ y = y + ∑ i : ↥(d.centers n),
      ψ i y • ((Q i).direction.starProjection y + β i - y) := by
    change ((q : E) + y + ∑ i : ↥(d.centers n),
      φ i ((q : E) + y) •
        ((orthogonalProjection (Q i) ((q : E) + y) : E) - ((q : E) + y))) - q = _
    simp_rw [hres]
    dsimp only [ψ]
    abel
  have hzeroA : ∀ᶠ y in nhds z, ∀ i, z ∉ tsupport (φ i) → φ i y = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : z ∈ tsupport (φ i)
    · exact Filter.Eventually.of_forall fun _ hnot => False.elim (hnot hi)
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hi] with y hy
      exact fun _ => hy
  have htr : Filter.Tendsto (fun y : E => (q : E) + y) (nhds w) (nhds z) := by
    have hc : Continuous (fun y : E => (q : E) + y) := continuous_const.add continuous_id
    have ht : Filter.Tendsto (fun y : E => (q : E) + y) (nhds w) (nhds ((q : E) + w)) :=
      hc.continuousAt.tendsto
    rwa [hqw] at ht
  have hzero : ∀ᶠ y in nhds w, ∀ i, z ∉ tsupport (φ i) → ψ i y = 0 :=
    htr.eventually hzeroA
  have hτ : τ =ᶠ[nhds w] τJ := by
    filter_upwards [hzero] with y hy
    rw [hτformula]
    congr 1
    exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
      (fun i => ψ i y • ((Q i).direction.starProjection y + β i - y))
      (fun i : J => ψ i y • ((Q i).direction.starProjection y + β i - y))
      (fun _ _ => rfl) (fun i hi => by rw [hy i hi, zero_smul])
  have hτD : fderiv ℝ τ w = fderiv ℝ (d.squash hF n) z := by
    dsimp only [τ]
    rw [fderiv_sub_const, fderiv_comp_add_left, hqw]
  have hD : fderiv ℝ (d.squash hF n) z = fderiv ℝ τJ w :=
    hτD.symm.trans hτ.fderiv_eq
  rw [hD]
  constructor
  · exact A.direction.norm_starProjection_fderiv_weighted_image_sub_le_uniform
      (fun i : J => (Q i).direction) Finset.univ (fun i : J => ψ i) (fun i : J => β i)
      hγ hε (fun i _ => hβ i) (fun i _ => (hcomp i).2) (fun i _ => (hcomp i).1)
      (fun i _ => hψdiff i) hsum hcut hzh hzn hv hν hνn
  · exact A.direction.norm_starProjection_orthogonal_fderiv_weighted_image_le_uniform
      (fun i : J => (Q i).direction) Finset.univ (fun i : J => ψ i) (fun i : J => β i)
      hγ hε (fun i _ => (hcomp i).2) (fun i _ => (hcomp i).1)
      (fun i _ => hψdiff i) (fun i _ => d.weight_nonneg n i i.val.property _)
      (by rw [hsumJ]; exact (d.cutoff_range n z).2) hcut hzh hzn hv hν hνn

end Reifenberg.CutoffData
