/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Coherence
import HarmonicMaps.Geometry.WeightedAffineProjection

/-!
# Local weighted projection bounds from a Reifenberg family

The actual extended planes, including their seed branch, supply all inner
intersections and projection errors. The scale-dependent input is the original
family's error at twice the working radius. Cutoff derivative budgets remain
explicit for application to the finite partitions.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal
noncomputable section
namespace IsReifenbergSubspaceFamily
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
  {k : ℕ} {δ : ℝ≥0} {c σ : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- A finite smooth interpolation of admissible extended projections satisfies
the corrected local value, derivative and Hessian bounds. -/
theorem sum_smul_extendedProjection_bounds
    (hδ : (δ : ℝ) ≤ 1 / 16)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {x z : E} {r A M₁ M₂ : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hr : 0 < r) (hσr : σ x ≤ r)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 10)
    (y : ι → E) (t : ι → ℝ)
    (hy : ∀ i, y i ∈ ball x (A * r))
    (hσt : ∀ i, σ (y i) ≤ t i)
    (htlo : ∀ i, r / A < t i) (hthi : ∀ i, t i < A * r)
    (φ : ι → E → ℝ) (hφ : ∀ i, ContDiff ℝ 2 (φ i))
    (hz : z ∈ ball x r) (hsum : ∀ᶠ w in nhds z, ∑ i, φ i w = 1)
    (hweight : ∑ i, |φ i z| ≤ 1)
    (hcut₁ : r * ∑ i, ‖fderiv ℝ (φ i) z‖ ≤ M₁)
    (hcut₂ : r ^ 2 * ∑ i, ‖fderiv ℝ (fderiv ℝ (φ i)) z‖ ≤ M₂) :
    letI : Nonempty (Reifenberg.extendedPlane c L σ x r) := hF.extendedPlane_nonempty hcenter hr hσr
    letI : ∀ i, Nonempty (Reifenberg.extendedPlane c L σ (y i) (t i)) :=
      fun i => hF.extendedPlane_nonempty hcenter
        ((div_pos hr (by linarith : 0 < A)).trans (htlo i)) (hσt i)
    let π : E → E := fun w => ∑ i, φ i w •
      (orthogonalProjection (Reifenberg.extendedPlane c L σ (y i) (t i)) w : E)
    let e := (Reifenberg.coherenceError (ball 0 1) c L x (2 * r) (1000 * A)).toReal
    ContDiff ℝ 2 π ∧
      ‖π z - (orthogonalProjection (Reifenberg.extendedPlane c L σ x r) z : E)‖ ≤ 32 * e * r ∧
      ‖fderiv ℝ π z - (Reifenberg.extendedPlane c L σ x r).direction.starProjection‖ ≤
        (1 + M₁) * (32 * e) ∧
      r * ‖fderiv ℝ (fderiv ℝ π) z‖ ≤ (2 * M₁ + M₂) * (32 * e) := by
  let P := Reifenberg.extendedPlane c L σ x r
  let Q (i : ι) := Reifenberg.extendedPlane c L σ (y i) (t i)
  let : Nonempty P := hF.extendedPlane_nonempty hcenter hr hσr
  let : ∀ i, Nonempty (Q i) := fun i => hF.extendedPlane_nonempty hcenter
    ((div_pos hr (by linarith : 0 < A)).trans (htlo i)) (hσt i)
  have hcr : c x ≤ 2 * r := by
    have h := hF.cutoff_le_mul_of_admissible_centers hcenter hx
    linarith
  have hbase : 0 < 2 * r := by positivity
  have hAr := mul_le_mul_of_nonneg_right hA hr.le
  let e := Reifenberg.coherenceError (ball 0 1) c L x (2 * r) (1000 * A)
  have he : e ≤ ENNReal.ofReal (4 * (δ : ℝ)) :=
    hF.coherenceError_le (by linarith) hx hbase hcr (by linarith)
      (by norm_num at hAmax ⊢; linarith)
  have hefin : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  let η := e.toNNReal
  have hηcoe : (η : ℝ≥0∞) = e := ENNReal.coe_toNNReal hefin
  have hη : (η : ℝ) ≤ 1 / 4 := by
    change e.toReal ≤ 1 / 4
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * (δ : ℝ))] at h
    linarith
  have hlocal := (Reifenberg.coherenceError_le_iff hbase).mp (le_refl e)
  have hH (i : ι) : hausdorffEDist ((P : Set E) ∩ ball x (A * r))
      ((Q i : Set E) ∩ ball x (A * r)) ≤ ENNReal.ofReal (8 * (η : ℝ) * r) := by
    apply hF.extendedPlane_coherent_of_local_bound hη hcenter hx
      (by simp only [dist_self]; positivity) hr hcr hA le_rfl
    · intro y₁ hy₁ y₂ hy₂ s₁ s₂ hs₁ hs₁' hs₂ hs₂'
      have h := hlocal y₁ hy₁ y₂ hy₂ s₁ s₂ hs₁ hs₁' hs₂ hs₂'
      rwa [← hηcoe, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul η.coe_nonneg] at h
    · exact mem_ball_self (by positivity)
    · exact hy i
    · exact hσr
    · exact (div_lt_self hr (by linarith : 1 < A))
    · nlinarith
    · exact hσt i
    · exact htlo i
    · exact hthi i
  obtain ⟨a, ha⟩ := hF.extendedPlane_intersects (by linarith) hcenter
    (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hx) hr hσr
  have hQ (i : ι) : ((Q i : Set E) ∩ ball x (A * r / 2)).Nonempty := by
    have hS : (((P : Set E) ∩ ball x (A * r)) ∩ ball x (2 * r)).Nonempty :=
      ⟨a, ⟨ha.1, ball_subset_ball (by linarith) ha.2⟩, ha.2⟩
    obtain ⟨b, hb, hbr⟩ := nonempty_inter_ball_of_hausdorffEDist_le
      (by positivity : 0 ≤ 8 * (η : ℝ) * r) hS (hH i)
    refine ⟨b, hb.1, ?_⟩
    have hbr' : dist b x < 2 * r + 8 * (η : ℝ) * r := hbr
    have hηr := mul_le_mul_of_nonneg_right hη hr.le
    change dist b x < A * r / 2
    linarith
  have h := P.sum_smul_orthogonalProjection_bounds Q Finset.univ φ (fun i _ => hφ i)
    hr (by linarith) (by positivity : 0 ≤ 8 * (η : ℝ)) ha (fun i _ => hQ i)
    (fun i _ => hH i) hz hsum hweight hcut₁ hcut₂
  simp only [show (4 : ℝ) * (8 * (η : ℝ)) = 32 * (η : ℝ) by ring] at h
  exact h

end IsReifenbergSubspaceFamily
