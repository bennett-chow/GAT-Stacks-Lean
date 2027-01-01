/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.WeightedProjection

/-!
# Restricting weighted projection estimates to closed active supports

Only the planes belonging to weights whose closed supports contain the
evaluation point need local comparison bounds. The original finite map and
its first two derivatives are retained exactly.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ENNReal
noncomputable section
namespace IsReifenbergSubspaceFamily
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
  {k : ℕ} {δ : ℝ≥0} {c σ : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Local query windows are required only on closed active supports, while
the conclusion concerns the actual full finite projection sum. -/
theorem sum_smul_extendedProjection_bounds_of_tsupport
    (hδ : (δ : ℝ) ≤ 1 / 16)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {x z : E} {r A M₁ M₂ : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hr : 0 < r) (hσr : σ x ≤ r)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 10)
    (y : ι → E) (t : ι → ℝ) (htpos : ∀ i, 0 < t i) (hσt : ∀ i, σ (y i) ≤ t i)
    (φ : ι → E → ℝ) (hφ : ∀ i, ContDiff ℝ 2 (φ i))
    (hquery : ∀ i, z ∈ tsupport (φ i) →
      y i ∈ ball x (A * r) ∧ r / A < t i ∧ t i < A * r)
    (hz : z ∈ ball x r) (hsum : ∀ᶠ w in nhds z, ∑ i, φ i w = 1)
    (hweight : ∑ i, |φ i z| ≤ 1)
    (hcut₁ : r * ∑ i, ‖fderiv ℝ (φ i) z‖ ≤ M₁)
    (hcut₂ : r ^ 2 * ∑ i, ‖fderiv ℝ (fderiv ℝ (φ i)) z‖ ≤ M₂) :
    letI : Nonempty (Reifenberg.extendedPlane c L σ x r) :=
      hF.extendedPlane_nonempty hcenter hr hσr
    letI : ∀ i, Nonempty (Reifenberg.extendedPlane c L σ (y i) (t i)) :=
      fun i => hF.extendedPlane_nonempty hcenter (htpos i) (hσt i)
    let π : E → E := fun w => ∑ i, φ i w •
      (orthogonalProjection (Reifenberg.extendedPlane c L σ (y i) (t i)) w : E)
    let e := (Reifenberg.coherenceError (ball 0 1) c L x (2 * r) (1000 * A)).toReal
    ContDiff ℝ 2 π ∧
      ‖π z - (orthogonalProjection (Reifenberg.extendedPlane c L σ x r) z : E)‖ ≤ 32 * e * r ∧
      ‖fderiv ℝ π z - (Reifenberg.extendedPlane c L σ x r).direction.starProjection‖ ≤
        (1 + M₁) * (32 * e) ∧
      r * ‖fderiv ℝ (fderiv ℝ π) z‖ ≤ (2 * M₁ + M₂) * (32 * e) := by
  classical
  let J := {i : ι // z ∈ tsupport (φ i)}
  let Q (i : ι) := Reifenberg.extendedPlane c L σ (y i) (t i)
  let : ∀ i, Nonempty (Q i) := fun i => hF.extendedPlane_nonempty hcenter (htpos i) (hσt i)
  let : Nonempty (Reifenberg.extendedPlane c L σ x r) :=
    hF.extendedPlane_nonempty hcenter hr hσr
  let π : E → E := fun w => ∑ i, φ i w • (orthogonalProjection (Q i) w : E)
  let πJ : E → E := fun w => ∑ i : J, φ i w • (orthogonalProjection (Q i) w : E)
  have hzero : ∀ᶠ w in nhds z, ∀ i, z ∉ tsupport (φ i) → φ i w = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : z ∈ tsupport (φ i)
    · exact Filter.Eventually.of_forall fun _ hnot => False.elim (hnot hi)
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hi] with w hw
      exact fun _ => hw
  have hsumJ : ∀ᶠ w in nhds z, ∑ i : J, φ i w = 1 := by
    filter_upwards [hzero, hsum] with w hw hsw
    have heq := Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
      (fun i => φ i w) (fun i : J => φ i w) (fun _ _ => rfl) hw
    exact heq.symm.trans hsw
  have hπ : π =ᶠ[nhds z] πJ := by
    filter_upwards [hzero] with w hw
    exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
      (fun i => φ i w • (orthogonalProjection (Q i) w : E))
      (fun i : J => φ i w • (orthogonalProjection (Q i) w : E))
      (fun _ _ => rfl) (fun i hi => by rw [hw i hi, zero_smul])
  have hvalue : (∑ i : J, |φ i z|) = ∑ i, |φ i z| := by
    symm
    exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
      (fun i => |φ i z|) (fun i : J => |φ i z|) (fun _ _ => rfl)
      (fun i hi => by rw [image_eq_zero_of_notMem_tsupport hi, abs_zero])
  have hD : (∑ i : J, ‖fderiv ℝ (φ i) z‖) = ∑ i, ‖fderiv ℝ (φ i) z‖ := by
    symm
    exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
      (fun i => ‖fderiv ℝ (φ i) z‖) (fun i : J => ‖fderiv ℝ (φ i) z‖) (fun _ _ => rfl)
      (fun i hi => by rw [fderiv_of_notMem_tsupport ℝ hi, norm_zero])
  have hH : (∑ i : J, ‖fderiv ℝ (fderiv ℝ (φ i)) z‖) =
      ∑ i, ‖fderiv ℝ (fderiv ℝ (φ i)) z‖ := by
    symm
    exact Finset.sum_congr_set {i | z ∈ tsupport (φ i)}
      (fun i => ‖fderiv ℝ (fderiv ℝ (φ i)) z‖)
      (fun i : J => ‖fderiv ℝ (fderiv ℝ (φ i)) z‖) (fun _ _ => rfl)
      (fun i hi => by rw [fderiv_of_notMem_tsupport ℝ
        (fun h => hi (tsupport_fderiv_subset ℝ h)), ContinuousLinearMap.opNorm_zero])
  have h := hF.sum_smul_extendedProjection_bounds (ι := J) (M₁ := M₁) (M₂ := M₂)
    hδ hcenter hx hr hσr hA hAmax
    (fun i => y i) (fun i => t i) (fun i => (hquery i i.property).1)
    (fun i => hσt i) (fun i => (hquery i i.property).2.1)
    (fun i => (hquery i i.property).2.2) (fun i => φ i) (fun i => hφ i)
    hz hsumJ (by rwa [hvalue]) (by rwa [hD]) (by rwa [hH])
  dsimp only at h ⊢
  have hsmooth : ContDiff ℝ 2 π := by
    have heq (i : ι) (w : E) : (orthogonalProjection (Q i) w : E) =
        (Q i).direction.starProjection w + (orthogonalProjection (Q i) 0 : E) :=
      (Q i).orthogonalProjection_eq_starProjection_add w
    have hπeq : π = fun w => ∑ i, φ i w •
        ((Q i).direction.starProjection w + (orthogonalProjection (Q i) 0 : E)) := by
      funext w
      apply Finset.sum_congr rfl
      intro i _hi
      exact congrArg (fun v : E => φ i w • v) (heq i w)
    rw [hπeq]
    exact ContDiff.sum fun i _ => (hφ i).smul ((Q i).direction.starProjection.contDiff.add
      contDiff_const)
  refine ⟨hsmooth, ?_, ?_, ?_⟩
  · change ‖π z - _‖ ≤ _
    rw [hπ.eq_of_nhds]
    exact h.2.1
  · change ‖fderiv ℝ π z - _‖ ≤ _
    rw [hπ.fderiv_eq]
    exact h.2.2.1
  · change r * ‖fderiv ℝ (fderiv ℝ π) z‖ ≤ _
    rw [hπ.fderiv.fderiv_eq]
    exact h.2.2.2

end IsReifenbergSubspaceFamily
