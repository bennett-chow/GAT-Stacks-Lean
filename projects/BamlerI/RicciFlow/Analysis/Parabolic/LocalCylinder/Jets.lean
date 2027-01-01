/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.MixedJetBounds
import RicciFlow.Analysis.Calculus.MixedJetRestriction

/-! # Actual spatial and mixed jets on arbitrary compact inner cylinders -/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus

/-- One local comparison radius for every point of the target cylinder. -/
def interiorCylinderRadius (R r a a₁ : ℝ) : ℝ :=
  min 1 (min ((R - r) / 2) ((a₁ - a) / 2))

private theorem interior_radius_bounds {R r a a₁ : ℝ} (hrR : r < R) (haa : a < a₁) :
    0 < interiorCylinderRadius R r a a₁ ∧ interiorCylinderRadius R r a a₁ ≤ 1 ∧
      r + interiorCylinderRadius R r a a₁ < R ∧
        interiorCylinderRadius R r a a₁ ^ 2 ≤ a₁ - a := by
  let d := interiorCylinderRadius R r a a₁
  have hd : 0 < d := by dsimp [d, interiorCylinderRadius]; positivity
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdR : d ≤ (R - r) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hda : d ≤ (a₁ - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨hd, hd1, by linarith, by nlinarith⟩

private theorem interior_local_cylinder {E : Type*} [PseudoMetricSpace E]
    {R r a a₁ b t : ℝ} (hrR : r < R) (haa : a < a₁)
    {x₀ x : E} (ht : t ∈ Icc a₁ b) (hx : x ∈ closedBall x₀ r) :
    closedBall x (interiorCylinderRadius R r a a₁) ⊆ ball x₀ R ∧
      Icc (t - interiorCylinderRadius R r a a₁ ^ 2) t ⊆ Icc a b := by
  obtain ⟨hd0, hd1, hdR, hda⟩ := interior_radius_bounds hrR haa
  constructor
  · intro y hy
    have hd := dist_triangle y x x₀
    have hy' := mem_closedBall.mp hy
    have hx' := mem_closedBall.mp hx
    apply mem_ball.mpr
    linarith
  · intro s hs
    exact ⟨by linarith [hs.1, ht.1], hs.2.trans ht.2⟩

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] [Fintype ι]

/-- Every finite actual spatial jet is uniformly bounded on an arbitrary
inner compact cylinder, with positive spatial and bottom-time margins and
the available top time included. No time derivatives of coefficients are
required for this spatial assertion. -/
theorem coordinate_spatial_jet_bound_on_inner_cylinder
    {a a₁ b R r ell K M : ℝ} (haa : a < a₁) (hrR : r < R)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ) (k : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hA : ∀ t ∈ Icc a b, ∀ i j,
      ContDiffOn ℝ ∞ (fun y => A t y i j) (ball x₀ R))
    (hB : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (drift t) (ball x₀ R))
    (hc : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (c t) (ball x₀ R))
    (hAsymm : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hAK : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ j ≤ k, ∀ i l,
      ‖iteratedFDeriv ℝ j (fun y => A t y i l) x‖ ≤ K)
    (hBK : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (drift t) x‖ ≤ K)
    (hcK : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (c t) x‖ ≤ K)
    (hPDE : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      cylinderOperator a b e A drift u t x = c t x * u t x)
    (hbound : ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R, |u t x| ≤ M) :
    ∀ t ∈ Icc a₁ b, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ k (u t) x‖ ≤
        Real.sqrt ((Fintype.card ι : ℝ) ^ k *
          jetInteriorSumCoefficient (Fintype.card ι) ell K k
            (interiorCylinderRadius R r a a₁) (interiorCylinderRadius R r a a₁ / 2)) * M := by
  let d := interiorCylinderRadius R r a a₁
  obtain ⟨hd0, hd1, hdR, hda⟩ := interior_radius_bounds hrR haa
  intro t ht x hx
  obtain ⟨hspace, htime⟩ := interior_local_cylinder hrR haa ht hx
  have hspaceOpen : ball x d ⊆ ball x₀ R := ball_subset_closedBall.trans hspace
  have hxU : closedBall x d ⊆ U := hspace.trans (ball_subset_closedBall.trans hball)
  have hlocalPDE (s : ℝ) (hs : s ∈ Icc (t - d ^ 2) t)
      (y : E) (hy : y ∈ ball x d) :
      cylinderOperator (t - d ^ 2) t e A drift u s y = c s y * u s y := by
    have hdt : DifferentiableWithinAt ℝ (fun z => u z y) (Icc a b) s :=
      (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun z hz => ⟨hz, hxU (ball_subset_closedBall hy)⟩)).differentiableOn
          (by simp) s (htime hs)
    rw [cylinderOperator_time_restrict (by nlinarith [sq_pos_of_pos hd0])
      htime hs e A drift u y hdt]
    exact hPDE s (htime hs) y (hspaceOpen hy)
  exact coordinate_spatial_jet_bound (r := d / 2) (R := d) (b := t)
    (half_pos hd0) (by linarith) hd1 hell hK hM x hU
    hxU e A drift c u k (hu.mono (prod_mono htime Subset.rfl))
    (fun s hs i j => (hA s (htime hs) i j).mono hspaceOpen)
    (fun s hs => (hB s (htime hs)).mono hspaceOpen)
    (fun s hs => (hc s (htime hs)).mono hspaceOpen)
    (fun s hs y hy => hAsymm s (htime hs) y (hspaceOpen hy))
    (fun s hs y hy => helliptic s (htime hs) y (hspaceOpen hy))
    (fun s hs y hy => hAK s (htime hs) y (hspaceOpen hy))
    (fun s hs y hy => hBK s (htime hs) y (hspaceOpen hy))
    (fun s hs y hy => hcK s (htime hs) y (hspaceOpen hy)) hlocalPDE
    (fun s hs y hy => hbound s (htime hs) y (ball_subset_closedBall (hspace hy)))
    t ⟨by nlinarith [sq_nonneg (d / 2)], le_rfl⟩ x (mem_closedBall_self (by positivity))

/-- Every actual mixed jet is uniformly bounded on an arbitrary compact
inner cylinder, with the same original closed time derivatives throughout.
All lower solution-jet estimates are derived from the outer scalar bound. -/
theorem coordinate_mixed_jet_bound_on_inner_cylinder
    {a a₁ b R r ell K M : ℝ} (haa : a < a₁) (hab : a₁ ≤ b) (hrR : r < R)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ) (k m : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.1 p.2 i j)
      (Icc a b ×ˢ ball x₀ R))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry drift) (Icc a b ×ˢ ball x₀ R))
    (hc : ContDiffOn ℝ ∞ (Function.uncurry c) (Icc a b ×ˢ ball x₀ R))
    (hAsymm : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hAK : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ∀ l q, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => A s y l q) (Icc a b) t) x‖ ≤ K)
    (hBK : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => drift s y) (Icc a b) t) x‖ ≤ K)
    (hcK : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => c s y) (Icc a b) t) x‖ ≤ K)
    (hPDE : ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      cylinderOperator a b e A drift u t x = c t x * u t x)
    (hbound : ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R, |u t x| ≤ M) :
    ∀ t ∈ Icc a₁ b, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
        (fun s => u s y) (Icc a b) t) x‖ ≤
        mixedJetInteriorCoefficient (Fintype.card ι) ell K k m
          (interiorCylinderRadius R r a a₁) (interiorCylinderRadius R r a a₁ / 2) * M := by
  let d := interiorCylinderRadius R r a a₁
  obtain ⟨hd0, hd1, hdR, hda⟩ := interior_radius_bounds hrR haa
  have hab0 : a < b := haa.trans_le hab
  intro t ht x hx
  obtain ⟨hspace, htime⟩ := interior_local_cylinder hrR haa ht hx
  have hspaceOpen : ball x d ⊆ ball x₀ R := ball_subset_closedBall.trans hspace
  have hxU : closedBall x d ⊆ U := hspace.trans (ball_subset_closedBall.trans hball)
  have hlocal : t - d ^ 2 < t := by nlinarith [sq_pos_of_pos hd0]
  have hlocalPDE (s : ℝ) (hs : s ∈ Icc (t - d ^ 2) t)
      (y : E) (hy : y ∈ ball x d) :
      cylinderOperator (t - d ^ 2) t e A drift u s y = c s y * u s y := by
    have hdt : DifferentiableWithinAt ℝ (fun z => u z y) (Icc a b) s :=
      (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun z hz => ⟨hz, hxU (ball_subset_closedBall hy)⟩)).differentiableOn
          (by simp) s (htime hs)
    rw [cylinderOperator_time_restrict hlocal htime hs e A drift u y hdt]
    exact hPDE s (htime hs) y (hspaceOpen hy)
  have hAKlocal (s : ℝ) (hs : s ∈ Icc (t - d ^ 2) t) (y : E) (hy : y ∈ ball x d)
      (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ m + 2 * k) (l q : ι) :
      ‖iteratedFDeriv ℝ j (fun z => iteratedDerivWithin i
        (fun w => A w z l q) (Icc (t - d ^ 2) t) s) y‖ ≤ K := by
    rw [mixed_jet_time_restrict (f := fun w z => A w z l q) htime
      (uniqueDiffOn_Icc hlocal) (uniqueDiffOn_Icc hab0) isOpen_ball
      (hA l q) hs (hspaceOpen hy) i j]
    exact hAK s (htime hs) y (hspaceOpen hy) i hi j hj l q
  have hBKlocal (s : ℝ) (hs : s ∈ Icc (t - d ^ 2) t) (y : E) (hy : y ∈ ball x d)
      (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ m + 2 * k) :
      ‖iteratedFDeriv ℝ j (fun z => iteratedDerivWithin i
        (fun w => drift w z) (Icc (t - d ^ 2) t) s) y‖ ≤ K := by
    rw [mixed_jet_time_restrict htime (uniqueDiffOn_Icc hlocal) (uniqueDiffOn_Icc hab0)
      isOpen_ball hB hs (hspaceOpen hy) i j]
    exact hBK s (htime hs) y (hspaceOpen hy) i hi j hj
  have hcKlocal (s : ℝ) (hs : s ∈ Icc (t - d ^ 2) t) (y : E) (hy : y ∈ ball x d)
      (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ m + 2 * k) :
      ‖iteratedFDeriv ℝ j (fun z => iteratedDerivWithin i
        (fun w => c w z) (Icc (t - d ^ 2) t) s) y‖ ≤ K := by
    rw [mixed_jet_time_restrict htime (uniqueDiffOn_Icc hlocal) (uniqueDiffOn_Icc hab0)
      isOpen_ball hc hs (hspaceOpen hy) i j]
    exact hcK s (htime hs) y (hspaceOpen hy) i hi j hj
  have hh := coordinate_mixed_jet_bound (r := d / 2) (R := d) (b := t)
    (half_pos hd0) (by linarith) hd1 hell hK hM x hU
    hxU e A drift c u k m (hu.mono (prod_mono htime Subset.rfl))
    (fun i j => (hA i j).mono (prod_mono htime hspaceOpen))
    (hB.mono (prod_mono htime hspaceOpen)) (hc.mono (prod_mono htime hspaceOpen))
    (fun s hs y hy => hAsymm s (htime hs) y (hspaceOpen hy))
    (fun s hs y hy => helliptic s (htime hs) y (hspaceOpen hy))
    hAKlocal hBKlocal hcKlocal hlocalPDE
    (fun s hs y hy => hbound s (htime hs) y (ball_subset_closedBall (hspace hy)))
    t ⟨by nlinarith [sq_nonneg (d / 2)], le_rfl⟩ x (mem_closedBall_self (by positivity))
  rw [mixed_jet_time_restrict htime (uniqueDiffOn_Icc hlocal) (uniqueDiffOn_Icc hab0)
    hU hu ⟨by nlinarith [sq_nonneg d], le_rfl⟩ (hball (closedBall_subset_closedBall hrR.le hx))
    k m] at hh
  exact hh

end RicciFlow.Analysis.Parabolic.LocalCylinder
