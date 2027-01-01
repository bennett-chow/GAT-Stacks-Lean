/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.MovingSpatialEnergy
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.Analysis.Sobolev.StationarityScaling

/-!
# Energy gaps from approximate homogeneity

Small radial energy propagates a central regularized-energy gap throughout a
prescribed spatial window. Constants are selected before the actual target,
rank, map, center and baseline. Exact scaling retains the original source and
baseline; no displaced-center upper-energy hypothesis is introduced.

Source: Chow--Jiang--Naber, Chapter9, `l:annular_decomp:radial_center_gap` and the
(f3) case of `p:annular_decomp:existence_annular`, complete working revision v60.
This replaces that branch's former cone-splitting inference, not the remaining
annular selection, other covering branches, or packing arguments.
-/
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- A plane score bounds the radial error needed for the general spatial window.
The normalization uses the exact Haar volume of the source ball. -/
theorem IsDomainStationary.regularizedDirichletEnergy_le_center_add_symmetry_error
    {a : EuclideanSpace ℝ (Fin d)} {R A : ℝ}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball a R)}
    (h : IsDomainStationary hu) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hmargin : A + 1 < R)
    {Λ η : ℝ} (henergy : (∫ y in ball a R, weakEnergyDensity hu y) ≤ Λ)
    (hscore : weakSymmetryEnergy hu P a R ≤ η)
    {z : EuclideanSpace ℝ (Fin d)} (hz : dist z a ≤ A)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    regularizedDirichletEnergy hu z 1 ≤ regularizedDirichletEnergy hu a 1 + 2 * A * Λ * t +
      4 * t ^ (-(d : ℝ)) * Real.sqrt Λ *
        Real.sqrt (2 * volume.real (ball a R) * η) := by
  have hA : 0 ≤ A := dist_nonneg.trans hz
  have hR : 0 < R := by linarith only [hA, hmargin]
  have hV : 0 < volume.real (ball a R) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume a hR).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  have hrad := (radial_average_le_two_mul_weakSymmetryEnergy hu P a (Subset.rfl)).trans
    (mul_le_mul_of_nonneg_left hscore (by norm_num : (0 : ℝ) ≤ 2))
  have hI : (∫ y in ball a R, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤
      2 * volume.real (ball a R) * η := by
    have hm := mul_le_mul_of_nonneg_left hrad hV.le
    rw [setAverage_eq, smul_eq_mul] at hm
    have he : volume.real (ball a R) *
        ((volume.real (ball a R))⁻¹ *
          (∫ y in ball a R, ‖weakDifferential hu y (y - a)‖ ^ 2)) =
        ∫ y in ball a R, ‖weakDifferential hu y (y - a)‖ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
    rw [he] at hm
    nlinarith only [hm]
  have he := h.regularizedDirichletEnergy_le_center_add_radial_error
    hz (by norm_num : (0 : ℝ) < 1) hmargin ht ht1
  simp only [Real.one_rpow, mul_one] at he
  apply he.trans
  calc
    _ ≤ regularizedDirichletEnergy hu a 1 + 2 * Λ * t * A +
        4 * t ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt (2 * volume.real (ball a R) * η) := by
      gcongr
    _ = _ := by ring

private theorem exists_radial_gap_budget (d : ℕ) {A Λ β V : ℝ}
    (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hβ : 0 < β) (hV : 0 < V) :
    ∃ t η : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < η ∧
      2 * A * Λ * t + 4 * t ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt (2 * V * η) ≤ β / 4 := by
  let t := min (1 : ℝ) (β / (16 * (A + 1) * (Λ + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hβ (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hcent : 2 * A * Λ * t ≤ β / 8 := by
    have hb := (le_div_iff₀ (show 0 < 16 * (A + 1) * (Λ + 1) by positivity)).mp
      (min_le_right (1 : ℝ) (β / (16 * (A + 1) * (Λ + 1))))
    change t * (16 * (A + 1) * (Λ + 1)) ≤ β at hb
    have hp : 0 ≤ t * (A + Λ + 1) := by positivity
    nlinarith only [hb, hp]
  let C := 4 * t ^ (-(d : ℝ)) * Real.sqrt Λ
  have hC : 0 ≤ C := by positivity
  let b := β / (8 * (C + 1))
  have hb : 0 < b := div_pos hβ (by positivity)
  have hbeq : b * (8 * (C + 1)) = β := by
    dsimp only [b]
    exact div_mul_cancel₀ β (by positivity)
  let η := b ^ 2 / (2 * V)
  have hη : 0 < η := div_pos (sq_pos_of_pos hb) (by positivity)
  have hI : 2 * V * η = b ^ 2 := by
    dsimp only [η]
    field_simp
  have hrad : C * Real.sqrt (2 * V * η) ≤ β / 8 := by
    rw [hI, Real.sqrt_sq hb.le]
    nlinarith only [hbeq, hb]
  refine ⟨t, η, ht, ht1, hη, ?_⟩
  change 2 * A * Λ * t + C * Real.sqrt (2 * V * η) ≤ β / 4
  linarith only [hcent, hrad]

/-- With an explicit strict source margin, a central gap propagates onto the
whole prescribed spatial window. The tolerance is chosen before rank, target,
center and map. Higher nonsymmetry is unnecessary. -/
theorem exists_symmetry_tolerance_energy_gap_on_ball
    (d : ℕ) {A R Λ β : ℝ} (hA : 0 ≤ A) (hmargin : A + 1 < R)
    (hΛ : 0 ≤ Λ) (hβ : 0 < β) :
    ∃ η > 0, ∀ (n k : ℕ) (a : EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball a R)),
      IsDomainStationary hu →
      (∫ y in ball a R, weakEnergyDensity hu y) ≤ Λ →
      ∀ {δ M : ℝ}, δ ≤ η → IsQuantitativelySymmetric hu k δ a R →
      regularizedDirichletEnergy hu a 1 < M - β / 2 →
      ∀ z ∈ ball a A, regularizedDirichletEnergy hu z 1 < M - β / 4 := by
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) R)
  have hR : 0 < R := by linarith only [hA, hmargin]
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 hR).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  obtain ⟨t, η, ht, ht1, hη, hbudget⟩ := exists_radial_gap_budget d hA hΛ hβ hV
  refine ⟨η, hη, ?_⟩
  intro n k a u hu h henergy δ M hδ hsym hgap z hz
  obtain ⟨_, _, P, _, hP⟩ := hsym
  have he := h.regularizedDirichletEnergy_le_center_add_symmetry_error P hmargin henergy
    (hP.le.trans hδ) (show dist z a ≤ A from (show dist z a < A from hz).le) ht ht1
  have hbudget' : 2 * A * Λ * t + 4 * t ^ (-(d : ℝ)) * Real.sqrt Λ *
      Real.sqrt (2 * volume.real (ball a R) * η) ≤ β / 4 := by
    simpa only [Measure.addHaar_real_ball_center, V] using hbudget
  linarith only [he, hgap, hbudget']

private theorem f3_rescaled_energy_bound
    {o : EuclideanSpace ℝ (Fin d)} {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu) {a : EuclideanSpace ℝ (Fin d)} {r R Λ : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r * R ≤ 1)
    (hball1 : ball a 1 ⊆ ball o 20)
    (hpull : ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      (fun y => a + r • y) ⁻¹' ball o 20)
    (henergy : (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ) :
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) R,
      weakEnergyDensity (fun j => ((hu j).compAddSmul a hr.ne').restrict isOpen_ball hpull) y) ≤
      R ^ ((d : ℝ) - 2) * Λ := by
  have houter : scaledDirichletEnergy hu a 1 ≤ Λ := by
    have hi := setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Eventually.of_forall (weakEnergyDensity_nonneg hu)) (Eventually.of_forall hball1)
    simpa only [scaledDirichletEnergy, Real.one_rpow, one_mul] using hi.trans henergy
  have hb := h.integral_weakEnergyDensity_blowup_le measurableSet_ball a
    (by norm_num : (0 : ℝ) < 1) hball1 hr hR hrR
  exact hb.trans (mul_le_mul_of_nonneg_left houter (Real.rpow_nonneg hR.le _))

private theorem f3_rescaled_symmetry
    {o : EuclideanSpace ℝ (Fin d)} (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20))
    (a : EuclideanSpace ℝ (Fin d)) {r R δ : ℝ} {k : ℕ} (hr : 0 < r) (hR : 0 < R)
    (hpull : ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      (fun y => a + r • y) ⁻¹' ball o 20)
    (hsym : IsQuantitativelySymmetric hu k δ a (R * r)) :
    IsQuantitativelySymmetric
      (fun j => ((hu j).compAddSmul a hr.ne').restrict isOpen_ball hpull) k δ 0 R := by
  obtain ⟨_, _, P, hP, hscore⟩ := hsym
  refine ⟨hR, Subset.rfl, P, hP, ?_⟩
  rw [weakSymmetryEnergy_restrict (fun j => (hu j).compAddSmul a hr.ne') isOpen_ball hpull,
    weakSymmetryEnergy_compAddSmul hu P a 0 hr R]
  simpa only [smul_zero, add_zero, mul_comm r R] using hscore

private theorem f3_rescaled_theta
    {o : EuclideanSpace ℝ (Fin d)} (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20))
    (a : EuclideanSpace ℝ (Fin d)) {r R : ℝ} (hr : 0 < r)
    (hpull : ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      (fun y => a + r • y) ⁻¹' ball o 20)
    (y : EuclideanSpace ℝ (Fin d)) (hy : ball y 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    regularizedDirichletEnergy
      (fun j => ((hu j).compAddSmul a hr.ne').restrict isOpen_ball hpull) y 1 =
      regularizedDirichletEnergy hu (a + r • y) r := by
  rw [regularizedDirichletEnergy_restrict
    (measurableSet_ball.preimage (by fun_prop)) isOpen_ball hpull _ y (by norm_num) hy]
  simpa only [mul_one] using
    regularizedDirichletEnergy_compAddSmul hu a y hr (by norm_num : (0 : ℝ) < 1)

/-- The spatial gap on the original source. The normalized source radius `R`
may be four or eight, with actual parent-scale constraint `r*R≤1`. -/
theorem exists_symmetry_tolerance_energy_gap_on_ball_rescaled
    (d : ℕ) {A R Λ β : ℝ} (hA : 0 ≤ A) (hmargin : A + 1 < R)
    (hΛ : 0 ≤ Λ) (hβ : 0 < β) :
    ∃ η > 0, ∀ (n k : ℕ) (o : EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      ∀ (a : EuclideanSpace ℝ (Fin d)), a ∈ ball o 4 →
      ∀ {r δ M : ℝ}, 0 < r → r * R ≤ 1 → δ ≤ η →
      IsQuantitativelySymmetric hu k δ a (R * r) →
      regularizedDirichletEnergy hu a r < M - β / 2 →
      ∀ z ∈ ball a (A * r), regularizedDirichletEnergy hu z r < M - β / 4 := by
  have hR : 0 < R := by linarith only [hA, hmargin]
  let L := R ^ ((d : ℝ) - 2) * Λ
  have hL : 0 ≤ L := by positivity
  obtain ⟨η, hη, hunit⟩ := exists_symmetry_tolerance_energy_gap_on_ball d hA hmargin hL hβ
  refine ⟨η, hη, ?_⟩
  intro n k o u hu h henergy a ha r δ M hr hrR hδ hsym hgap z hz
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => a + r • y
  have hball1 : ball a 1 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hao : dist a o < 4 := ha
    linarith only [hao]
  have hpull : ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ F ⁻¹' ball o 20 :=
    ball_subset_blowup_domain a hball1 hr hrR
  let hv (j : Fin n) := ((hu j).compAddSmul a hr.ne').restrict isOpen_ball hpull
  have hstat : IsDomainStationary hv :=
    (h.compAddSmul a hr.ne').restrict (measurableSet_ball.preimage (by fun_prop))
      isOpen_ball hpull
  have henergyv : (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) R,
      weakEnergyDensity hv y) ≤ L := f3_rescaled_energy_bound h hr hR hrR hball1 hpull henergy
  have hsymv : IsQuantitativelySymmetric hv k δ 0 R :=
    f3_rescaled_symmetry hu a hr hR hpull hsym
  have heq (y : EuclideanSpace ℝ (Fin d))
      (hy : ball y 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R) :
      regularizedDirichletEnergy hv y 1 = regularizedDirichletEnergy hu (F y) r :=
    f3_rescaled_theta hu a hr hpull y hy
  have hgapv : regularizedDirichletEnergy hv 0 1 < M - β / 2 := by
    rw [heq 0 (ball_subset_ball (by linarith only [hA, hmargin] : (1 : ℝ) ≤ R))]
    simpa only [F, smul_zero, add_zero] using hgap
  let y := r⁻¹ • (z - a)
  have hyF : F y = z := by
    simp only [F, y, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) A := by
    have hpre := Metric.preimage_add_smul_ball a (0 : EuclideanSpace ℝ (Fin d)) hr A
    have hh : F y ∈ ball (F 0) (r * A) := by
      simpa only [hyF, F, smul_zero, add_zero, mul_comm r A] using hz
    change y ∈ F ⁻¹' ball (F 0) (r * A) at hh
    simpa only [F, hpre] using hh
  have hyball : ball y 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    apply ball_subset_ball'
    have hnorm : dist y 0 < A := hy
    linarith only [hnorm, hmargin]
  have hh := hunit n k 0 (fun y => u (F y)) hv hstat henergyv hδ hsymv hgapv y hy
  rwa [heq y hyball, hyF] at hh

end DeGiorgi
