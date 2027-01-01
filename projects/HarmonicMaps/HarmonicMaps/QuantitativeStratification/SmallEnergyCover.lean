/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RegularizedSpatialEnergy
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.Analysis.Sobolev.StationarityScaling

import HarmonicMaps.QuantitativeStratification.SymmetryEnergyGap
import HarmonicMaps.Analysis.Normed.UniformPacking

import HarmonicMaps.Analysis.Sobolev.EnergyScaling

/-!
# Finite small-ball energy-drop coverings

The no-high-anchor branch uses one radius fixed by the energy budget and gap.
Its actual strict supremum bounds hold throughout each ball. A translated
finite reference cover has a uniform cardinality before the map and target
are chosen. The constant may depend on the gap; no sharper packing or
recursive depth-uniform estimate is asserted. The approximately homogeneous
branch additionally covers the enlarged parent by fixed relative radii, with
a dimension-only cardinality and disjoint open half-child balls. Its symmetry
tolerance depends on the total energy and central gap.

Source: Chow--Jiang--Naber, Chapter9,
`l:annular_decomp:small_energy_drop_balls`, working book v56, and the
source-admissible rescaled re-covering of the (f3) case, working book v60.
The original-source point corollary is `c:annular_decomp:low_band_point`, v67.
-/
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
/-- A genuine unit-scale energy gap gives a uniform strict supremum gap on a
small ball. The same radius is used for all possible centers and maps under
the stated total-energy budget. The loss of parameter dependence is explicit. -/
theorem IsDomainStationary.small_ball_energy_sup_lt_of_unit_gap
    {o : E} {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu) {Λ M ξ : ℝ} (hξ : 0 < ξ)
    (henergy : (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ)
    {x : E} (hx : x ∈ ball o 1)
    (hgap : regularizedDirichletEnergy hu x 1 ≤ M - 2 * ξ) :
    let ρ := min (1 / 32 : ℝ) (ξ / (8 * (Λ + 1)))
    0 < ρ ∧ ball x (20 * ρ) ⊆ ball o 20 ∧
      sSup ((fun y => regularizedDirichletEnergy hu y (16 * ρ)) '' ball x ρ) < M - ξ := by
  dsimp only
  let ρ := min (1 / 32 : ℝ) (ξ / (8 * (Λ + 1)))
  have hΛ : 0 ≤ Λ := (integral_nonneg (weakEnergyDensity_nonneg hu)).trans henergy
  have hden : 0 < 8 * (Λ + 1) := by positivity
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos hξ hden)
  have hρ32 : ρ ≤ 1 / 32 := min_le_left _ _
  have hρbudget : ρ * (8 * (Λ + 1)) ≤ ξ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hcost : 2 * Λ * ρ ≤ ξ / 4 := by nlinarith only [hρbudget, hρ]
  have hLip := lipschitzWith_regularizedDirichletEnergy_center hu
    measurableSet_ball isBounded_ball (by norm_num : (0 : ℝ) < 1)
  have hE0 : 0 ≤ ∫ y in ball o 20, weakEnergyDensity hu y :=
    integral_nonneg (weakEnergyDensity_nonneg hu)
  have hupper (y : E) (hy : y ∈ ball x ρ) :
      regularizedDirichletEnergy hu y (16 * ρ) ≤ M - 3 * ξ / 2 := by
    have hyx : dist y x < ρ := hy
    have hdiff := hLip.dist_le_mul y x
    simp only [Real.one_rpow, mul_one,
      Real.coe_toNNReal _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE0), Real.dist_eq] at hdiff
    have hdiff' : regularizedDirichletEnergy hu y 1 -
        regularizedDirichletEnergy hu x 1 ≤ 2 * Λ * ρ := by
      apply (le_abs_self _).trans (hdiff.trans ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left henergy (by norm_num : (0 : ℝ) ≤ 2))
        hyx.le dist_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΛ)
    have hyball : ball y 1 ⊆ ball o 20 := by
      apply ball_subset_ball'
      have htri := dist_triangle y x o
      have hxo : dist x o < 1 := hx
      linarith only [htri, hyx, hxo, hρ32]
    have h16ρ : 0 < 16 * ρ := by positivity
    have h16ρ1 : 16 * ρ ≤ 1 := by linarith only [hρ32]
    have hmono := h.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball
      y hyball ⟨h16ρ, h16ρ1⟩ ⟨by norm_num, le_rfl⟩ h16ρ1
    linarith only [hdiff', hgap, hcost, hmono, hξ]
  refine ⟨hρ, ?_, ?_⟩
  · apply ball_subset_ball'
    have hxo : dist x o < 1 := hx
    linarith only [hxo, hρ32]
  · have hne : ((fun y => regularizedDirichletEnergy hu y (16 * ρ)) '' ball x ρ).Nonempty :=
      (nonempty_ball.mpr hρ).image _
    have hsup : sSup ((fun y => regularizedDirichletEnergy hu y (16 * ρ)) '' ball x ρ) ≤
        M - 3 * ξ / 2 := by
      apply csSup_le hne
      rintro z ⟨y, hy, rfl⟩
      exact hupper y hy
    exact hsup.trans_lt (by linarith only [hξ])


private theorem finite_unit_ball_cover_uniform (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ o : E, ∃ S : Finset E,
      (∀ x ∈ S, x ∈ ball o 1) ∧
      (∀ x ∈ ball o 1, ∃ y ∈ S, x ∈ ball y ρ) ∧ S.card ≤ N := by
  classical
  obtain ⟨t, htball, ht, hcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure
      (isBounded_ball.isCompact_closure : IsCompact (closure (ball (0 : E) 1))) hρ
  let F := ht.toFinset
  refine ⟨F.card, fun o => ⟨F.image (fun y => o + y), ?_, ?_, Finset.card_image_le⟩⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hyball := htball (show y ∈ t from by simpa only [F, Set.Finite.mem_toFinset] using hy)
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hyball
  · intro x hx
    have hx0 : x - o ∈ ball (0 : E) 1 := by
      simpa only [mem_ball, dist_eq_norm, sub_zero] using hx
    obtain ⟨y, hy'⟩ := mem_iUnion.mp (hcover hx0)
    obtain ⟨hy, hxy⟩ := mem_iUnion.mp hy'
    refine ⟨o + y, Finset.mem_image.mpr ⟨y, ?_, rfl⟩, ?_⟩
    · simpa only [F, Set.Finite.mem_toFinset] using hy
    · change dist x (o + y) < ρ
      simpa only [mem_ball, dist_eq_norm, sub_add_eq_sub_sub] using hxy

/-- A uniform unit-scale gap produces a finite covering with a strict energy
supremum drop on every selected ball. Its cardinality and every nonnegative
integer content are uniform in the target, map, baseline and translated source,
but may depend on the energy gap through the displayed positive radius. -/
theorem exists_finite_small_ball_energy_drop_cover
    (d : ℕ) {Λ ξ : ℝ} (hΛ : 0 ≤ Λ) (hξ : 0 < ξ) :
    let ρ := min (1 / 32 : ℝ) (ξ / (8 * (Λ + 1)))
    0 < ρ ∧ ∃ N : ℕ, ∀ (n : ℕ) (o : EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      ∀ M : ℝ, (∀ x ∈ ball o 1, regularizedDirichletEnergy hu x 1 ≤ M - 2 * ξ) →
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        (∀ x ∈ S, x ∈ ball o 1) ∧
        (∀ x ∈ ball o 1, ∃ y ∈ S, x ∈ ball y ρ) ∧
        S.card ≤ N ∧ (∀ k : ℕ, ∑ _x ∈ S, ρ ^ k ≤ N) ∧
        ∀ x ∈ S, ball x (20 * ρ) ⊆ ball o 20 ∧
          sSup ((fun y => regularizedDirichletEnergy hu y (16 * ρ)) '' ball x ρ) < M - ξ := by
  classical
  dsimp only
  let ρ := min (1 / 32 : ℝ) (ξ / (8 * (Λ + 1)))
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos hξ (by positivity))
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨N, hN⟩ := finite_unit_ball_cover_uniform (d := d) ρ hρ
  refine ⟨hρ, N, ?_⟩
  intro n o u hu h henergy M hgap
  obtain ⟨S, hS, hcover, hcard⟩ := hN o
  refine ⟨S, hS, hcover, hcard, ?_, ?_⟩
  · intro k
    calc
      (∑ _x ∈ S, ρ ^ k) ≤ ∑ _x ∈ S, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => pow_le_one₀ hρ.le hρ1
      _ = (S.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ N := by exact_mod_cast hcard
  · intro x hx
    have hh := h.small_ball_energy_sup_lt_of_unit_gap hξ henergy (hS x hx) (hgap x (hS x hx))
    exact hh.2


/-- A source-admissible small parent with a uniform pointwise gap has a finite
cover by smaller balls carrying the strict whole-center energy-supremum gap.
The cardinality is uniform in the parent radius, center, map and target dimension.
No disjoint-half-ball conclusion is asserted or needed for the content bound. -/
theorem exists_finite_small_ball_energy_drop_cover_rescaled
    (d : ℕ) {Λ ξ : ℝ} (hΛ : 0 ≤ Λ) (hξ : 0 < ξ) :
    let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
    let ρ := min (1 / 32 : ℝ) (ξ / (8 * (Λloc + 1)))
    0 < ρ ∧ ∃ N : ℕ, ∀ (n : ℕ) (o : EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      ∀ (a : EuclideanSpace ℝ (Fin d)), a ∈ ball o 4 →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / 8 → ∀ M : ℝ,
      (∀ x ∈ ball a r, regularizedDirichletEnergy hu x r ≤ M - 2 * ξ) →
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        (∀ x ∈ S, x ∈ ball a r) ∧
        (∀ x ∈ ball a r, ∃ y ∈ S, x ∈ ball y (r * ρ)) ∧
        S.card ≤ N ∧
        (∀ k : ℕ, ∑ _x ∈ S, (r * ρ) ^ k ≤ N * r ^ k) ∧
        ∀ x ∈ S, ball x (20 * (r * ρ)) ⊆ ball o 20 ∧
          sSup ((fun y => regularizedDirichletEnergy hu y (16 * (r * ρ))) ''
            ball x (r * ρ)) < M - ξ := by
  classical
  let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
  let ρ := min (1 / 32 : ℝ) (ξ / (8 * (Λloc + 1)))
  have hΛloc : 0 ≤ Λloc := by positivity
  obtain ⟨hρ, N, hunit⟩ := exists_finite_small_ball_energy_drop_cover d hΛloc hξ
  refine ⟨hρ, N, ?_⟩
  intro n o u hu h henergy a ha r hr hr8 M hgap
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => a + r • y
  have hball4 : ball a 4 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hao : dist a o < 4 := ha
    linarith only [hao]
  have hr20 : r * 20 ≤ 4 := by linarith only [hr8]
  have hpull : ball (0 : EuclideanSpace ℝ (Fin d)) 20 ⊆ F ⁻¹' ball o 20 :=
    ball_subset_blowup_domain a hball4 hr hr20
  let hv (j : Fin n) := ((hu j).compAddSmul a hr.ne').restrict isOpen_ball hpull
  have hstat : IsDomainStationary hv :=
    (h.compAddSmul a hr.ne').restrict (measurableSet_ball.preimage (by fun_prop))
      isOpen_ball hpull
  have hint : (∫ y in ball a 4, weakEnergyDensity hu y) ≤ Λ :=
    (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Eventually.of_forall hball4)).trans henergy
  have houter : scaledDirichletEnergy hu a 4 ≤ (4 : ℝ) ^ (2 - (d : ℝ)) * Λ := by
    change (4 : ℝ) ^ (2 - (d : ℝ)) *
      (∫ y in ball a 4, weakEnergyDensity hu y) ≤ _
    exact mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (by norm_num) _)
  have henergyv : (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 20,
      weakEnergyDensity hv y) ≤ Λloc := by
    have hb := h.integral_weakEnergyDensity_blowup_le measurableSet_ball a
      (by norm_num : (0 : ℝ) < 4) hball4 hr (by norm_num : (0 : ℝ) < 20) hr20
    exact hb.trans (by
      simpa only [Λloc, mul_assoc] using
        mul_le_mul_of_nonneg_left houter (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 20) _))
  have hpre (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      F ⁻¹' ball (F y) (r * t) = ball y t :=
    Metric.preimage_add_smul_ball a y hr t
  have hmem (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      F x ∈ ball (F y) (r * t) ↔ x ∈ ball y t := by
    change x ∈ F ⁻¹' ball (F y) (r * t) ↔ x ∈ ball y t
    rw [hpre]
  have heq (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t)
      (hquery : ball y t ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 20) :
      regularizedDirichletEnergy hv y t = regularizedDirichletEnergy hu (F y) (r * t) := by
    rw [regularizedDirichletEnergy_restrict
      (measurableSet_ball.preimage (by fun_prop)) isOpen_ball hpull _ y ht hquery]
    exact regularizedDirichletEnergy_compAddSmul hu a y hr ht
  have hgapv (y : EuclideanSpace ℝ (Fin d))
      (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
      regularizedDirichletEnergy hv y 1 ≤ M - 2 * ξ := by
    have hq : ball y 1 ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 20 := by
      apply ball_subset_ball'
      have hy0 : dist y 0 < 1 := hy
      linarith only [hy0]
    rw [heq y (by norm_num) hq, mul_one]
    apply hgap
    have hh : F y ∈ ball (F 0) (r * 1) := (hmem y 0 1).mpr hy
    simpa only [F, smul_zero, add_zero, mul_one] using hh
  obtain ⟨T, hT, hcover, hcard, hcontent, hdrop⟩ :=
    hunit n 0 (fun y => u (F y)) hv hstat henergyv M hgapv
  have hFinj : Function.Injective F := by
    intro x y hxy
    exact (smul_right_injective _ hr.ne') (add_left_cancel hxy)
  refine ⟨T.image F, ?_, ?_, (Finset.card_image_le).trans hcard, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hh : F y ∈ ball (F 0) (r * 1) := (hmem y 0 1).mpr (hT y hy)
    simpa only [F, smul_zero, add_zero, mul_one] using hh
  · intro x hx
    let y := r⁻¹ • (x - a)
    have hyF : F y = x := by
      simp only [F, y, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      apply (hmem y 0 1).mp
      simpa only [hyF, F, smul_zero, add_zero, mul_one] using hx
    obtain ⟨z, hz, hyz⟩ := hcover y hy
    refine ⟨F z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    have hh : F y ∈ ball (F z) (r * ρ) := (hmem y z ρ).mpr hyz
    simpa only [hyF] using hh
  · intro k
    rw [Finset.sum_image (fun _ _ _ _ hxy => hFinj hxy)]
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    change r ^ k * (∑ _x ∈ T, ρ ^ k) ≤ (N : ℝ) * r ^ k
    calc
      _ ≤ r ^ k * N := mul_le_mul_of_nonneg_left (hcontent k) (pow_nonneg hr.le k)
      _ = _ := mul_comm _ _
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hsource, hsup⟩ := hdrop y hy
    refine ⟨?_, ?_⟩
    · intro z hz
      let w := r⁻¹ • (z - a)
      have hwF : F w = z := by
        simp only [F, w, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
      have hw : w ∈ ball y (20 * ρ) := by
        apply (hmem w y (20 * ρ)).mp
        rw [hwF, show r * (20 * ρ) = 20 * (r * ρ) by ring]
        exact hz
      have hh := hpull (hsource hw)
      simpa only [mem_preimage, hwF] using hh
    · have hsets : ((fun z => regularizedDirichletEnergy hv z (16 * ρ)) '' ball y ρ) =
          ((fun z => regularizedDirichletEnergy hu z (16 * (r * ρ))) ''
            ball (F y) (r * ρ)) := by
        ext e
        have hquery (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ ball y ρ) :
            ball z (16 * ρ) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 20 := by
          apply subset_trans _ hsource
          apply ball_subset_ball'
          have hzy : dist z y < ρ := hz
          linarith only [hzy, hρ]
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨F z, ?_, ?_⟩
          · exact (hmem z y ρ).mpr hz
          · simpa only [mul_assoc, mul_comm, mul_left_comm] using
              (heq z (mul_pos (by norm_num) hρ) (hquery z hz)).symm
        · rintro ⟨z, hz, rfl⟩
          let w := r⁻¹ • (z - a)
          have hwF : F w = z := by
            simp only [F, w, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
            abel
          have hw : w ∈ ball y ρ := by
            apply (hmem w y ρ).mp
            simpa only [hwF] using hz
          refine ⟨w, hw, ?_⟩
          simpa only [hwF, mul_assoc, mul_comm, mul_left_comm] using
            heq w (mul_pos (by norm_num) hρ) (hquery w hw)
      rwa [← hsets]

private theorem finite_fixed_ratio_cover (d : ℕ) :
    ∃ N : ℕ, ∀ (a : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        (∀ x ∈ S, x ∈ ball a (4 * r)) ∧
        (∀ z ∈ ball a (4 * r), ∃ x ∈ S, z ∈ ball x (r / 16)) ∧
        S.card ≤ N ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (ball x (r / 32)) (ball y (r / 32))) := by
  classical
  obtain ⟨N, hN⟩ := exists_card_bound_separated_closedBall
    («E» := EuclideanSpace ℝ (Fin d)) 4 (δ := (1 / 32 : ℝ≥0)) (by norm_num)
  refine ⟨N, ?_⟩
  intro a r hr
  let P (m : ℕ) : Prop := ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
    (∀ x ∈ S, x ∈ ball a (4 * r)) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r / 16 ≤ dist x y) ∧ S.card = m
  have hbound (S : Finset (EuclideanSpace ℝ (Fin d)))
      (hS : ∀ x ∈ S, x ∈ ball a (4 * r))
      (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r / 16 ≤ dist x y) : S.card ≤ N := by
    apply hN a r hr S
    · intro x hx
      exact (show dist x a < 4 * r from hS x hx).le
    · intro x hx y hy hxy
      have hd := hsep x hx y hy hxy
      change (1 / 32 : ℝ) * r < dist x y
      linarith only [hd, hr]
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨S, hS, hsep, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
  refine ⟨S, hS, ?_, hbound S hS hsep, ?_⟩
  · intro z hz
    by_contra hnot
    push Not at hnot
    have hnotS : z ∉ S := by
      intro hzS
      exact hnot z hzS (mem_ball_self (by positivity : (0 : ℝ) < r / 16))
    have hinsert : ∀ x ∈ insert z S, x ∈ ball a (4 * r) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hz
      · exact hS x hx
    have hsepinsert : ∀ x ∈ insert z S, ∀ y ∈ insert z S, x ≠ y → r / 16 ≤ dist x y := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxeq | hxS
      · subst x
        rcases Finset.mem_insert.mp hy with hyeq | hyS
        · exact (hxy hyeq.symm).elim
        · exact le_of_not_gt (hnot y hyS)
      · rcases Finset.mem_insert.mp hy with hyeq | hyS
        · subst y
          rw [dist_comm]
          exact le_of_not_gt (hnot x hxS)
        · exact hsep x hxS y hyS hxy
    have hmax := Nat.le_findGreatest (P := P) (hbound (insert z S) hinsert hsepinsert)
      (show P (insert z S).card from ⟨insert z S, hinsert, hsepinsert, rfl⟩)
    rw [Finset.card_insert_of_notMem hnotS, hcard] at hmax
    omega
  · intro x hx y hy hxy
    apply ball_disjoint_ball
    have hd := hsep x hx y hy hxy
    linarith only [hd]

/-- The cardinality is chosen from dimension alone, before the gap, total energy,
actual map, target dimension and parent radius. The retained fixed child radius
is exactly `r/16` on the enlarged parent `B_(4r)`, with disjoint open half-child balls.
Symmetry is assumed at `B_(8r)`, supplied by original (f1) at scale `2r`. -/
theorem exists_fixed_radius_energy_drop_cover_of_symmetry
    (d : ℕ) :
    ∃ N : ℕ, ∀ {Λ β : ℝ}, 0 ≤ Λ → 0 < β → ∃ η > 0,
      ∀ (n k : ℕ) (o : EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      ∀ (a : EuclideanSpace ℝ (Fin d)), a ∈ ball o 4 →
      ∀ {r δ M : ℝ}, 0 < r → r ≤ 1 / 8 → δ ≤ η →
      IsQuantitativelySymmetric hu k δ a (8 * r) →
      regularizedDirichletEnergy hu a r < M - β / 2 →
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        (∀ x ∈ S, x ∈ ball a (4 * r)) ∧
        (∀ z ∈ ball a (4 * r), ∃ x ∈ S, z ∈ ball x (r / 16)) ∧
        S.card ≤ N ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (ball x (r / 32)) (ball y (r / 32))) ∧
        (∀ j : ℕ, ∑ _x ∈ S, (r / 16) ^ j ≤ N * r ^ j) ∧
        ∀ x ∈ S, ball x (20 * (r / 16)) ⊆ ball o 20 ∧
          sSup ((fun y => regularizedDirichletEnergy hu y (16 * (r / 16))) ''
            ball x (r / 16)) < M - β / 8 := by
  classical
  obtain ⟨N, hcover⟩ := finite_fixed_ratio_cover d
  refine ⟨N, ?_⟩
  intro Λ β hΛ hβ
  obtain ⟨η, hη, hgap⟩ := exists_symmetry_tolerance_energy_gap_on_ball_rescaled d
    (A := 6) (R := 8) (by norm_num) (by norm_num) hΛ hβ
  refine ⟨η, hη, ?_⟩
  intro n k o u hu h henergy a ha r δ M hr hr8 hδ hsym hcenter
  have htwo := hgap n k o u hu h henergy a ha hr
    (by linarith only [hr8] : r * 8 ≤ 1) hδ hsym hcenter
  obtain ⟨S, hS, hcov, hcard, hdisj⟩ := hcover a hr
  refine ⟨S, hS, hcov, hcard, hdisj, ?_, ?_⟩
  · intro j
    have hp : (r / 16) ^ j ≤ r ^ j := pow_le_pow_left₀ (by positivity) (by linarith only [hr]) j
    calc
      (∑ _x ∈ S, (r / 16) ^ j) ≤ ∑ _x ∈ S, r ^ j := Finset.sum_le_sum fun _ _ => hp
      _ = (S.card : ℝ) * r ^ j := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * r ^ j := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hr.le j)
  · intro x hx
    have hxa : dist x a < 4 * r := hS x hx
    refine ⟨?_, ?_⟩
    · apply ball_subset_ball'
      have hao : dist a o < 4 := ha
      have htri := dist_triangle x a o
      linarith only [hxa, hao, htri, hr8]
    · have hne : ((fun y => regularizedDirichletEnergy hu y (16 * (r / 16))) ''
          ball x (r / 16)).Nonempty := (nonempty_ball.mpr (by positivity)).image _
      have hsup : sSup ((fun y => regularizedDirichletEnergy hu y (16 * (r / 16))) ''
          ball x (r / 16)) ≤ M - β / 4 := by
        apply csSup_le hne
        rintro v ⟨y, hy, rfl⟩
        have hya : y ∈ ball a (6 * r) := by
          have hyx : dist y x < r / 16 := hy
          have htri := dist_triangle y x a
          change dist y a < 6 * r
          linarith only [hyx, hxa, htri, hr]
        simpa only [show 16 * (r / 16) = r by ring] using (htwo y hya).le
      exact hsup.trans_lt (by linarith only [hβ])


section OriginalSourcePointGap
variable {o : EuclideanSpace ℝ (Fin d)}

/-- A low energy at a positive interior scale supplies a genuine whole-ball
strict energy gap, with explicit relative radius and original source. -/
theorem IsDomainStationary.small_ball_energy_sup_lt_of_original_source_gap
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu) {Λ M ξ q : ℝ} {y : E}
    (henergy : (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ)
    (hy : y ∈ ball o 4) (hq : 0 < q) (hq8 : q ≤ 1 / 8) (hξ : 0 < ξ)
    (hgap : regularizedDirichletEnergy hu y q ≤ M - 2 * ξ) :
    let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
    let ρ := min (1 / 32 : ℝ) (ξ / (8 * (Λloc + 1)))
    0 < q * ρ ∧ q * ρ ≤ q / 32 ∧
      ball y (20 * (q * ρ)) ⊆ ball o 20 ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * (q * ρ))) ''
        ball y (q * ρ)) < M - ξ := by
  let Λloc := (20 : ℝ) ^ ((d : ℝ) - 2) * (4 : ℝ) ^ (2 - (d : ℝ)) * Λ
  let ρ := min (1 / 32 : ℝ) (ξ / (8 * (Λloc + 1)))
  have h4 : ball y 4 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hyo : dist y o < 4 := hy
    linarith only [hyo]
  have h20q : q * 20 ≤ (4 : ℝ) := by linarith only [hq8]
  let T : E → E := fun z => y + q • z
  have hpull : ball (0 : E) 20 ⊆ T ⁻¹' ball o 20 :=
    ball_subset_blowup_domain y h4 hq h20q
  let hv (j : Fin n) := ((hu j).compAddSmul y hq.ne').restrict isOpen_ball hpull
  have hstat : IsDomainStationary hv :=
    (h.compAddSmul y hq.ne').restrict (measurableSet_ball.preimage (by fun_prop))
      isOpen_ball hpull
  have hint : (∫ z in ball y 4, weakEnergyDensity hu z) ≤ Λ :=
    (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Filter.Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Filter.Eventually.of_forall h4)).trans henergy
  have hscaled : scaledDirichletEnergy hu y 4 ≤ (4 : ℝ) ^ (2 - (d : ℝ)) * Λ :=
    mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (by norm_num) _)
  have henergyv : (∫ z in ball (0 : E) 20, weakEnergyDensity hv z) ≤ Λloc := by
    have hh := h.integral_weakEnergyDensity_blowup_le measurableSet_ball y
      (by norm_num : (0 : ℝ) < 4) h4 hq (by norm_num : (0 : ℝ) < 20) h20q
    exact hh.trans (by
      simpa only [Λloc, mul_assoc] using
        mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 20) _))
  have htheta : regularizedDirichletEnergy hv 0 1 = regularizedDirichletEnergy hu y q := by
    have hh := regularizedDirichletEnergy_restrict_compAddSmul measurableSet_ball hu y hq
      isOpen_ball hpull (0 : E) (by norm_num : (0 : ℝ) < 1)
      (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 20))
    change regularizedDirichletEnergy hv 0 1 =
      regularizedDirichletEnergy hu (y + q • (0 : E)) (q * 1) at hh
    simpa only [smul_zero, add_zero, mul_one] using hh
  obtain ⟨hρ, hsource, hgapv⟩ := hstat.small_ball_energy_sup_lt_of_unit_gap hξ henergyv
    (mem_ball_self (by norm_num : (0 : ℝ) < 1)) (by rwa [htheta])
  change 0 < ρ at hρ
  change ball (0 : E) (20 * ρ) ⊆ ball 0 20 at hsource
  change sSup ((fun z => regularizedDirichletEnergy hv z (16 * ρ)) ''
    ball (0 : E) ρ) < M - ξ at hgapv
  have hρ32 : ρ ≤ 1 / 32 := min_le_left _ _
  have hqueries (z : E) (hz : z ∈ ball (0 : E) ρ) :
      ball z (16 * ρ) ⊆ ball (0 : E) 20 := by
    apply Set.Subset.trans ?_ hsource
    apply ball_subset_ball'
    have hz0 : dist z 0 < ρ := hz
    linarith only [hz0, hρ]
  have hsup := sSup_regularizedDirichletEnergy_restrict_compAddSmul
    measurableSet_ball hu y hq isOpen_ball hpull (0 : E) ρ
    (mul_pos (by norm_num : (0 : ℝ) < 16) hρ) hqueries
  change sSup ((fun z => regularizedDirichletEnergy hv z (16 * ρ)) '' ball (0 : E) ρ) =
    sSup ((fun z => regularizedDirichletEnergy hu z (q * (16 * ρ))) ''
      ball (y + q • (0 : E)) (q * ρ)) at hsup
  rw [hsup] at hgapv
  dsimp only
  change 0 < q * ρ ∧ q * ρ ≤ q / 32 ∧ _
  refine ⟨mul_pos hq hρ, ?_, ?_, ?_⟩
  · simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hρ32 hq.le
  · intro z hz
    let w : E := q⁻¹ • (z - y)
    have hwT : T w = z := by
      simp only [T, w, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
      abel
    have hw : w ∈ ball (0 : E) (20 * ρ) := by
      rw [← Metric.preimage_add_smul_ball y (0 : E) hq (20 * ρ)]
      change T w ∈ ball (y + q • (0 : E)) (q * (20 * ρ))
      simpa only [hwT, smul_zero, add_zero,
        show q * (20 * ρ) = 20 * (q * ρ) by ring] using hz
    have hh := hpull (hsource hw)
    simpa only [Set.mem_preimage, hwT] using hh
  · simpa only [smul_zero, add_zero, show q * (16 * ρ) = 16 * (q * ρ) by ring]
      using hgapv

end OriginalSourcePointGap

end DeGiorgi
