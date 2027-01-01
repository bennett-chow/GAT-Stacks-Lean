/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.QuantitativeDifferentiation
import HarmonicMaps.MeasureTheory.Average
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.QuantitativeStratification.Strata

/-!
# Definite-scale symmetry along the same plane at every nearby point

The radial scale is chosen first, then the tangential
budget, before the target, map, source, rank, or plane. The original-source
adapter derives its rescaled energy budget from stationary monotonicity.

Source: Chow--Jiang--Naber, Chapter4 `c:k_sym_definite_scale` and Chapter9
Step2 after `t:annular_decomposition`, working revision 2026-10-27-v114.
-/

section

open MeasureTheory Set Filter Metric
noncomputable section
namespace DeGiorgi

/-- Small actual tangential energy on B2 gives symmetry along the same plane
at every point of B1. Both ends of the scale window are uniform, and the
selected doubled ball remains in the original source. -/
theorem exists_uniform_same_plane_symmetry_scale_of_tangential_energy
    (d : ℕ) (hd : 0 < d) (Λ ε Rmax : ℝ) (hε : 0 < ε)
    (hRmax : 0 < Rmax) (hRmaxHalf : Rmax ≤ 1 / 2) :
    ∃ σ > (0 : ℝ), ∃ δ > (0 : ℝ), σ ≤ Rmax ∧
      ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω),
        IsDomainStationary hu → MeasurableSet Ω → Bornology.IsBounded Ω →
        ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆ Ω →
        (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ →
        ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
          (⨍ y in ball 0 2, weakTangentialEnergyDensity hu P y) < δ →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            ∃ s ∈ Icc σ Rmax, ball x (2 * s) ⊆ Ω ∧
              weakSymmetryEnergy hu P x s < ε := by
  let η : ℝ := ε / 8
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨σ, hσ, hσhalf, hgood⟩ :=
    exists_uniform_radial_symmetry_scale_below d hd Λ η Rmax hη hRmax
  let W : ℝ := (2 / σ) ^ d
  have hW : 0 < W := by dsimp only [W]; positivity
  let δ : ℝ := (ε / 8) / W
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨σ, hσ, δ, hδ, hσhalf.trans (by linarith), ?_⟩
  intro n Ω u hu hstat hΩ hΩb houter henergy P hsmall x hx
  have hx0 : dist x 0 < 1 := hx
  have hballMax : ball x Rmax ⊆ Ω := by
    apply Set.Subset.trans ?_ houter
    apply ball_subset_ball'
    linarith only [hx0, hRmaxHalf]
  obtain ⟨s, hsσ, hsouter, hsrad⟩ := hgood hu hstat hΩ hΩb henergy x hballMax
  have hs : 0 < s := hσ.trans_le hsσ.1
  have hs1 : s ≤ 1 := by linarith only [hsσ.2, hRmaxHalf]
  have hcontain : ball x s ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    apply ball_subset_ball'
    linarith only [hx0, hs1]
  obtain ⟨_, hinner, hrad⟩ := (isQuantitativelySymmetric_zero_iff hu η x s).mp hsrad
  have haverage := average_ball_le_mul_average_ball_of_subset volume x 0 hs hcontain
    ((integrable_weakTangentialEnergyDensity hu P).mono_set houter)
    (Eventually.of_forall (weakTangentialEnergyDensity_nonneg hu P))
  rw [finrank_euclideanSpace_fin] at haverage
  have hnonneg : 0 ≤ ⨍ y in ball 0 2, weakTangentialEnergyDensity hu P y :=
    average_nonneg (weakTangentialEnergyDensity_nonneg hu P)
  have hlocalNonneg : 0 ≤ ⨍ y in ball x s, weakTangentialEnergyDensity hu P y :=
    average_nonneg (weakTangentialEnergyDensity_nonneg hu P)
  have hratio : 2 / s ≤ 2 / σ :=
    div_le_div_of_nonneg_left (by norm_num) hσ hsσ.1
  have hpow : (2 / s) ^ d ≤ W :=
    pow_le_pow_left₀ (by positivity) hratio d
  have hlocal : (⨍ y in ball x s, weakTangentialEnergyDensity hu P y) < ε / 8 := by
    calc
      _ ≤ (2 / s) ^ d *
          (⨍ y in ball 0 2, weakTangentialEnergyDensity hu P y) := haverage
      _ ≤ W * (⨍ y in ball 0 2, weakTangentialEnergyDensity hu P y) :=
        mul_le_mul_of_nonneg_right hpow hnonneg
      _ < W * δ := mul_lt_mul_of_pos_left hsmall hW
      _ = ε / 8 := mul_div_cancel₀ _ hW.ne'
  have hsSq : s ^ 2 ≤ 1 := by nlinarith only [hs, hs1]
  have htan : s ^ 2 *
      (⨍ y in ball x s, weakTangentialEnergyDensity hu P y) < ε / 8 := by
    calc
      _ ≤ 1 * (⨍ y in ball x s, weakTangentialEnergyDensity hu P y) :=
        mul_le_mul_of_nonneg_right hsSq hlocalNonneg
      _ < ε / 8 := by simpa only [one_mul] using hlocal
  have hscore := weakSymmetryEnergy_le_tangential_add_radial hu P x hinner
  refine ⟨s, hsσ, hsouter, ?_⟩
  dsimp only [η] at hrad
  nlinarith only [hscore, htan, hrad, hε]

/-- A small B2 symmetry score selects one rank-k plane that works at every
nearby center, with the same uniform lower and prescribed upper scales. -/
theorem exists_uniform_same_plane_symmetry_scale_of_symmetry
    (d : ℕ) (hd : 0 < d) (Λ ε Rmax : ℝ) (hε : 0 < ε)
    (hRmax : 0 < Rmax) (hRmaxHalf : Rmax ≤ 1 / 2) :
    ∃ σ > (0 : ℝ), ∃ δ > (0 : ℝ), σ ≤ Rmax ∧
      ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω),
        IsDomainStationary hu → MeasurableSet Ω → Bornology.IsBounded Ω →
        (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ →
        ∀ k : ℕ, IsQuantitativelySymmetric hu k δ 0 2 →
          ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
            ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
              ∃ s ∈ Icc σ Rmax, ball x (2 * s) ⊆ Ω ∧
                weakSymmetryEnergy hu P x s < ε := by
  obtain ⟨σ, hσ, δ, hδ, hσmax, hparameters⟩ :=
    exists_uniform_same_plane_symmetry_scale_of_tangential_energy
      d hd Λ ε Rmax hε hRmax hRmaxHalf
  refine ⟨σ, hσ, δ, hδ, hσmax, ?_⟩
  intro n Ω u hu hstat hΩ hΩb henergy k hsym
  obtain ⟨_, houter, P, hP, hscore⟩ := hsym
  have htan := sq_mul_tangential_average_le_weakSymmetryEnergy hu P 0 houter
  have hnonneg : 0 ≤ ⨍ y in ball 0 2, weakTangentialEnergyDensity hu P y :=
    average_nonneg (weakTangentialEnergyDensity_nonneg hu P)
  have hsmall : (⨍ y in ball 0 2, weakTangentialEnergyDensity hu P y) < δ := by
    nlinarith only [htan, hnonneg, hscore]
  exact ⟨P, hP, hparameters hu hstat hΩ hΩb houter henergy P hsmall⟩

/-- Original-source same-plane transfer on every point of a terminal ball.
The energy budget on its rescaled B2 is derived uniformly from the actual B20
map, including terminal radii up to five. No rescaled energy bound is assumed. -/
theorem exists_original_source_same_plane_symmetry_scale
    (d : ℕ) (hd : 0 < d) (Λ ε Rmax : ℝ) (hε : 0 < ε)
    (hRmax : 0 < Rmax) (hRmaxHalf : Rmax ≤ 1 / 2) :
    ∃ σ > (0 : ℝ), ∃ δ > (0 : ℝ), σ ≤ Rmax ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
        IsDomainStationary hu →
        (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
        ∀ b ∈ ball o 2, ∀ {r : ℝ}, 0 < r → r ≤ 5 →
        ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
          weakSymmetryEnergy hu P b (2 * r) < δ →
          ∀ x ∈ ball b r, ∃ s ∈ Icc (σ * r) (Rmax * r),
            ball x (2 * s) ⊆ ball o 20 ∧ weakSymmetryEnergy hu P x s < ε := by
  obtain ⟨σ, hσ, δ, hδ, hσmax, hparameters⟩ :=
    exists_uniform_same_plane_symmetry_scale_of_tangential_energy
      d hd ((5 : ℝ) ^ (2 - (d : ℝ)) * Λ) ε Rmax hε hRmax hRmaxHalf
  refine ⟨σ, hσ, δ, hδ, hσmax, ?_⟩
  intro n o u hu hstat henergy b hb r hr hr5 P hscore x hx
  have hb10 : ball b 10 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hbo : dist b o < 2 := hb
    linarith only [hbo]
  have hr2 : r * 2 ≤ (10 : ℝ) := by linarith only [hr5]
  have hpull : ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆
      (fun z => b + r • z) ⁻¹' ball o 20 :=
    ball_subset_blowup_domain b hb10 hr hr2
  let hv (j : Fin n) := ((hu j).compAddSmul b hr.ne').restrict isOpen_ball hpull
  have hstatv : IsDomainStationary hv :=
    (hstat.compAddSmul b hr.ne').restrict
      (measurableSet_ball.preimage (by fun_prop)) isOpen_ball hpull
  have hint : (∫ z in ball b 10, weakEnergyDensity hu z) ≤ Λ :=
    (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Eventually.of_forall hb10)).trans henergy
  have houter : scaledDirichletEnergy hu b 10 ≤ (10 : ℝ) ^ (2 - (d : ℝ)) * Λ :=
    mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (by norm_num) _)
  have hcoeff : (2 : ℝ) ^ ((d : ℝ) - 2) * (10 : ℝ) ^ (2 - (d : ℝ)) =
      (5 : ℝ) ^ (2 - (d : ℝ)) := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 5),
      ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (d : ℝ) - 2 + (2 - d) = 0 by ring, Real.rpow_zero, one_mul]
  have henergyv : (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      weakEnergyDensity hv z) ≤ (5 : ℝ) ^ (2 - (d : ℝ)) * Λ := by
    have hblow := hstat.integral_weakEnergyDensity_blowup_le measurableSet_ball b
      (by norm_num : (0 : ℝ) < 10) hb10 hr (by norm_num : (0 : ℝ) < 2) hr2
    apply hblow.trans
    calc
      _ ≤ (2 : ℝ) ^ ((d : ℝ) - 2) * ((10 : ℝ) ^ (2 - (d : ℝ)) * Λ) :=
        mul_le_mul_of_nonneg_left houter (Real.rpow_nonneg (by norm_num) _)
      _ = (5 : ℝ) ^ (2 - (d : ℝ)) * Λ := by rw [← mul_assoc, hcoeff]
  have hscorev : weakSymmetryEnergy hv P 0 2 < δ := by
    rw [weakSymmetryEnergy_restrict,
      weakSymmetryEnergy_compAddSmul hu P b 0 hr 2]
    simpa only [smul_zero, add_zero, mul_comm r 2] using hscore
  have htan := sq_mul_tangential_average_le_weakSymmetryEnergy hv P 0 Subset.rfl
  have hnonneg : 0 ≤ ⨍ y in ball 0 2, weakTangentialEnergyDensity hv P y :=
    average_nonneg (weakTangentialEnergyDensity_nonneg hv P)
  have hsmall : (⨍ y in ball 0 2, weakTangentialEnergyDensity hv P y) < δ := by
    nlinarith only [htan, hnonneg, hscorev]
  let z : EuclideanSpace ℝ (Fin d) := r⁻¹ • (x - b)
  have hcenter : b + r • z = x := by
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_ball_zero_iff]
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div]
    exact (div_lt_one hr).mpr (by simpa only [mem_ball, dist_eq_norm] using hx)
  obtain ⟨s, hs, hsball, hgain⟩ := hparameters hv hstatv
    measurableSet_ball isBounded_ball Subset.rfl henergyv P hsmall z hz
  have hgainOriginal : weakSymmetryEnergy hu P x (r * s) < ε := by
    rw [weakSymmetryEnergy_restrict,
      weakSymmetryEnergy_compAddSmul hu P b z hr s, hcenter] at hgain
    exact hgain
  have hsurj : Function.Surjective
      (fun w : EuclideanSpace ℝ (Fin d) => b + r • w) := by
    intro w
    refine ⟨r⁻¹ • (w - b), ?_⟩
    change b + r • (r⁻¹ • (w - b)) = w
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hball : ball x (2 * (r * s)) ⊆ ball o 20 := by
    apply hsurj.preimage_subset_preimage_iff.mp
    rw [show 2 * (r * s) = r * (2 * s) by ring, ← hcenter,
      Metric.preimage_add_smul_ball b z hr (2 * s)]
    exact hsball.trans hpull
  refine ⟨r * s, ?_, hball, hgainOriginal⟩
  constructor
  · simpa only [mul_comm r σ] using mul_le_mul_of_nonneg_left hs.1 hr.le
  · simpa only [mul_comm r Rmax] using mul_le_mul_of_nonneg_left hs.2 hr.le

end DeGiorgi
end

end

section
/-!
The relative upper radius
is fixed to 1/10 before the map. Even the radius-five higher branch then gives
an original tested scale at most 1/2. This is an actual whole-ball exclusion;
it makes no assertion about carrier attachment or recursive covering.
-/

open MeasureTheory Set Metric
noncomputable section
namespace DeGiorgi

/-- A sufficiently symmetric doubled terminal ball contains no point of the
finite-scale failure set below its uniform relative lower scale. The source
energy budget is the original one, and the selected query scale is below one. -/
theorem exists_original_source_terminal_ball_stratum_exclusion
    (d : ℕ) (hd : 0 < d) (Λ ε : ℝ) (hε : 0 < ε) :
    ∃ σ > (0 : ℝ), ∃ δ > (0 : ℝ), σ ≤ 1 / 10 ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
        IsDomainStationary hu →
        (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
        ∀ b ∈ ball o 2, ∀ {r : ℝ}, 0 < r → r ≤ 5 →
        ∀ k : ℕ, IsQuantitativelySymmetric hu (k + 1) δ b (2 * r) →
          ∀ (A : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ}, t ≤ σ * r →
            Disjoint (ball b r) (quantitativeStratumAtScale hu A k ε t) := by
  obtain ⟨σ, hσ, δ, hδ, hσmax, hparameters⟩ :=
    exists_original_source_same_plane_symmetry_scale d hd Λ ε (1 / 10) hε
      (by norm_num) (by norm_num)
  refine ⟨σ, hσ, δ, hδ, hσmax, ?_⟩
  intro n o u hu hstat henergy b hb r hr hr5 k hsym A t ht
  obtain ⟨_, _, P, hP, hscore⟩ := hsym
  apply Set.disjoint_left.mpr
  intro x hx hfailure
  obtain ⟨s, hs, hsource, hsmall⟩ :=
    hparameters o hu hstat henergy b hb hr hr5 P hscore x hx
  have hspos : 0 < s := (mul_pos hσ hr).trans_le hs.1
  have hs1 : s < 1 := by linarith only [hs.2, hr5]
  have hsymx : IsQuantitativelySymmetric hu (k + 1) ε x s :=
    ⟨hspos, (ball_subset_ball (by linarith only [hspos])).trans hsource, P, hP, hsmall⟩
  exact (not_mem_quantitativeStratumAtScale_of_symmetry A hsymx hspos hs1
    (ht.trans hs.1)) hfailure

end DeGiorgi
end

end
