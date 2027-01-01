/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.QuantitativeLinearIndependence
import HarmonicMaps.QuantitativeStratification.EnergySymmetry
/-!
# Quantitative cone splitting for genuine weak maps

Actual radial averages on one common ball at quantitatively independent
centers control tangential energy on their actual span. The perpendicular
radial comparison then gives full quantitative symmetry. The previous
larger-ball symmetry API is a thin wrapper around this shared proof.
The common-ball primary needs neither boundedness of the whole source nor
stationarity. The original larger-ball statements retain their constants.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `d:general_position` and
`t:quant_cone_splitting`, snapshot `received-2026-10-23`.
-/
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem radial_average_le_of_zero_symmetry
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hΩb : Bornology.IsBounded Ω) {ε R : ℝ} {a b : E}
    (h : IsQuantitativelySymmetric hu 0 ε b R)
    (hball : Metric.ball a 1 ⊆ Metric.ball b R) :
    (⨍ y in Metric.ball a 1, ‖weakDifferential hu y (y - b)‖ ^ 2) ≤ R ^ d * ε := by
  have hi := ((memLp_weakDifferential_apply_sub hu hΩb b).mono_measure
    (Measure.restrict_mono h.2.1 le_rfl)).norm.integrable_sq
  have hh := average_ball_le_mul_average_ball_of_subset volume a b
    (by norm_num : (0 : ℝ) < 1) hball hi (Eventually.of_forall fun y => sq_nonneg _)
  simp only [div_one, finrank_euclideanSpace_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((isQuantitativelySymmetric_zero_iff hu ε b R).mp h).2.2.le (pow_nonneg h.1.le d))

private theorem directional_average_le_radial
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (a b : E) (hball : Metric.ball a 1 ⊆ Ω) :
    (⨍ y in Metric.ball a 1, ‖weakDifferential hu y (b - a)‖ ^ 2) ≤
      2 * (⨍ y in Metric.ball a 1, ‖weakDifferential hu y (y - a)‖ ^ 2) +
      2 * (⨍ y in Metric.ball a 1, ‖weakDifferential hu y (y - b)‖ ^ 2) := by
  have hlocal : MemLp (fun y => weakDifferential hu y (y - a)) 2
      (volume.restrict (Metric.ball a 1)) := by
    simpa only [ContinuousLinearMap.id_apply] using
      memLp_weakDifferential_apply_linear_sub_on_ball hu a hball
        (ContinuousLinearMap.id ℝ E)
  have hi (c : E) : IntegrableOn (fun y => ‖weakDifferential hu y (y - c)‖ ^ 2)
      (Metric.ball a 1) := by
    have hconst := (memLp_weakDifferential_apply hu (a - c)).mono_measure
      (Measure.restrict_mono hball le_rfl)
    have hsum := hlocal.add hconst
    have heq : (fun y => weakDifferential hu y (y - a) +
        weakDifferential hu y (a - c)) = fun y => weakDifferential hu y (y - c) := by
      funext y
      rw [← map_add]
      congr 1
      abel
    change MemLp (fun y => weakDifferential hu y (y - a) +
      weakDifferential hu y (a - c)) 2 (volume.restrict (Metric.ball a 1)) at hsum
    rw [heq] at hsum
    exact hsum.norm.integrable_sq
  have hd := ((memLp_weakDifferential_apply hu (b - a)).mono_measure
    (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
  have he := average_add ((hi a).const_mul 2) ((hi b).const_mul 2)
  simp only [Pi.add_apply, average_const_mul] at he
  rw [← he]
  apply average_mono_ae hd (((hi a).const_mul 2).add ((hi b).const_mul 2))
  apply Eventually.of_forall
  intro y
  have hv : b - a = (y - a) - (y - b) := by abel
  change ‖weakDifferential hu y (b - a)‖ ^ 2 ≤
    2 * ‖weakDifferential hu y (y - a)‖ ^ 2 + 2 * ‖weakDifferential hu y (y - b)‖ ^ 2
  rw [hv, map_sub]
  nlinarith only [norm_sub_sq_real (weakDifferential hu y (y - a))
    (weakDifferential hu y (y - b)), norm_add_sq_real (weakDifferential hu y (y - a))
    (weakDifferential hu y (y - b)),
    sq_nonneg ‖weakDifferential hu y (y - a) + weakDifferential hu y (y - b)‖]

/-- A uniform dimensional constant for the radial-center cone-splitting estimate. -/
def coneSplittingConstant (d : ℕ) (τ M R : ℝ) : ℝ :=
  (12 * (d : ℝ) ^ 2 * (1 + 2 / τ ^ 2 * ((d : ℝ) ^ 2 * M ^ 2 + 1)) ^ d + 3) * R ^ d

theorem coneSplittingConstant_pos (d : ℕ) (τ M : ℝ) {R : ℝ} (hR : 0 < R) :
    0 < coneSplittingConstant d τ M R := by
  unfold coneSplittingConstant
  positivity

/-- Actual radial averages on one common unit ball control the score on the
span of the separated centers, for the same weak witness. A positive budget
supplies the strict tolerance slack; no symmetry or stationarity is assumed. -/
theorem weakSymmetryEnergy_span_lt_of_common_ball_radial_bounds
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    {k : ℕ} (a : E) (b : Fin k → E) {τ M ν : ℝ}
    (hτ : 0 < τ) (hν : 0 < ν) (hball : Metric.ball a 1 ⊆ Ω)
    (hb : ∀ i, ‖b i - a‖ ≤ M)
    (hsep : ∀ i, τ ≤ Metric.infDist (b i - a)
      (Submodule.span ℝ ((fun j => b j - a) '' Set.Iio i) : Set E))
    (hrad : (⨍ y in Metric.ball a 1, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤ ν)
    (hcenters : ∀ i,
      (⨍ y in Metric.ball a 1, ‖weakDifferential hu y (y - b i)‖ ^ 2) ≤ ν) :
    weakSymmetryEnergy hu (Submodule.span ℝ (Set.range (fun i => b i - a))) a 1 <
      coneSplittingConstant d τ M 1 * ν := by
  let v := fun i => b i - a
  let L := Submodule.span ℝ (Set.range v)
  let B (q : ℕ) : ℝ := 1 + 2 / τ ^ 2 * ((q : ℝ) ^ 2 * M ^ 2 + 1)
  have hB (q : ℕ) : 1 ≤ B q := by
    dsimp only [B]
    exact le_add_of_nonneg_right (by positivity)
  have hB0 (q : ℕ) : 0 ≤ B q := zero_le_one.trans (hB q)
  have hBd : 0 ≤ B d := hB0 d
  have hdir (i : Fin k) : (⨍ y in Metric.ball a 1, ‖weakDifferential hu y (v i)‖ ^ 2) ≤
      4 * ν := by
    have hh := directional_average_le_radial hu a (b i) hball
    have hc := hcenters i
    dsimp only [v]
    linarith
  have hdim : Module.finrank ℝ L = k := finrank_span_eq_of_separation v hτ hsep
  have hk : k ≤ d := by
    rw [← hdim]
    simpa only [finrank_euclideanSpace_fin] using L.finrank_le
  have hcoeff : (k : ℝ) * B k ^ k ≤ (d : ℝ) * B d ^ d := by
    have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
    apply mul_le_mul hk'
    · apply (pow_le_pow_left₀ (hB0 k) ?_ k).trans (pow_le_pow_right₀ (hB d) hk)
      dsimp only [B]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 2) (sq_nonneg M)) le_rfl) (by positivity))
    · exact pow_nonneg (hB0 k) k
    · exact Nat.cast_nonneg d
  have ht : (⨍ y in Metric.ball a 1, weakTangentialEnergyDensity hu L y) ≤
      4 * (d : ℝ) ^ 2 * B d ^ d * ν := by
    have hi (i : Fin k) := ((memLp_weakDifferential_apply hu (v i)).mono_measure
      (Measure.restrict_mono hball le_rfl)).norm.integrable_sq
    have hs := average_finsetSum (s := Finset.univ) (fun i _ => hi i)
    simp only [Finset.sum_apply] at hs
    have hpoint : (⨍ y in Metric.ball a 1, weakTangentialEnergyDensity hu L y) ≤
        ((k : ℝ) * B k ^ k) * ⨍ y in Metric.ball a 1, ∑ i, ‖weakDifferential hu y (v i)‖ ^ 2 := by
      rw [← average_const_mul]
      apply average_mono_ae ((integrable_weakTangentialEnergyDensity hu L).mono_set hball)
        ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
      exact Eventually.of_forall fun y =>
        (weakDifferential hu y).hilbertSchmidtInner_restrict_span_le_of_separation v hτ hb hsep
    rw [hs] at hpoint
    have hsum : (∑ i, ⨍ y in Metric.ball a 1, ‖weakDifferential hu y (v i)‖ ^ 2) ≤
        (k : ℝ) * (4 * ν) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdir i)
    have hsum0 : 0 ≤ ∑ i, ⨍ y in Metric.ball a 1, ‖weakDifferential hu y (v i)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => average_nonneg fun y => sq_nonneg _
    have hh := hpoint.trans (mul_le_mul hcoeff hsum hsum0 (by positivity))
    have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
    calc
      _ ≤ ((d : ℝ) * B d ^ d) * ((k : ℝ) * (4 * ν)) := hh
      _ ≤ ((d : ℝ) * B d ^ d) * ((d : ℝ) * (4 * ν)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk' (by positivity)) (by positivity)
      _ = _ := by ring
  have hs := weakSymmetryEnergy_le_tangential_add_radial hu L a hball
  norm_num only [one_pow, mul_one] at hs
  unfold coneSplittingConstant
  simp only [one_pow, mul_one]
  dsimp only [B] at ht
  nlinarith only [hs, ht, hrad, hν]

/-- Radial symmetry at separated centers controls the score on their actual span. -/
theorem weakSymmetryEnergy_span_lt_of_radial_centers
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hΩb : Bornology.IsBounded Ω) {k : ℕ} (a : E) (b : Fin k → E)
    {τ M R ε : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M) (hR : 1 + M ≤ R)
    (hb : ∀ i, ‖b i - a‖ ≤ M)
    (hsep : ∀ i, τ ≤ Metric.infDist (b i - a)
      (Submodule.span ℝ ((fun j => b j - a) '' Set.Iio i) : Set E))
    (hbase : IsQuantitativelySymmetric hu 0 ε a R)
    (hcenters : ∀ i, IsQuantitativelySymmetric hu 0 ε (b i) R) :
    weakSymmetryEnergy hu (Submodule.span ℝ (Set.range (fun i => b i - a))) a 1 <
      coneSplittingConstant d τ M R * ε := by
  have hball : Metric.ball a 1 ⊆ Ω :=
    (Metric.ball_subset_ball (by linarith : (1 : ℝ) ≤ R)).trans hbase.2.1
  have hcontain (i : Fin k) : Metric.ball a 1 ⊆ Metric.ball (b i) R := by
    apply Metric.ball_subset_ball'
    have hh := hb i
    rw [dist_comm, dist_eq_norm]
    linarith
  have hrad := radial_average_le_of_zero_symmetry hΩb hbase
    (Metric.ball_subset_ball (by linarith : (1 : ℝ) ≤ R))
  have hradCenters (i : Fin k) :
      (⨍ y in Metric.ball a 1, ‖weakDifferential hu y (y - b i)‖ ^ 2) ≤ R ^ d * ε :=
    radial_average_le_of_zero_symmetry hΩb (hcenters i) (hcontain i)
  have hbudget : 0 < R ^ d * ε :=
    mul_pos (pow_pos hbase.1 d) hbase.tolerance_pos
  have hspan := weakSymmetryEnergy_span_lt_of_common_ball_radial_bounds
    a b hτ hbudget hball hb hsep hrad hradCenters
  simpa only [coneSplittingConstant, one_pow, mul_one, mul_assoc] using hspan

/-- Approximate radial symmetry at separated centers gives higher-dimensional symmetry. -/
theorem IsQuantitativelySymmetric.cone_splitting
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hΩb : Bornology.IsBounded Ω) {k : ℕ} (a : E) (b : Fin k → E)
    {τ M R ε : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M) (hR : 1 + M ≤ R)
    (hb : ∀ i, ‖b i - a‖ ≤ M)
    (hsep : ∀ i, τ ≤ Metric.infDist (b i - a)
      (Submodule.span ℝ ((fun j => b j - a) '' Set.Iio i) : Set E))
    (hbase : IsQuantitativelySymmetric hu 0 ε a R)
    (hcenters : ∀ i, IsQuantitativelySymmetric hu 0 ε (b i) R) :
    IsQuantitativelySymmetric hu k (coneSplittingConstant d τ M R * ε) a 1 := by
  refine ⟨by norm_num, (Metric.ball_subset_ball (by linarith : (1 : ℝ) ≤ R)).trans hbase.2.1,
    Submodule.span ℝ (Set.range (fun i => b i - a)),
    finrank_span_eq_of_separation _ hτ hsep, ?_⟩
  exact weakSymmetryEnergy_span_lt_of_radial_centers hΩb a b hτ hM hR hb hsep hbase hcenters

/-- The manuscript's origin-based cone-splitting theorem, with constants chosen uniformly. -/
theorem exists_quantitative_cone_splitting_constant (d : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω), Bornology.IsBounded Ω →
      ∀ {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin d)) {ε : ℝ},
      (∀ i, b i ∈ Metric.ball 0 1) →
      (∀ i, τ < Metric.infDist (b i) (Submodule.span ℝ (b '' Set.Iio i) :
        Set (EuclideanSpace ℝ (Fin d)))) →
      IsQuantitativelySymmetric hu 0 ε 0 3 →
      (∀ i, IsQuantitativelySymmetric hu 0 ε (b i) 3) →
      IsQuantitativelySymmetric hu k (C * ε) 0 1 := by
  refine ⟨coneSplittingConstant d τ 1 3,
    coneSplittingConstant_pos d τ 1 (by norm_num), ?_⟩
  intro n Ω u hu hΩb k b ε hb hsep hbase hcenters
  apply hbase.cone_splitting hΩb 0 b hτ (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 + 1 : ℝ) ≤ 3)
  · intro i
    simpa only [sub_zero] using (show ‖b i‖ < 1 by
      simpa only [Metric.mem_ball, dist_zero_right] using hb i).le
  · intro i
    simpa only [sub_zero] using (hsep i).le
  · exact hcenters
end DeGiorgi
