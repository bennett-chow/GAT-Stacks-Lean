/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.FluxIntegration

/-! # Energy comparison for smooth coordinate equations with bounded flux divergence -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

private theorem abs_sum_le_card_bound {ι : Type*} [Fintype ι] {f : ι → ℝ} {A : ℝ}
    (hf : ∀ i, |f i| ≤ A) : |∑ i, f i| ≤ (Fintype.card ι : ℝ) * A := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hf i).trans_eq
    (by simp))

variable {ι : Type*} [Fintype ι]

theorem coordinate_flux_comparison {a b : ι → ι → ℝ} {u v : ι → ℝ}
    {K J η : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J) (hη : 0 ≤ η)
    (ha : ∀ i j, |a i j| ≤ K) (hb : ∀ i j, |b i j| ≤ K)
    (hu : ∀ i, |u i| ≤ J) (hv : ∀ i, |v i| ≤ J) (hab : ∀ i j, |a i j - b i j| ≤ η) :
    let d := fun i => u i - v i
    let Y := fun i => ∑ j, a i j * u j - ∑ j, b i j * v j
    (∀ i, |Y i| ≤ 2 * (Fintype.card ι) * (K * J)) ∧
      (∑ i, ∑ j, a i j * d i * d j) ≤ (∑ i, d i * Y i) +
        (Fintype.card ι : ℝ) ^ 2 * (2 * J ^ 2) * η := by
  dsimp only
  have hY (g : ι → ι → ℝ) (f : ι → ℝ) (hg : ∀ i j, |g i j| ≤ K) (hf : ∀ i, |f i| ≤ J) (i) :
      |∑ j, g i j * f j| ≤ (Fintype.card ι : ℝ) * (K * J) := by
    apply abs_sum_le_card_bound
    intro j
    rw [abs_mul]
    exact mul_le_mul (hg i j) (hf j) (abs_nonneg _) hK
  have hd (i) : |u i - v i| ≤ 2 * J := by
    exact (abs_sub _ _).trans ((add_le_add (hu i) (hv i)).trans_eq (by ring))
  refine ⟨fun i => (abs_sub _ _).trans ((add_le_add (hY a u ha hu i) (hY b v hb hv i)).trans_eq
    (by ring)), ?_⟩
  let F (i j : ι) := (u i - v i) * ((b i j - a i j) * v j)
  have hF (i j) : |F i j| ≤ (2 * J) * (η * J) := by
    change |_ * (_ * _)| ≤ _
    rw [abs_mul, abs_mul, abs_sub_comm (b i j)]
    exact mul_le_mul (hd i) (mul_le_mul (hab i j) (hv j) (abs_nonneg _) hη)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  have he (i j) : a i j * (u i - v i) * (u j - v j) =
      (u i - v i) * (a i j * u j - b i j * v j) + F i j := by
    dsimp only [F]; ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  apply add_le_add le_rfl
  apply (le_abs_self _).trans
  exact (abs_sum_le_card_bound fun i => abs_sum_le_card_bound (hF i)).trans_eq (by ring)

variable {n : ℕ}

def fluxTestError (n : ℕ) (J K P D η ε : ℝ) :=
  (n : ℝ) ^ 2 * (2 * J ^ 2) * η + ε * (2 * P + n * (D * (2 * n * (K * J))))

/-- The cutoff energy is small when both the scalar values and the principal
coefficients are uniformly close. The divergence and first jets need only be bounded. -/
theorem pointwise_flux_energy_comparison {a b : ModelIndex n → ModelIndex n → Coordinates n → ℝ}
    {u v χ : Coordinates n → ℝ} {x : Coordinates n} {J K P D η ε B : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (hχ : χ x ∈ Icc (0 : ℝ) 1)
    (hχ' : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hYa : ∀ i, DifferentiableAt ℝ (coordinateFlux a u i) x)
    (hYb : ∀ i, DifferentiableAt ℝ (coordinateFlux b v i) x)
    (hgradχ : ∀ i, |partialDeriv i χ x| ≤ D)
    (ha : ∀ i j, |a i j x| ≤ K) (hb : ∀ i j, |b i j x| ≤ K)
    (hgu : ∀ i, |partialDeriv i u x| ≤ J) (hgv : ∀ i, |partialDeriv i v x| ≤ J)
    (hdu : |coordinateDiv (coordinateFlux a u) x| ≤ P)
    (hdv : |coordinateDiv (coordinateFlux b v) x| ≤ P)
    (huv : |u x - v x| ≤ ε) (hab : ∀ i j, |a i j x - b i j x| ≤ η)
    (hell : ∀ d : ModelIndex n → ℝ, ∑ i, d i ^ 2 ≤ B * (∑ i, ∑ j, a i j x * d i * d j)) :
    let w := fun y => u y - v y
    let Y := fun i y => coordinateFlux a u i y - coordinateFlux b v i y
    χ x * (∑ i, partialDeriv i w x ^ 2) ≤
      B * (coordinateDiv (fun i y => χ y * w y * Y i y) x + fluxTestError n J K P D η ε) := by
  dsimp only
  let w := fun y => u y - v y
  let Y := fun i y => coordinateFlux a u i y - coordinateFlux b v i y
  let d (i : ModelIndex n) := partialDeriv i u x - partialDeriv i v x
  let k := (n : ℝ) ^ 2 * (2 * J ^ 2) * η
  let H := 2 * P + n * (D * (2 * n * (K * J)))
  let T := χ x * coordinateDiv Y x + ∑ i, partialDeriv i χ x * Y i x
  have hT : |T| ≤ H := by
    have hdiv : coordinateDiv Y x = coordinateDiv (coordinateFlux a u) x -
        coordinateDiv (coordinateFlux b v) x := by
      simp only [coordinateDiv, Y, partialDeriv_sub (hYa _) (hYb _), Finset.sum_sub_distrib]
    have hcoef := coordinate_flux_comparison hK hJ hη ha hb hgu hgv hab
    have hC : |χ x| ≤ 1 := (abs_of_nonneg hχ.1).trans_le hχ.2
    apply (abs_add_le _ _).trans
    rw [abs_mul, hdiv]
    apply add_le_add _ _
    · apply (mul_le_mul hC ((abs_sub _ _).trans (add_le_add hdu hdv))
        (abs_nonneg _) zero_le_one).trans_eq
      ring
    · have hh := abs_sum_le_card_bound (f := fun i => partialDeriv i χ x * Y i x)
        (fun i => (abs_mul _ _).le.trans (mul_le_mul (hgradχ i) (hcoef.1 i) (abs_nonneg _) hD))
      simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hh
  have hQ := (coordinate_flux_comparison hK hJ hη ha hb hgu hgv hab).2
  have hQ' : (∑ i, ∑ j, a i j x * d i * d j) ≤ ∑ i, d i * Y i x + k := by
    simpa only [ModelIndex, Fintype.card_fin, finrank_euclideanSpace_fin, d, Y, k, coordinateFlux]
      using hQ
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have heq := coordinateDiv_cutoff_product hχ' (show DifferentiableAt ℝ w x from hu.sub hv)
    (Y := Y) (fun i => (hYa i).sub (hYb i))
  have hd (i) : partialDeriv i w x = d i := partialDeriv_sub hu hv i
  simp only [hd] at heq
  change _ = χ x * (∑ i, d i * Y i x) + w x * T at heq
  change χ x * (∑ i, partialDeriv i w x ^ 2) ≤ B * (_ + _)
  simp only [hd]
  have hs := mul_le_mul_of_nonneg_left (hell d) hχ.1
  rw [mul_left_comm] at hs
  apply hs.trans (mul_le_mul_of_nonneg_left _ hB)
  have hp := mul_le_mul_of_nonneg_left hQ' hχ.1
  have hsmall := mul_le_mul_of_nonneg_right hχ.2 hk
  have hw : -(ε * H) ≤ w x * T := (abs_le.mp
    ((abs_mul _ _).le.trans (mul_le_mul huv hT (abs_nonneg _) hε))).1
  change χ x * _ ≤ coordinateDiv (fun i y => χ y * w y * Y i y) x + (k + ε * H)
  rw [heq]
  linarith [show χ x * ((∑ i, d i * Y i x) + k) = χ x * (∑ i, d i * Y i x) + χ x * k by ring]

end DifferentialGeometry.HarmonicRadius
