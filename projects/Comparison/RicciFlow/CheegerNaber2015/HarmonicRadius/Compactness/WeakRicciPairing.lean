/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.CoordinateRicci
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.L2Algebra
import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts

/-! # Testing Ricci curvature using first derivatives of the metric only -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates
variable {n : ℕ} {V U K : Set (Coordinates n)}

def weakRicciPairing (Γ : ConnectionField n) (V : Set (Coordinates n)) (i k : ModelIndex n)
    (φ : Coordinates n → ℝ) : ℝ :=
  ∑ j, (-(∫ x in V, Γ i k j x * partialDeriv j φ x) +
    (∫ x in V, Γ i j j x * partialDeriv k φ x) +
    ∑ l, ((∫ x in V, (φ x * Γ j l j x) * Γ i k l x) -
      ∫ x in V, (φ x * Γ k l j x) * Γ i j l x))

theorem tendsto_weakRicciPairing {Γ : ℕ → ConnectionField n} {G : ConnectionField n}
    (H : ∀ i j k, StrongL2 (volume.restrict V) (fun s => Γ s i j k) (G i j k))
    {φ : Coordinates n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (i k : ModelIndex n) :
    Tendsto (fun s => weakRicciPairing (Γ s) V i k φ) atTop (𝓝 (weakRicciPairing G V i k φ)) := by
  have hd (j) : MemLp (partialDeriv j φ) 2 (volume.restrict V) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (μ := volume) (hφc.fderiv_apply ℝ (modelBasis n j))).restrict V
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hb (x) : |φ x| ≤ max B 0 := by
    by_cases hx : x ∈ tsupport φ
    · exact (hB x hx).trans (le_max_left ..)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact le_max_right ..
  have hmul (a b c l t u) := ((H a b c).fixed_mul
    hφ.continuous.aestronglyMeasurable (Eventually.of_forall hb)).integral_mul (H l t u)
  apply tendsto_finsetSum
  intro j _
  exact (((H i k j).integral_mul (.const (hd j))).neg.add
    ((H i j j).integral_mul (.const (hd k)))).add (tendsto_finsetSum _ fun l _ =>
      (hmul j l j i k l).sub (hmul k l j i j l))

theorem weakRicciPairing_eq_integral {Γ : ConnectionField n} (hU : IsOpen U)
    (hV : IsOpen V) (hK : IsCompact K) (hVK : V ⊆ K) (hKU : K ⊆ U)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U) {φ : Coordinates n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ V)
    (i k : ModelIndex n) :
    weakRicciPairing Γ V i k φ = ∫ x in V, φ x * parameterRicci Γ i k x := by
  have hInt {w : Coordinates n → ℝ} (hw : ContDiffOn ℝ ∞ w U) :
      IntegrableOn (fun x => φ x * w x) V :=
    (((hφ.contDiffOn.mul hw).continuousOn.mono hKU).integrableOn_compact hK).mono_set hVK
  have D (a b c d) := contDiffOn_partialDeriv hU (hΓ a b c) d
  have P (a b c l t u) := (hΓ a b c).mul (hΓ l t u)
  have hd (a b c d) := Analysis.integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn
    (μ := volume) hV (((hΓ a b c).mono (hVK.trans hKU)).of_le (by simp))
    (hφ.of_le (by simp)) hφc hφs (modelBasis n d)
  let W (j : ModelIndex n) (x : Coordinates n) :=
    partialDeriv j (Γ i k j) x - partialDeriv k (Γ i j j) x +
      ∑ l, (Γ j l j x * Γ i k l x - Γ k l j x * Γ i j l x)
  have hW (j) : ContDiffOn ℝ ∞ (W j) U := ((D i k j j).sub (D i j j k)).add (ContDiffOn.sum
    fun l _ => (P j l j i k l).sub (P k l j i j l))
  change _ = ∫ x in V, φ x * ∑ j, W j x
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hInt (hW j)]
  apply Finset.sum_congr rfl
  intro j _
  have hsub (a b c d) :
      (∫ x in V, φ x * partialDeriv d (Γ a b c) x) =
      -(∫ x in V, Γ a b c x * partialDeriv d φ x) := by
    simpa only [partialDeriv, mul_comm, neg_neg] using congrArg Neg.neg (hd a b c d).symm
  simp only [W, mul_add, mul_sub, Finset.mul_sum]
  have hsplit := integral_add ((hInt (D i k j j)).sub (hInt (D i j j k)))
    (integrable_finsetSum Finset.univ (fun l _ =>
      (hInt (P j l j i k l)).sub (hInt (P k l j i j l))))
  simp only [Pi.sub_apply] at hsplit
  have hsum := integral_finsetSum Finset.univ (fun l _ =>
    (hInt (P j l j i k l)).sub (hInt (P k l j i j l)))
  simp only [Pi.sub_apply] at hsum
  rw [hsplit, integral_sub (hInt (D i k j j)) (hInt (D i j j k)), hsub, hsub, hsum]
  simp only [sub_neg_eq_add]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hh := integral_sub (hInt (P j l j i k l)) (hInt (P k l j i j l))
  simpa only [← mul_assoc] using hh.symm

end DifferentialGeometry.HarmonicRadius
