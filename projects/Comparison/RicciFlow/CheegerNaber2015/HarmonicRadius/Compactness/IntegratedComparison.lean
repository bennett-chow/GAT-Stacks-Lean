/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.FluxEnergy
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.ScalarFluxBounds

/-! # An interior L² estimate for differences of coordinate gradients -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {n : ℕ} {U S K : Set (Coordinates n)}

theorem setIntegral_gradient_difference_sq_le
    {a b : ModelIndex n → ModelIndex n → Coordinates n → ℝ} {u v χ : Coordinates n → ℝ}
    {J K₀ P D η ε B : ℝ} (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (hη : 0 ≤ η) (hε : 0 ≤ ε) (ha : ScalarFluxBounds a u U J K₀ P B)
    (hb : ScalarFluxBounds b v U J K₀ P B) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hSK : S ⊆ K) (hSm : MeasurableSet S)
    (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K) (hχr : ∀ x ∈ K, χ x ∈ Icc (0 : ℝ) 1)
    (hχS : ∀ x ∈ S, χ x = 1) (hχD : ∀ x ∈ K, ∀ i, |partialDeriv i χ x| ≤ D)
    (huv : ∀ x ∈ K, |u x - v x| ≤ ε) (hab : ∀ x ∈ K, ∀ i j, |a i j x - b i j x| ≤ η) :
    ∫ x in S, ∑ i : ModelIndex n, (partialDeriv i u x - partialDeriv i v x) ^ 2 ≤
      B * fluxTestError n J K₀ P D η ε * volume.real K := by
  let w := fun x => u x - v x
  let Y := fun i x => coordinateFlux a u i x - coordinateFlux b v i x
  let F := fun i x => χ x * w x * Y i x
  let W (x : Coordinates n) := ∑ i : ModelIndex n, partialDeriv i w x ^ 2
  let T := fluxTestError n J K₀ P D η ε
  have hw : ContDiffOn ℝ ∞ w U := ha.scalar_smooth.sub hb.scalar_smooth
  have hYa := contDiffOn_coordinateFlux hU ha.coefficient_smooth ha.scalar_smooth
  have hYb := contDiffOn_coordinateFlux hU hb.coefficient_smooth hb.scalar_smooth
  have hY (i) : ContDiffOn ℝ ∞ (Y i) U := (hYa i).sub (hYb i)
  have hF (i) : ContDiffOn ℝ ∞ (F i) U := (hχ.contDiffOn.mul hw).mul (hY i)
  have hW : ContDiffOn ℝ ∞ W U := ContDiffOn.sum fun i _ => (contDiffOn_partialDeriv hU hw i).pow 2
  have hdiv : ContDiffOn ℝ ∞ (coordinateDiv F) U :=
    ContDiffOn.sum fun i _ => contDiffOn_partialDeriv hU (hF i) i
  have hI : IntegrableOn (fun x => χ x * W x) K :=
    ((hχ.contDiffOn.mul hW).continuousOn.mono hKU).integrableOn_compact hK
  have hDInt : IntegrableOn (coordinateDiv F) K :=
    (hdiv.continuousOn.mono hKU).integrableOn_compact hK
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hd (x : Coordinates n) (hx : x ∈ U) (i) :
      partialDeriv i w x = partialDeriv i u x - partialDeriv i v x :=
    partialDeriv_sub ((ha.scalar_smooth.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((hb.scalar_smooth.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) i
  have hbound (x) (hx : x ∈ K) : χ x * W x ≤ B * (coordinateDiv F x + T) :=
    pointwise_flux_energy_comparison hB hK₀ hJ hD hη hε (hχr _ hx) (hχ.differentiable (by simp) x)
      ((ha.scalar_smooth.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp))
      ((hb.scalar_smooth.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp))
      (fun i => ((hYa i).contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp))
      (fun i => ((hYb i).contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp))
      (hχD x hx) (ha.coefficient_bound _ (hKU hx)) (hb.coefficient_bound _ (hKU hx))
      (ha.gradient_bound _ (hKU hx)) (hb.gradient_bound _ (hKU hx))
      (ha.divergence_bound _ (hKU hx)) (hb.divergence_bound _ (hKU hx))
      (huv _ hx) (hab _ hx) (ha.coercive _ (hKU hx))
  have hmul : (∫ x in K, χ x * W x) ≤ ∫ x in K, B * (coordinateDiv F x + T) :=
    integral_mono_ae hI ((hDInt.add (integrable_const T)).const_mul B)
      ((ae_restrict_mem hK.measurableSet).mono fun x hx => hbound x hx)
  have hzero : ∫ x in K, coordinateDiv F x = 0 :=
    setIntegral_coordinateDiv_cutoff_product hU hK hKU hχ hχK hw hY
  calc
    _ = ∫ x in S, χ x * W x := by
      apply setIntegral_congr_fun hSm
      intro x hx
      simp only [hχS x hx, one_mul, W, fun i => hd x (hKU (hSK hx)) i]
    _ ≤ ∫ x in K, χ x * W x :=
      setIntegral_mono_set hI ((ae_restrict_mem hK.measurableSet).mono fun x hx =>
        mul_nonneg (hχr _ hx).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (Filter.Eventually.of_forall hSK)
    _ ≤ ∫ x in K, B * (coordinateDiv F x + T) := hmul
    _ = _ := by
      rw [integral_const_mul, integral_add hDInt (integrable_const T), hzero, zero_add,
        integral_const]
      simp [Measure.real, T]
      ring

end DifferentialGeometry.HarmonicRadius
