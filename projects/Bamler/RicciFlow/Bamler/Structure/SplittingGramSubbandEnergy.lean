/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity

/-! # Absolute Gram entries on a subband from full squared Gram energy -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every absolute Gram entry on a closed subband is genuinely integrable
and controlled by the full squared Gram energy on the original band.
The original coordinates need only be jointly smooth, not splitting maps. -/
theorem gram_entry_l1_subband_le_sqrt_full_gram_energy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d u v T : ℝ} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsu : s ≤ u) (huv : u ≤ v) (hvd : v ≤ d)
    (hdT : d < T) (hTb : T ≤ b) (p : M)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc s d ×ˢ univ)) (i j : Fin k) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let Gij := fun (i j : Fin k) t x => (g t).inner x
      (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)
    let G := fun t x => ∑ l : Fin k, ∑ m : Fin k, |Gij l m t x| ^ 2
    IntegrableOn (fun t => ∫ x, |Gij i j t x| ∂ν t) (Icc u v) ∧
      (∫ t in u..v, ∫ x, |Gij i j t x| ∂ν t) ≤
        Real.sqrt (v - u) * Real.sqrt (∫ t in s..d, ∫ x, G t x ∂ν t) := by
  classical
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Gij := fun (i j : Fin k) t x => (g t).inner x
    (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
      (if i = j then 1 else 0)
  let G := fun t x => ∑ l : Fin k, ∑ m : Fin k, |Gij l m t x| ^ 2
  have hsd : s ≤ d := hsu.trans (huv.trans hvd)
  have hsub : Icc u v ⊆ Icc s d := Icc_subset_Icc hsu hvd
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hGc (l m : Fin k) : ContinuousOn (Function.uncurry (Gij l m)) (Icc s d ×ˢ univ) :=
    (gradient_pairing_continuousOn_family g hm (y l) (y m) (hy l) (hy m)).sub continuousOn_const
  have hG : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    continuousOn_finsetSum Finset.univ (fun l _ =>
      continuousOn_finsetSum Finset.univ (fun m _ => (hGc l m).abs.pow 2))
  have hmov (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, F t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime F hF
  have hspace (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : Integrable (F t) (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hc : Continuous (F t) := continuousOn_univ.mp
      (hF.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpair (t : ℝ) (x : M) : Gij i j t x ^ 2 ≤ G t x := by
    calc
      _ = |Gij i j t x| ^ 2 := (sq_abs _).symm
      _ ≤ ∑ m : Fin k, |Gij i m t x| ^ 2 :=
        Finset.single_le_sum (fun m _ => sq_nonneg |Gij i m t x|) (Finset.mem_univ j)
      _ ≤ G t x := Finset.single_le_sum
        (fun l _ => Finset.sum_nonneg (fun m _ => sq_nonneg |Gij l m t x|)) (Finset.mem_univ i)
  have hentry : ContinuousOn (Function.uncurry (fun t x => Gij i j t x ^ 2))
      (Icc s d ×ˢ univ) := by
    intro z hz
    exact (hGc i j z hz).pow 2
  have hsquare := hmov (fun t x => Gij i j t x ^ 2) hentry
  have hfull := hmov G hG
  have he : (∫ t in u..v, ∫ x, Gij i j t x ^ 2 ∂ν t) ≤
      ∫ t in s..d, ∫ x, G t x ∂ν t := by
    calc
      _ ≤ ∫ t in u..v, ∫ x, G t x ∂ν t := by
        apply intervalIntegral.integral_mono_on huv
          ((hsquare.mono hsub).intervalIntegrable_of_Icc huv)
          ((hfull.mono hsub).intervalIntegrable_of_Icc huv)
        intro t ht
        exact integral_mono (hspace _ hentry t (hsub ht))
          (hspace G hG t (hsub ht)) (hpair t)
      _ ≤ _ := intervalIntegral.integral_mono_interval hsu huv hvd
        (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x =>
          Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun m _ => sq_nonneg _)))))
        (hfull.intervalIntegrable_of_Icc hsd)
  have hh := abs_product_time_integrable_and_le_sqrt_energies hK hg
    (has.trans hsu) huv (hvd.trans_lt hdT) hTb p (fun _ _ => 1) (Gij i j)
    continuousOn_const ((hGc i j).mono (prod_mono hsub Subset.rfl))
  simp only [one_mul] at hh
  have hOne : (∫ t in u..v, ∫ _x : M, (1 : ℝ) ^ 2 ∂ν t) = v - u := by
    have heq : (∫ t in u..v, ∫ _x : M, (1 : ℝ) ^ 2 ∂ν t) = ∫ _t in u..v, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc s d := hsub (by simpa only [uIcc_of_le huv] using ht)
      let : IsProbabilityMeasure (ν t) :=
        hK.isProbabilityMeasure_conjugate (htime ht').1 (htime ht').2 hTb p
      simp
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using heq
  rw [hOne] at hh
  exact ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he)
    (Real.sqrt_nonneg (v - u)))⟩

end RicciFlow.Bamler.Structure
