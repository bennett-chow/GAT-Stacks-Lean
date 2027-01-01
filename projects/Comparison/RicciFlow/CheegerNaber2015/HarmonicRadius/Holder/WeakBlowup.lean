/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.CompactConvergence
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.FrozenCoefficients

/-! # Passing the rescaled variable-coefficient equation to its entire weak limit -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

theorem integral_frozen_pairing_eq_zero
    {a : ℕ → I → I → E → ℝ} {A : Matrix I I ℝ} {f : ℕ → E → ℝ} {w : E → ℝ}
    (hf : ∀ s, ContDiff ℝ ∞ (f s)) (hw : ContDiff ℝ 1 w)
    (hsm : ∀ K : Set E, IsCompact K → ∀ᶠ s in atTop, ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧
      ∀ i j, ContDiffOn ℝ ∞ (a s i j) U)
    (ha : ∀ i j (K : Set E), IsCompact K →
      TendstoUniformlyOn (fun s => a s i j) (fun _ => A i j) atTop K)
    (hD : ∀ K : Set E, IsCompact K →
      TendstoUniformlyOn (fun s => fderiv ℝ (f s)) (fderiv ℝ w) atTop K)
    (hdiv : ∀ K : Set E, IsCompact K → TendstoUniformlyOn
      (fun s => coordinateDiv (coordinateFlux (a s) (f s))) (fun _ => 0) atTop K)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x, ∑ i, partialDeriv i φ x * ∑ j, A i j * partialDeriv j w x) = 0 := by
  let Y s := coordinateFlux (a s) (f s)
  let F s (x : E) := φ x * coordinateDiv (Y s) x + ∑ i, partialDeriv i φ x * Y s i x
  let G (x : E) := ∑ i, partialDeriv i φ x * ∑ j, A i j * partialDeriv j w x
  have hcφ (i : I) : Continuous (partialDeriv i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcw (i : I) : Continuous (partialDeriv i w) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcG : Continuous G := continuous_finsetSum _ fun i _ =>
    (hcφ i).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (hcw j))
  have hlim : ∀ K : Set E, IsCompact K → TendstoUniformlyOn F G atTop K := by
    apply (compactConvergence_iff_tendsto_prod hcG).2
    intro x
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
    have hh (j : I) : Tendsto (fun p : ℕ × E => partialDeriv j (f p.1) p.2) l
        (𝓝 (partialDeriv j w x)) := by
      exact ((ContinuousLinearMap.apply ℝ ℝ (modelBasis n j)).continuous.continuousAt.tendsto).comp
        ((compactConvergence_iff_tendsto_prod (hw.continuous_fderiv (by norm_num))).1 hD x)
    have hY (i : I) : Tendsto (fun p : ℕ × E => Y p.1 i p.2) l
        (𝓝 (∑ j, A i j * partialDeriv j w x)) :=
      tendsto_finsetSum _ fun j _ =>
        ((compactConvergence_iff_tendsto_prod continuous_const).1 (ha i j) x).mul (hh j)
    have hψ : Tendsto (fun p : ℕ × E => φ p.2) l (𝓝 (φ x)) :=
      hφ.continuous.continuousAt.tendsto.comp tendsto_snd
    have hzero := (compactConvergence_iff_tendsto_prod continuous_const).1 hdiv x
    have hprod := (hψ.mul hzero).add (tendsto_finsetSum Finset.univ fun i _ =>
      ((hcφ i).continuousAt.tendsto.comp tendsto_snd).mul (hY i))
    simpa only [F, G, Y, Function.comp_apply, mul_zero, zero_add] using hprod
  let K := tsupport φ
  have hK : IsCompact K := hφc
  have hint : ∀ᶠ s in atTop, ContinuousOn (F s) K ∧ (∫ x in K, F s x) = 0 := by
    filter_upwards [hsm K hK] with s ⟨U, hU, hKU, hA⟩
    have hY i : ContDiffOn ℝ ∞ (Y s i) U :=
      contDiffOn_coordinateFlux hU hA (hf s).contDiffOn i
    have hdivY : ContDiffOn ℝ ∞ (coordinateDiv (Y s)) U :=
      ContDiffOn.sum fun i _ => contDiffOn_partialDeriv hU (hY i) i
    refine ⟨((hφ.continuous.continuousOn.mul (hdivY.continuousOn.mono hKU)).add
      (continuousOn_finsetSum _ fun i _ => (hcφ i).continuousOn.mul
        ((hY i).continuousOn.mono hKU))), ?_⟩
    have hid := setIntegral_coordinateDiv_cutoff_product hU hK hKU hφ (Subset.rfl : tsupport φ ⊆ K)
      (contDiffOn_const (c := (1 : ℝ))) hY
    apply Eq.trans _ hid
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    have hd := coordinateDiv_cutoff_product (hφ.differentiable (by simp) x)
      (differentiableAt_const (x := x) (1 : ℝ))
      (fun i => ((hY i).contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp))
    simpa [F, partialDeriv] using hd.symm
  have hzero : (∫ x in K, G x) = 0 :=
    tendsto_nhds_unique (tendsto_integral_on_compact_of_uniform hK (hint.mono fun _ h => h.1)
      hcG.continuousOn (hlim K hK)) ((tendsto_congr' (hint.mono fun _ h => h.2)).mpr
        tendsto_const_nhds)
  change (∫ x, G x) = 0
  rw [← hzero]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp only [G, partialDeriv, fderiv_of_notMem_tsupport ℝ hx, zero_apply,
    zero_mul, Finset.sum_const_zero]

end DifferentialGeometry.HarmonicRadius
