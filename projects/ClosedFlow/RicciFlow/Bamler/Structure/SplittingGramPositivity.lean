/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Initial positivity of the averaged splitting Gram matrix

Bamler III, arXiv:2009.03243v2, §17.3, `Prop_Transformation_Theorem`,
`eq_ONB_y` and its Gram--Schmidt paragraph. The initial eta-band Gram is
positive definite using only the original strong map's delta-band data.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators ENNReal Matrix

namespace RicciFlow.Bamler.Structure

private theorem matrix_gram_coercivity {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    {e : ℝ} (he : 0 ≤ e)
    (hb : ∀ i j, |G i j - (if i = j then 1 else 0)| ≤ e) (v : Fin k → ℝ) :
    (1 - (k : ℝ) * e) * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (G *ᵥ v) := by
  classical
  have hcs : (∑ i, |v i|) ^ 2 ≤ (k : ℝ) * ∑ i, v i ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1 : ℝ))
        (fun i => |v i|)
  have hp (i j : Fin k) : -(e * |v i| * |v j|) ≤
      v i * (G i j - (if i = j then 1 else 0)) * v j := by
    have hh : |v i * (G i j - (if i = j then 1 else 0)) * v j| ≤
        e * |v i| * |v j| := by
      rw [abs_mul, abs_mul]
      calc
        _ ≤ |v i| * e * |v j| := by gcongr; exact hb i j
        _ = _ := by ring
    exact (neg_le_neg hh).trans (neg_abs_le _)
  have herror : -(e * (∑ i, |v i|) ^ 2) ≤
      ∑ i, ∑ j, v i * (G i j - (if i = j then 1 else 0)) * v j := by
    calc
      _ = ∑ i, ∑ j, -(e * |v i| * |v j|) := by
        simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hp i j))
  have hexpand : (∑ i, ∑ j, v i * (G i j - (if i = j then 1 else 0)) * v j) =
      v ⬝ᵥ (G *ᵥ v) - ∑ i, v i ^ 2 := by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, pow_two]
  rw [hexpand] at herror
  have hcs' := mul_le_mul_of_nonneg_left hcs he
  nlinarith only [herror, hcs']

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual metric gradient Gram averaged over the eta splitting band,
with the conjugate kernel based at the same pole and time. -/
def averagedSplittingGram (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T η r : ℝ) (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ) :
    Matrix (Fin k) (Fin k) ℝ := fun i j =>
  ((η⁻¹ - η) * r ^ 2)⁻¹ *
    ∫ t in splittingStart T η r..splittingEnd T η r,
      ∫ x, (g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) ∂conjugateKernelMeasure g K T p t

/-- A strong delta splitting map makes the same original eta-band averaged
Gram positive definite under the exact strict finite-rank error margin.
Only smoothness on the original closed delta band is required. -/
theorem averagedSplittingGram_posDef_of_strong [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b T : ℝ) (p : M) (δ η r₀ : ℝ) (k : ℕ) (y : Fin k → ℝ → M → ℝ)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hη : η < 1) (hr : 0 < r₀)
    (has : a ≤ splittingStart T δ r₀) (hTb : T ≤ b)
    (hk : (k : ℝ) * δ < η⁻¹ - η) (hy : IsStrongSplittingMap g K T δ r₀ p y) :
    (averagedSplittingGram g K T η r₀ p y).PosDef := by
  classical
  have hη₀ : 0 < η := hδ.trans_le hδη
  obtain ⟨hηorder, hηT⟩ := splitting_time_order (T := T) hη₀ hη hr
  have hstart : splittingStart T δ r₀ ≤ splittingStart T η r₀ := by
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ hδ hδη) (sq_nonneg r₀)) T
  have hend : splittingEnd T η r₀ ≤ splittingEnd T δ r₀ := by
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hδη (sq_nonneg r₀)) T
  have hband : Icc (splittingStart T η r₀) (splittingEnd T η r₀) ⊆
      Icc (splittingStart T δ r₀) (splittingEnd T δ r₀) := Icc_subset_Icc hstart hend
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hband Subset.rfl)
  let s := splittingStart T η r₀
  let d := splittingEnd T η r₀
  let L := η⁻¹ - η
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun (i j : Fin k) t x => (g t).inner x
    (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  have hL : 0 < L := sub_pos.mpr (hη.trans ((one_lt_inv₀ hη₀).mpr hη))
  have hlen : d - s = L * r₀ ^ 2 := by
    dsimp [d, s, L, splittingStart, splittingEnd]
    ring
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨(has.trans hstart).trans ht.1, ht.2.trans hηT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hFc (i j : Fin k) : ContinuousOn (Function.uncurry (F i j)) (Icc s d ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hm (y i) (y j) (hys i) (hys j)
  have hspace (i j : Fin k) (t : ℝ) (ht : t ∈ Icc s d) :
      Integrable (F i j t) (ν t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp ((hFc i j).uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmean (i j : Fin k) : ContinuousOn (fun t => ∫ x, F i j t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((has.trans hstart).trans_lt (hηorder.trans hηT)) hTb p htime (F i j) (hFc i j)
  have habsmean (i j : Fin k) : ContinuousOn
      (fun t => ∫ x, |F i j t x - (if i = j then 1 else 0)| ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((has.trans hstart).trans_lt (hηorder.trans hηT)) hTb p htime
      (fun t x => |F i j t x - (if i = j then 1 else 0)|)
      ((hFc i j).sub continuousOn_const).abs
  have hentry (i j : Fin k) :
      |averagedSplittingGram g K T η r₀ p y i j - (if i = j then 1 else 0)| ≤ δ / L := by
    let c : ℝ := if i = j then 1 else 0
    have herr : splittingGramError g K T η r₀ p y i j ≤ ENNReal.ofReal δ := by
      apply le_trans _ (hy.gram i j)
      unfold splittingGramError
      exact mul_le_mul le_rfl (lintegral_mono_set hband) zero_le zero_le
    rw [splittingGramError_eq_ofReal_integral hK hg (has.trans hstart) hTb
      hη₀ hη hr p y hys] at herr
    have herr' : r₀⁻¹ ^ 2 * (∫ t in s..d, ∫ x, |F i j t x - c| ∂ν t) ≤ δ := by
      simpa only [s, d, F, c, ν, intervalIntegral.integral_of_le hηorder.le,
        ← integral_Icc_eq_integral_Ioc] using
        (ENNReal.ofReal_le_ofReal_iff hδ.le).mp herr
    have hsub (t : ℝ) (ht : t ∈ Icc s d) :
        (∫ x, F i j t x ∂ν t) - c = ∫ x, (F i j t x - c) ∂ν t := by
      let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
      rw [integral_sub (hspace i j t ht) (integrable_const c), integral_const]
      simp only [probReal_univ, one_smul]
    have hid : (∫ t in s..d, ∫ x, F i j t x ∂ν t) - (d - s) * c =
        ∫ t in s..d, ∫ x, (F i j t x - c) ∂ν t := by
      have hconst : (∫ _t in s..d, c) = (d - s) * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst, ← intervalIntegral.integral_sub
        ((hmean i j).intervalIntegrable_of_Icc hηorder.le) intervalIntegrable_const]
      apply intervalIntegral.integral_congr
      intro t ht
      exact hsub t (by simpa only [uIcc_of_le hηorder.le] using ht)
    have habs : |(∫ t in s..d, ∫ x, F i j t x ∂ν t) - (d - s) * c| ≤
        ∫ t in s..d, ∫ x, |F i j t x - c| ∂ν t := by
      rw [hid]
      apply (intervalIntegral.abs_integral_le_integral_abs hηorder.le).trans
      calc
        _ = ∫ t in s..d, |(∫ x, F i j t x ∂ν t) - c| := by
          apply intervalIntegral.integral_congr
          intro t ht
          exact congrArg abs (hsub t (by simpa only [uIcc_of_le hηorder.le] using ht)).symm
        _ ≤ _ := by
          apply intervalIntegral.integral_mono_on hηorder.le
            (((hmean i j).sub continuousOn_const).abs.intervalIntegrable_of_Icc hηorder.le)
            ((habsmean i j).intervalIntegrable_of_Icc hηorder.le)
          intro t ht
          change |(∫ x, F i j t x ∂ν t) - c| ≤ ∫ x, |F i j t x - c| ∂ν t
          rw [hsub t ht]
          exact abs_integral_le_integral_abs
    have hnormal : |averagedSplittingGram g K T η r₀ p y i j - c| =
        (L * r₀ ^ 2)⁻¹ * |(∫ t in s..d, ∫ x, F i j t x ∂ν t) - (d - s) * c| := by
      change |(L * r₀ ^ 2)⁻¹ * (∫ t in s..d, ∫ x, F i j t x ∂ν t) - c| = _
      rw [hlen]
      have hn : (L * r₀ ^ 2)⁻¹ * (L * r₀ ^ 2) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero hL.ne' (pow_ne_zero _ hr.ne'))
      calc
        _ = |(L * r₀ ^ 2)⁻¹ *
            ((∫ t in s..d, ∫ x, F i j t x ∂ν t) - L * r₀ ^ 2 * c)| := by
          rw [mul_sub, ← mul_assoc, hn, one_mul]
        _ = _ := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hL (sq_pos_of_pos hr)))]
    rw [hnormal]
    calc
      _ ≤ (L * r₀ ^ 2)⁻¹ * (∫ t in s..d, ∫ x, |F i j t x - c| ∂ν t) :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (mul_nonneg hL.le (sq_nonneg _)))
      _ = L⁻¹ * (r₀⁻¹ ^ 2 * (∫ t in s..d, ∫ x, |F i j t x - c| ∂ν t)) := by
        rw [mul_inv_rev, inv_pow]
        ring
      _ ≤ L⁻¹ * δ := mul_le_mul_of_nonneg_left herr' (inv_nonneg.mpr hL.le)
      _ = δ / L := by ring
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial, averagedSplittingGram]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => (g t).symm x _ _)
  · intro v hv
    have hc := matrix_gram_coercivity (averagedSplittingGram g K T η r₀ p y)
      (div_nonneg hδ.le hL.le) hentry v
    have hmargin : 0 < 1 - (k : ℝ) * (δ / L) := by
      have hh : (k : ℝ) * (δ / L) < 1 := by
        rw [← mul_div_assoc, div_lt_one hL]
        exact hk
      linarith
    have hsq : 0 < ∑ i, v i ^ 2 := by
      have hex : ∃ i, v i ≠ 0 := by
        by_contra! hh
        exact hv (funext hh)
      obtain ⟨i, hi⟩ := hex
      exact Finset.sum_pos' (fun j _ => sq_nonneg (v j))
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    simpa only [star_trivial] using (mul_pos hmargin hsq).trans_le hc

end RicciFlow.Bamler.Structure
