/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingLinearActionHeat
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import RicciFlow.Bamler.Structure.WeakSplittingSubband
import RicciFlow.Analysis.Heat.Evolving.GradientCombinationMeanError
import RicciFlow.Analysis.Matrix.GramNormalizerLocalBounds

/-! # Initial normalized strong splitting

Bamler III, arXiv:2009.03243v2, RF-30-arxiv-2.tex,
`Def_strong_splitting_map` and `eq_ONB_y`. This initial-band leaf uses the
original closed band only. The full Transformation theorem has additional
Ricci-flow, through-pole heat and stopping-scale hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff BigOperators Matrix.Norms.L2Operator
universe u v w

namespace RicciFlow.Bamler.Structure

-- Cauchy–Schwarz in the actual Euclidean model; the empty rank is included.
private theorem entry_operator_bound {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hD : ∀ i j, |D i j| ≤ ε) :
    ‖D‖ ≤ (k : ℝ) * ε := by
  classical
  change ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) D‖ ≤ _
  apply (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) D).opNorm_le_bound (by positivity)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hrow (i : Fin k) : (∑ j, D i j * x j) ^ 2 ≤
      (k : ℝ) * ε ^ 2 * ‖x‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D i) (fun j => x j)
    have hs : ∑ j, D i j ^ 2 ≤ (k : ℝ) * ε ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin k, ε ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          nlinarith [hD i j, abs_nonneg (D i j), sq_abs (D i j)]
        _ = _ := by simp
    have hx : ∑ j, x j ^ 2 = ‖x‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using x.norm_sq_eq.symm
    rw [hx] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  calc
    ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) D x‖ ^ 2 = ∑ i, (∑ j, D i j * x j) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _i : Fin k, (k : ℝ) * ε ^ 2 * ‖x‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = ((k : ℝ) * ε * ‖x‖) ^ 2 := by simp; ring


/-- An original strong map becomes strong, with strict absolute Gram error,
under the same positive lower normalizer of its initial eta-band Gram.
The positive tolerance is chosen before all geometric data and the rank. -/
theorem positiveLowerSplittingGramNormalizer_initial_strong :
  ∀ n : ℕ, ∀ η : ℝ, 0 < η → η < 1 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ η / 4 ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ (E : Type u) (H : Type v) (M : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  Module.finrank ℝ E = n →
  ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b T r₀ : ℝ),
  IsEvolvingHeatKernel g a b K → MetricFamilyLocallySmoothOn g a b →
  a ≤ splittingStart T δ r₀ → T ≤ b → 0 < r₀ →
  ∀ (p : M) (k : ℕ) (y : Fin k → ℝ → M → ℝ),
  IsStrongSplittingMap g K T δ r₀ p y →
  ∀ A : Matrix (Fin k) (Fin k) ℝ,
  IsPositiveLowerGramNormalizer (averagedSplittingGram g K T η r₀ p y) A →
  IsStrongSplittingMap g K T η r₀ p (splittingLinearAction A y) ∧
    ∀ i j, transformedSplittingGramError g K T η r₀ p y A i j < η
 := by
  classical
  intro n η hη hη1
  obtain ⟨d₀, C, hd₀, hdhalf, _hC, hb⟩ :=
    exists_positiveLowerGramNormalizer_local_bounds n
  let N : ℝ := (n : ℝ) + 1
  let L : ℝ := η⁻¹ - η
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := sub_pos.mpr (hη1.trans ((one_lt_inv₀ hη).mpr hη1))
  let δ₀ := min (η / 4) (min (weakSplittingDimensionThreshold n)
    (min (d₀ * L / (2 * N)) (η / (16 * N ^ 2))))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity)
    (lt_min (weakSplittingDimensionThreshold_spec n).1 (lt_min (by positivity) (by positivity)))
  refine ⟨δ₀, hδ₀, min_le_left _ _, ?_⟩
  intro δ hδ hsmall E H M _ _ _ _ I _ _ _ _ _ _ hdim g K a b T r₀ hK hg has hTb hr p k y hy A hA
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hδη4 : δ ≤ η / 4 := hsmall.trans (min_le_left _ _)
  have hδη : δ ≤ η := by linarith
  have hδ1 : δ < 1 := hδη.trans_lt hη1
  have hdimsmall : δ ≤ weakSplittingDimensionThreshold (Module.finrank ℝ E) := by
    rw [hdim]
    exact hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδGram : δ ≤ d₀ * L / (2 * N) :=
    hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδerror : δ ≤ η / (16 * N ^ 2) :=
    hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hweak := hy.isWeakSplittingMap hδ hδ1 hr
  have hw : IsWeaklySplit g K T δ r₀ p (k : ℤ) := by
    simpa only [IsWeaklySplit, Int.toNat_natCast] using Exists.intro y hweak
  have hki := hw.dimension_le_of_small_epsilon hK hg has hTb hδ hr hdimsmall
  have hk : k ≤ n := by rw [hdim] at hki; exact_mod_cast hki
  have hkN : (k : ℝ) ≤ N := by
    have hh : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    dsimp [N]
    linarith
  have hnear : (k : ℝ) * (δ / L) ≤ d₀ / 2 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num) hN)).mp hδGram
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_right hkN hδ.le]
  have hmargin : (k : ℝ) * δ < L := by
    have hh := (div_le_iff₀ hL).mp
      (by simpa only [mul_div_assoc] using hnear : (k : ℝ) * δ / L ≤ d₀ / 2)
    nlinarith
  have hG := averagedSplittingGram_posDef_of_strong g K a b T p δ η r₀ k y
    hK hg hδ hδη hη1 hr has hTb hmargin hy
  obtain ⟨horder, hterminal⟩ := splitting_time_order (T := T) hη hη1 hr
  have hstart : splittingStart T δ r₀ ≤ splittingStart T η r₀ :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδη) (sq_nonneg r₀)) T
  have hend : splittingEnd T η r₀ ≤ splittingEnd T δ r₀ :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδη (sq_nonneg r₀)) T
  have hband := Icc_subset_Icc hstart hend
  let s := splittingStart T η r₀
  let d := splittingEnd T η r₀
  let ν := fun t => conjugateKernelMeasure g K T p t
  have hlen : d - s = L * r₀ ^ 2 := by dsimp [s, d, L, splittingStart, splittingEnd]; ring
  have hlenpos : 0 < d - s := sub_pos.mpr horder
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hband Subset.rfl)
  have hheat (i : Fin k) (t : ℝ) (ht : t ∈ Icc s d) (x : M) :=
    (hy.heat i t (hband ht) x).mono hband
  obtain ⟨hAys, hAyheat⟩ :=
    splittingLinearAction_smooth_heatWithin g (Icc s d) k y A hys hheat
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨(has.trans hstart).trans ht.1, ht.2.trans hterminal.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  let F := fun (i j : Fin k) t x => (g t).inner x
    (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  have hFc (i j : Fin k) : ContinuousOn (Function.uncurry (F i j)) (Icc s d ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hm (y i) (y j) (hys i) (hys j)
  have hraw (i j : Fin k) : (∫ t in s..d, ∫ x,
      |F i j t x - (if i = j then 1 else 0)| ∂ν t) ≤ δ * r₀ ^ 2 :=
    hweak.gram_integral_le_subband hK hg has hTb hδ hδ1 hr hstart horder.le hend i j
  have hentry (i j : Fin k) :
      |averagedSplittingGram g K T η r₀ p y i j - (if i = j then 1 else 0)| ≤ δ / L := by
    let c : ℝ := if i = j then 1 else 0
    have he := (abs_moving_integral_sub_const_mul_length_le hK hg (has.trans hstart)
      horder.le hterminal hTb p (F i j) (hFc i j) c).trans (hraw i j)
    have hid : averagedSplittingGram g K T η r₀ p y i j - c =
        ((∫ t in s..d, ∫ x, F i j t x ∂ν t) - c * (d - s)) / (d - s) := by
      change (L * r₀ ^ 2)⁻¹ * _ - c = _
      rw [hlen]
      field_simp
      rfl
    rw [hid, abs_div, abs_of_pos hlenpos]
    calc
      _ ≤ (δ * r₀ ^ 2) / (d - s) := div_le_div_of_nonneg_right he hlenpos.le
      _ = δ / L := by rw [hlen]; field_simp
  have hGnear : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)
      (averagedSplittingGram g K T η r₀ p y - 1)‖ ≤ d₀ := by
    have hn := entry_operator_bound (averagedSplittingGram g K T η r₀ p y - 1)
      (div_nonneg hδ.le hL.le) (fun i j => by
        simpa only [Matrix.sub_apply, Matrix.one_apply] using hentry i j)
    exact hn.trans (hnear.trans (by linarith))
  have hAnorm := (hb k hk _ A hG hA.1 hA.2.1 hA.2.2 hGnear).2.2.1
  have hcoeff (i j : Fin k) : |A i j| ≤ 2 := by
    let e : EuclideanSpace ℝ (Fin k) := PiLp.single 2 j 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hval : (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A e) i = A i j := by
      simp [e, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, PiLp.single_apply]
    have hh := (PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A e) i).trans
      ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A).le_opNorm e)
    rw [hval, he, mul_one, Real.norm_eq_abs] at hh
    exact hh.trans hAnorm
  have hrow (i : Fin k) : (∑ j, |A i j|) ≤ 2 * (k : ℝ) := by
    calc
      _ ≤ ∑ _j : Fin k, (2 : ℝ) := Finset.sum_le_sum (fun j _ => hcoeff i j)
      _ = _ := by simp; ring
  have haction (i : Fin k) (t : ℝ) :
      (∑ j, A i j • y j t) = splittingLinearAction A y i t := by
    ext x
    simp [splittingLinearAction]
  have hmeanpair (i j : Fin k) :
      (∫ t in s..d, ∫ x, (g t).inner x
        (gradientFun (g t) (splittingLinearAction A y i t) x)
        (gradientFun (g t) (splittingLinearAction A y j t) x) ∂ν t) / (d - s) =
        (if i = j then 1 else 0) := by
    have hc := integral_gradient_pairing_sum_smul hK hg (has.trans hstart)
      horder.le hterminal hTb p y hys (A i) (A j)
    simp_rw [haction] at hc
    rw [hc]
    have he := congrFun (congrFun hA.2.2 i) j
    have hGentry (l m : Fin k) : averagedSplittingGram g K T η r₀ p y l m =
        gradientGram g K T p s d y l m / (d - s) := by
      change (L * r₀ ^ 2)⁻¹ * gradientGram g K T p s d y l m = _
      rw [hlen]
      ring
    calc
      _ = ∑ l, ∑ m, (A i l * A j m * gradientGram g K T p s d y l m) / (d - s) := by
        simp only [Finset.sum_div]
        rfl
      _ = ∑ l, ∑ m, A i l * A j m * averagedSplittingGram g K T η r₀ p y l m := by
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_div_assoc, ← hGentry]
      _ = (A * averagedSplittingGram g K T η r₀ p y * A.transpose) i j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro m _
        ring
      _ = _ := by simpa only [Matrix.one_apply] using he
  have herr (i j : Fin k) : transformedSplittingGramError g K T η r₀ p y A i j < η := by
    have hc := integral_gradient_pairing_combination_mean_error_le hK hg
      (has.trans hstart) le_rfl horder le_rfl hterminal hTb p y hys
      (fun l m => ⟨if l = m then 1 else 0, hraw l m⟩) (A i) (A j)
    dsimp only at hc
    simp_rw [haction] at hc
    rw [hmeanpair, div_self hlenpos.ne'] at hc
    have hbudget : (∫ t in s..d, ∫ x, |(g t).inner x
        (gradientFun (g t) (splittingLinearAction A y i t) x)
        (gradientFun (g t) (splittingLinearAction A y j t) x) -
          (if i = j then 1 else 0)| ∂ν t) ≤ 8 * N ^ 2 * δ * r₀ ^ 2 := by
      apply hc.trans
      calc
        _ ≤ (2 * (k : ℝ)) * (2 * (k : ℝ)) * (1 + 1) * (δ * r₀ ^ 2) := by
          gcongr
          · exact hrow i
          · exact hrow j
        _ ≤ 8 * N ^ 2 * δ * r₀ ^ 2 := by
          have hs : (k : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hkN 2
          nlinarith [mul_le_mul_of_nonneg_right hs (mul_nonneg hδ.le (sq_nonneg r₀))]
    have hn : transformedSplittingGramError g K T η r₀ p y A i j ≤ 8 * N ^ 2 * δ := by
      calc
        _ ≤ r₀⁻¹ ^ 2 * (8 * N ^ 2 * δ * r₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)
        _ = _ := by field_simp
    have hcap := (le_div_iff₀ (by positivity : 0 < 16 * N ^ 2)).mp hδerror
    exact hn.trans_lt (by nlinarith)
  refine ⟨⟨hAys, hAyheat, ?_, ?_⟩, herr⟩
  · intro i j
    rw [splittingGramError_eq_ofReal_integral hK hg (has.trans hstart) hTb
      hη hη1 hr p (splittingLinearAction A y) hAys i j]
    have he : r₀⁻¹ ^ 2 * (∫ t in Icc s d, ∫ x, |(g t).inner x
        (gradientFun (g t) (splittingLinearAction A y i t) x)
        (gradientFun (g t) (splittingLinearAction A y j t) x) -
          (if i = j then 1 else 0)| ∂ν t) =
        transformedSplittingGramError g K T η r₀ p y A i j := by
      simp only [transformedSplittingGramError, intervalIntegral.integral_of_le horder.le,
        integral_Icc_eq_integral_Ioc, s, d, ν]
    rw [he]
    exact ENNReal.ofReal_le_ofReal (herr i j).le
  · intro i t ht
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (j : Fin k) : Integrable (y j t) (ν t) :=
      Continuous.integrable_of_hasCompactSupport
        (splitting_component_contMDiff (hy.smooth j) (hband ht)).continuous
        (HasCompactSupport.of_compactSpace _)
    change (∫ x, ∑ j, A i j * y j t x ∂ν t) = 0
    rw [integral_finsetSum Finset.univ (fun j _ => (hi j).const_mul (A i j))]
    simp_rw [integral_const_mul, show ∀ j, (∫ x, y j t x ∂ν t) = 0 from
      fun j => hy.mean j t (hband ht)]
    simp only [mul_zero, Finset.sum_const_zero]

end RicciFlow.Bamler.Structure
