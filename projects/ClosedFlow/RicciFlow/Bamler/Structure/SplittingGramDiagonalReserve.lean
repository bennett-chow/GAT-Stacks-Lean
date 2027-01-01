/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientEnergy
import RicciFlow.Bamler.Structure.SplittingGramPositivity
import RicciFlow.Analysis.Matrix.GramNormalizerDiagonal

/-! # Strict diagonal reserve for the actual averaged splitting Gram

This proves only Bamler III arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`propty_y_p_2` in the proof of `Prop_Transformation_Theorem`, using the original
through-pole heat data at line 6113 and the normalization `eq_ONB_y`.
The early time and explicit threshold are quantitative adaptations.
The supplied kernel contract is conditional; kernel existence and identification
with disconnected source kernels are separate questions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Operator
open Set DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff
universe u v w

namespace RicciFlow.Bamler.Structure

/-- Every supplied positive lower normalizer of the same eta-band averaged Gram
has strict diagonal reserve, at every positive radius up to the original radius. -/
theorem positiveLowerSplittingGramNormalizer_diagonal_strict :
(∀ (η : ℝ), η ∈ Ioo (0 : ℝ) (1 / 10) →
  ∀ (δ : ℝ), 0 < δ → δ ≤ η / 4 →
  ∀ (E : Type u) (H : Type v) (M : Type w)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [I.Boundaryless],
  ∀ {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J),
  IsSolutionOn S →
  ∀ (K : KernelFunction M) (a b T r₀ : ℝ),
  IsEvolvingHeatKernel S.base.metric a b K →
  MetricFamilyLocallySmoothOn S.base.metric a b →
  a ≤ splittingStart T δ r₀ → T ≤ b → 0 < r₀ →
  Ioo (splittingStart T δ r₀) T ⊆ J.regular →
  Icc (splittingStart T δ r₀) T ⊆ J.carrier →
  ∀ (p : M) (k : ℕ) (y : Fin k → ℝ → M → ℝ),
  (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (Function.uncurry (y i)) (Icc (splittingStart T δ r₀) T ×ˢ univ)) →
  (∀ i t, t ∈ Icc (splittingStart T δ r₀) T → ∀ x,
    HasDerivWithinAt (fun q => y i q x)
      (sliceLaplacian S.base.metric t (y i t) x)
      (Icc (splittingStart T δ r₀) T) t) →
  IsStrongSplittingMap S.base.metric K T δ r₀ p y →
  ∀ (r : ℝ), 0 < r → r ≤ r₀ →
  ∀ (A : Matrix (Fin k) (Fin k) ℝ),
  IsPositiveLowerGramNormalizer
    (averagedSplittingGram S.base.metric K T η r p y) A →
  ∀ i : Fin k, 1 - η < A i i) := by
  intro η hη δ hδ hsmall E H M _ _ _ _ I _ _ _ _ _ _ J S hS K a b T r₀
    hK hg ha hTb hr₀ hflow hcarrier p k y hy hheat hstrong r hr hrr A hA i
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hη1 : η < 1 := by linarith only [hη.2]
  have hδ1 : δ < 1 := by linarith only [hsmall, hη.2]
  have hδsq : δ ^ 2 < η := by
    have hd : δ < 1 := hδ1
    nlinarith only [sq_nonneg δ, hsmall, hη.1, hη.2, hδ, hd]
  have hηinv : 0 < η⁻¹ := inv_pos.mpr hη.1
  have hprod : δ * η⁻¹ ≤ 1 / 4 := by
    have hh := (div_le_iff₀ hη.1).mpr (show δ ≤ (1 / 4 : ℝ) * η by
      linarith only [hsmall])
    simpa only [div_eq_mul_inv] using hh
  have hinv : 4 * η⁻¹ ≤ δ⁻¹ := by
    rw [← one_div δ]
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_div, mul_assoc, mul_comm, mul_left_comm] using
      (show 4 * (δ * η⁻¹) ≤ 1 by linarith only [hprod])
  let s := T - 2 * η⁻¹ * r₀ ^ 2
  let l := splittingStart T η r
  let d := splittingEnd T η r
  have hr₀sq : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
  have hcoeff : 0 < δ⁻¹ - 2 * η⁻¹ := by linarith only [hinv, hηinv]
  have hs : splittingStart T δ r₀ < s := by
    dsimp only [splittingStart, s]
    nlinarith only [mul_pos hcoeff hr₀sq]
  have hsdδ : s < splittingEnd T δ r₀ := by
    have hi : 1 < η⁻¹ := (one_lt_inv₀ hη.1).mpr hη1
    have hh : 0 < (2 * η⁻¹ - δ) * r₀ ^ 2 :=
      mul_pos (by linarith only [hi, hδ1]) hr₀sq
    dsimp only [s, splittingEnd]
    nlinarith only [hh]
  have hordδ := splitting_time_order (T := T) hδ hδ1 hr₀
  have hord := splitting_time_order (T := T) hη.1 hη1 hr
  have hld : l < d := hord.1
  have hdT : d < T := hord.2
  have hsl : s < l := by
    have hsq : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr.le hrr 2
    have hm := mul_le_mul_of_nonneg_left hsq hηinv.le
    have hp := mul_pos hηinv hr₀sq
    dsimp only [s, l, splittingStart]
    linarith only [hm, hp]
  have has : a ≤ s := ha.trans hs.le
  have hsub : Icc s d ⊆ Icc (splittingStart T δ r₀) T :=
    Icc_subset_Icc hs.le hdT.le
  have hsubi : Ioo s d ⊆ Ioo (splittingStart T δ r₀) T :=
    Ioo_subset_Ioo hs.le hdT.le
  have htarget : Icc l d ⊆ Icc s d := Icc_subset_Icc hsl.le le_rfl
  have htime : Icc l d ⊆ Icc a T :=
    Icc_subset_Icc (has.trans hsl.le) hdT.le
  let Q := fun t x => normGradSqFun (S.base.metric t) (y i t) x
  let F := fun t => ∫ x, Q t x ∂conjugateKernelMeasure S.base.metric K T p t
  have hearly : F s ≤ 1 + 2 * δ ^ 2 := by
    have hb := (hstrong.gradient_energy_bounds hS hK hg ha hTb
      ((Ioo_subset_Ioo le_rfl hordδ.2.le).trans hflow)
      ((Icc_subset_Icc le_rfl hordδ.2.le).trans hcarrier)
      ⟨hδ, hδ1⟩ hr₀ ⟨hs, hsdδ⟩ i).2
    have hgap : 0 < s - splittingStart T δ r₀ := sub_pos.mpr hs
    have hc : δ * r₀ ^ 2 / (s - splittingStart T δ r₀) ≤ 2 * δ ^ 2 := by
      apply (div_le_iff₀ hgap).mpr
      have he : 2 * δ ^ 2 * (s - splittingStart T δ r₀) - δ * r₀ ^ 2 =
          δ * r₀ ^ 2 * (1 - 4 * (δ * η⁻¹)) := by
        dsimp only [s, splittingStart]
        field_simp
        ring
      have hp : 0 ≤ δ * r₀ ^ 2 * (1 - 4 * (δ * η⁻¹)) :=
        mul_nonneg (mul_nonneg hδ.le hr₀sq.le) (by linarith only [hprod])
      linarith only [he, hp]
    exact hb.trans (by linarith only [hc])
  have hanti : AntitoneOn F (Icc s d) :=
    conjugate_heat_gradient_energy_antitoneOn S hS hK hg has hdT hTb
      (hsubi.trans hflow) (hsub.trans hcarrier) p (y i)
      ((hy i).mono (prod_mono hsub Subset.rfl)) (fun t ht x =>
        (hheat i t (Ioo_subset_Icc_self (hsubi ht)) x).hasDerivAt
          (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2))
  have hbound (t : ℝ) (ht : t ∈ Icc l d) : F t ≤ 1 + 2 * δ ^ 2 :=
    (hanti ⟨le_rfl, (hsl.trans hld).le⟩ (htarget ht) (hsl.le.trans ht.1)).trans hearly
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQ : ContinuousOn (Function.uncurry Q) (Icc l d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed S.base.metric hmetric
      ((hy i).mono (prod_mono (htarget.trans hsub) Subset.rfl))).continuousOn
  -- The moving-integral provider uses the actual finite conjugate family and
  -- compact continuous spatial tests; its dependency proves their integrability.
  have hFc : ContinuousOn F (Icc l d) :=
    hK.continuousOn_conjugate_moving_integral hg
      (has.trans_lt (hsl.trans (hld.trans hdT))) hTb p htime Q hQ
  have hFi : IntervalIntegrable F volume l d := hFc.intervalIntegrable_of_Icc hld.le
  have hint := intervalIntegral.integral_mono_on (μ := volume) hld.le hFi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 1 + 2 * δ ^ 2) volume l d)
    hbound
  rw [intervalIntegral.integral_const] at hint
  simp only [smul_eq_mul] at hint
  let L := (η⁻¹ - η) * r ^ 2
  have hlength : d - l = L := by dsimp only [d, l, L, splittingEnd, splittingStart]; ring
  have hL : 0 < L := hlength ▸ sub_pos.mpr hld
  let G := averagedSplittingGram S.base.metric K T η r p y
  have hGcap : G i i ≤ 1 + 2 * δ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hL.le)
    rw [hlength] at hm
    have hc : L⁻¹ * (L * (1 + 2 * δ ^ 2)) = 1 + 2 * δ ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    rw [hc] at hm
    exact hm
  have hGpos : G.PosDef := by
    let := invertibleOfRightInverse A (G * A.transpose)
      (by simpa only [Matrix.mul_assoc] using hA.2.2)
    apply (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_of_invertible A)).mp
    change (A * G * A.transpose).PosDef
    rw [show A * G * A.transpose = 1 from hA.2.2]
    exact Matrix.PosDef.one
  have hsqrtpos : 0 < Real.sqrt (G i i) := Real.sqrt_pos.mpr hGpos.diag_pos
  have hsqrt : Real.sqrt (G i i) ≤ 1 + δ ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hGcap.trans (by nlinarith only [sq_nonneg (δ ^ 2)])⟩
  have hinvorder := inv_anti₀ hsqrtpos hsqrt
  have hrecip : 1 - δ ^ 2 ≤ (1 + δ ^ 2)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + δ ^ 2)).mpr
    nlinarith only [sq_nonneg (δ ^ 2)]
  exact (show 1 - η < 1 - δ ^ 2 by linarith only [hδsq]).trans_le
    (hrecip.trans (hinvorder.trans (positiveLowerGramNormalizer_diagonal_lower_bound hA i)))

end RicciFlow.Bamler.Structure
