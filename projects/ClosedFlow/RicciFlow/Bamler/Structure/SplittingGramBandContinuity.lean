/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramPositivity
import RicciFlow.Geometry.Operator.Gradient.FiniteCombinations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuity of the actual splitting Gram and absolute errors

Bamler III, arXiv:2009.03243v2, §17.3, `Prop_Transformation_Theorem`,
`eq_ONB_y` and the following continuity argument. The coordinates are explicitly
smooth on the full original closed band through the pole time. No heat equation
or positivity of the averaged Gram is needed for this continuity leaf.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Bamler.Structure

/-- One constant matrix acts on the original coordinates by its finite row sums. -/
def splittingLinearAction {M : Type*} {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (y : Fin k → ℝ → M → ℝ) : Fin k → ℝ → M → ℝ :=
  fun i t x => ∑ j, A i j * y j t x

-- Extend only the scalar integrand by clamping time. No coordinates or metric
-- are evaluated outside the physical band in the resulting integral.
private theorem continuousOn_moving_band_integral {P : Type*} [TopologicalSpace P]
    {s d : ℝ} (hsd : s ≤ d) (f : P → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc s d))
    (l u : P → ℝ) (hl : Continuous l) (hu : Continuous u) {S : Set P}
    (he : ∀ q ∈ S, l q ∈ Icc s d ∧ u q ∈ Icc s d) :
    ContinuousOn (fun q => ∫ t in l q..u q, f q t) S := by
  let c : ℝ → ℝ := fun t => (projIcc s d hsd t).val
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  let F : P → ℝ → ℝ := fun q t => f q (c t)
  have hF : Continuous (Function.uncurry F) := by
    apply continuousOn_univ.mp
    exact hf.comp (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn
      (fun q _ => ⟨mem_univ _, (projIcc s d hsd q.2).property⟩)
  have hupper := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := s) hF hu
  have hlower := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := s) hF hl
  apply (hupper.sub hlower).continuousOn.congr
  intro q hq
  dsimp only [Pi.sub_apply]
  rw [intervalIntegral.integral_interval_sub_left
    ((hF.uncurry_left q).intervalIntegrable _ _)
    ((hF.uncurry_left q).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc s d := (uIcc_subset_Icc (he q hq).1 (he q hq).2) ht
  simp only [F, c, projIcc_of_mem hsd ht']

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual absolute gradient Gram error of the constant matrix action,
with the source's scale normalization and its oriented eta time band. -/
def transformedSplittingGramError (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (T η r : ℝ) (p : M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) : ℝ :=
  r⁻¹ ^ 2 * ∫ t in splittingStart T η r..splittingEnd T η r,
    ∫ x, |(g t).inner x (gradientFun (g t) (splittingLinearAction A y i t) x)
      (gradientFun (g t) (splittingLinearAction A y j t) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t

private theorem continuousOn_parameter_kernel_integral {P : Type*} [TopologicalSpace P]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (haT : a < T) (hTb : T ≤ b) (p : M) {S : Set P}
    (τ : P → ℝ) (hτ : ContinuousOn τ S) (hphysical : MapsTo τ S (Icc a T))
    (f : P → M → ℝ) (hf : ContinuousOn (Function.uncurry f) (S ×ˢ univ)) :
    ContinuousOn (fun q => ∫ x, f q x ∂conjugateKernelMeasure g K T p (τ q)) S := by
  have hμ := (hK.continuousOn_conjugateKernelFiniteFamily hg haT hTb p).comp hτ hphysical
  intro q hq
  have hh := FiniteMeasure.tendsto_integral_of_continuousOn (hμ q hq)
    (tendsto_id : Tendsto (fun z : P => z) (𝓝[S] q) (𝓝[S] q)) hq hf
  dsimp only [Function.comp_def, id_eq] at hh
  rw [coe_conjugateKernelFiniteFamily hK hTb p (hphysical hq)] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [coe_conjugateKernelFiniteFamily hK hTb p (hphysical hz)]

/-- The five original-band continuity and integrability conclusions, including
the genuine terminal measure and joint continuity for all finite matrices. -/
theorem splittingGram_band_continuity [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a b T : ℝ) (p : M) (δ η r₁ r₀ : ℝ) (k : ℕ) (y : Fin k → ℝ → M → ℝ)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hη : η < 1) (hr₁ : 0 < r₁) (hrr : r₁ ≤ r₀)
    (has : a ≤ splittingStart T δ r₀) (hTb : T ≤ b)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i)) (Icc (splittingStart T δ r₀) T ×ˢ univ)) :
    (∀ i j t, t ∈ Icc (splittingStart T δ r₀) T →
      Integrable (fun x => (g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x)) (conjugateKernelMeasure g K T p t)) ∧
    (∀ i j, IntervalIntegrable
      (fun t => ∫ x, (g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) ∂conjugateKernelMeasure g K T p t)
        volume (splittingStart T δ r₀) T) ∧
    ContinuousOn (fun r => averagedSplittingGram g K T η r p y) (Icc r₁ r₀) ∧
    (∀ i j, ContinuousOn
      (fun q : ℝ × Matrix (Fin k) (Fin k) ℝ =>
        transformedSplittingGramError g K T η q.1 p y q.2 i j)
      (Icc r₁ r₀ ×ˢ univ)) ∧
    (∀ r ∈ Icc r₁ r₀, ∀ A i j,
      splittingGramError g K T η r p (splittingLinearAction A y) i j =
        ENNReal.ofReal (transformedSplittingGramError g K T η r p y A i j)) := by
  classical
  let s := splittingStart T δ r₀
  let J := Icc s T
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun (i j : Fin k) t x => (g t).inner x
    (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  have hr₀ : 0 < r₀ := hr₁.trans_le hrr
  have hη₀ : 0 < η := hδ.trans_le hδη
  have hsT : s < T := by
    dsimp [s, splittingStart]
    exact sub_lt_self _ (mul_pos (inv_pos.mpr hδ) (sq_pos_of_pos hr₀))
  have haT : a < T := has.trans_lt hsT
  have hJ : J ⊆ Icc a T := Icc_subset_Icc has le_rfl
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (hJ.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hFc (i j : Fin k) : ContinuousOn (Function.uncurry (F i j)) (J ×ˢ univ) :=
    gradient_pairing_continuousOn_family g hmetric (y i) (y j) (hy i) (hy j)
  have hspace (i j : Fin k) (t : ℝ) (ht : t ∈ J) : Integrable (F i j t) (ν t) := by
    let := hK.isProbabilityMeasure_conjugate (hJ ht).1 (hJ ht).2 hTb p
    exact (continuousOn_univ.mp ((hFc i j).uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmean (i j : Fin k) : ContinuousOn (fun t => ∫ x, F i j t x ∂ν t) J :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p hJ (F i j) (hFc i j)
  have he (r : ℝ) (hr : r ∈ Icc r₁ r₀) :
      splittingStart T η r ∈ J ∧ splittingEnd T η r ∈ J := by
    have hpos : 0 < r := hr₁.trans_le hr.1
    have hsq : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hpos.le hr.2 2
    have hprod : η⁻¹ * r ^ 2 ≤ δ⁻¹ * r₀ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hη₀.le)).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδη) (sq_nonneg r₀))
    have hl : s ≤ splittingStart T η r := sub_le_sub_left hprod T
    obtain ⟨horder, hend⟩ := splitting_time_order (T := T) hη₀ hη hpos
    exact ⟨⟨hl, horder.le.trans hend.le⟩, ⟨hl.trans horder.le, hend.le⟩⟩
  have hl : Continuous (splittingStart T η) := by unfold splittingStart; fun_prop
  have hu : Continuous (splittingEnd T η) := by unfold splittingEnd; fun_prop
  have hnormal : ContinuousOn (fun r : ℝ => ((η⁻¹ - η) * r ^ 2)⁻¹) (Icc r₁ r₀) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro r hr
    exact mul_ne_zero (sub_pos.mpr (hη.trans ((one_lt_inv₀ hη₀).mpr hη))).ne'
      (pow_ne_zero _ (hr₁.trans_le hr.1).ne')
  have hG : ContinuousOn (fun r => averagedSplittingGram g K T η r p y) (Icc r₁ r₀) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    have hi := continuousOn_moving_band_integral hsT.le
      (fun (_ : ℝ) t => ∫ x, F i j t x ∂ν t)
      ((hmean i j).comp continuousOn_snd (fun q hq => hq.2))
      (splittingStart T η) (splittingEnd T η) hl hu he
    exact hnormal.mul hi
  have hdiff (i : Fin k) (t : ℝ) (ht : t ∈ J) (x : M) :
      MDifferentiableAt I 𝓘(ℝ) (y i t) x := by
    have hh : ContMDiff I 𝓘(ℝ) ∞ (y i t) :=
      contMDiffOn_univ.mp ((hy i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨ht, mem_univ _⟩))
    exact hh.mdifferentiableAt (by simp)
  -- Identify the actual transformed gradients with the finite polynomial tests.
  have hpair (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) (t : ℝ) (ht : t ∈ J) (x : M) :
      (g t).inner x (gradientFun (g t) (splittingLinearAction A y i t) x)
        (gradientFun (g t) (splittingLinearAction A y j t) x) =
        ∑ l, ∑ m, A i l * A j m * F l m t x := by
    have ha (l : Fin k) : splittingLinearAction A y l t = ∑ m, A l m • y m t := by
      ext z
      simp [splittingLinearAction]
    rw [ha i, ha j]
    exact gradient_pairing_sum_smul (g t) (fun l => hdiff l t ht x)
        (fun l => hdiff l t ht x) (A i) (A j)
  let B := Matrix (Fin k) (Fin k) ℝ
  let W := fun (i j : Fin k) (q : B × ℝ) x =>
    |(g q.2).inner x (gradientFun (g q.2) (splittingLinearAction q.1 y i q.2) x)
      (gradientFun (g q.2) (splittingLinearAction q.1 y j q.2) x) -
        (if i = j then 1 else 0)|
  have hW (i j : Fin k) : ContinuousOn (Function.uncurry (W i j)) ((univ ×ˢ J) ×ˢ univ) := by
    have hpoly : ContinuousOn (fun q : (B × ℝ) × M =>
        ∑ l, ∑ m, q.1.1 i l * q.1.1 j m * F l m q.1.2 q.2) ((univ ×ˢ J) ×ˢ univ) := by
      apply continuousOn_finsetSum
      intro l _
      apply continuousOn_finsetSum
      intro m _
      have hc : Continuous (fun q : (B × ℝ) × M => q.1.1 i l * q.1.1 j m) := by fun_prop
      exact hc.continuousOn.mul ((hFc l m).comp
        (continuous_fst.snd.prodMk continuous_snd).continuousOn (fun q hq => ⟨hq.1.2, hq.2⟩))
    apply (hpoly.sub (continuousOn_const (c := (if i = j then 1 else 0 : ℝ)))).abs.congr
    intro q hq
    exact congrArg (fun z : ℝ => |z - (if i = j then 1 else 0)|)
      (hpair q.1.1 i j q.1.2 hq.1.2 q.2)
  have hWM (i j : Fin k) : ContinuousOn
      (fun q : B × ℝ => ∫ x, W i j q x ∂ν q.2) (univ ×ˢ J) :=
    continuousOn_parameter_kernel_integral hK hg haT hTb p Prod.snd continuousOn_snd
      (fun _ hq => hJ hq.2) (W i j) (hW i j)
  have herror (i j : Fin k) : ContinuousOn
      (fun q : ℝ × B => transformedSplittingGramError g K T η q.1 p y q.2 i j)
      (Icc r₁ r₀ ×ˢ univ) := by
    have hWI := continuousOn_moving_band_integral hsT.le
      (fun q : ℝ × B => fun t => ∫ x, W i j (q.2, t) x ∂ν t)
      ((hWM i j).comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
        (fun q hq => ⟨mem_univ _, hq.2⟩))
      (fun q : ℝ × B => splittingStart T η q.1)
      (fun q : ℝ × B => splittingEnd T η q.1)
      (hl.comp continuous_fst) (hu.comp continuous_fst)
      (S := Icc r₁ r₀ ×ˢ univ) (fun q hq => he q.1 hq.1)
    have hn : ContinuousOn (fun q : ℝ × B => q.1⁻¹ ^ 2) (Icc r₁ r₀ ×ˢ univ) :=
      (continuousOn_fst.inv₀ (fun q hq => (hr₁.trans_le hq.1.1).ne')).pow 2
    exact hn.mul hWI
  refine ⟨hspace, fun i j => (hmean i j).intervalIntegrable_of_Icc hsT.le, hG, herror, ?_⟩
  intro r hr A i j
  have hpos : 0 < r := hr₁.trans_le hr.1
  have horder := (splitting_time_order (T := T) hη₀ hη hpos).1.le
  have hsub : Icc (splittingStart T η r) (splittingEnd T η r) ⊆ J :=
    Icc_subset_Icc (he r hr).1.1 (he r hr).2.2
  have hAy (l : Fin k) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (splittingLinearAction A y l))
      (Icc (splittingStart T η r) (splittingEnd T η r) ×ˢ univ) := by
    change ContMDiffOn _ _ ∞ (fun q : ℝ × M => ∑ m, A l m * y m q.1 q.2) _
    exact contMDiffOn_finsetSum (fun m _ => (contMDiffOn_const (c := A l m)).mul
      ((hy m).mono (prod_mono hsub Subset.rfl)))
  rw [splittingGramError_eq_ofReal_integral hK hg (has.trans (he r hr).1.1)
    hTb hη₀ hη hpos p (splittingLinearAction A y) hAy i j]
  simp only [transformedSplittingGramError, intervalIntegral.integral_of_le horder,
    integral_Icc_eq_integral_Ioc]

end RicciFlow.Bamler.Structure
