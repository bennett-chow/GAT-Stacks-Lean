/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingErrorBounds
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoJacobianRegularity
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarJacobianError
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.OneJacobianHeat
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity

/-! # Actual positive half-age denominators from strong splitting

Both original prefix Jacobians have a positive mean on the same half-age
window. No noncriticality, pointwise gradient bound or denominator premise
is needed, and the model need not be the canonical Euclidean model.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A strong pair supplies both strictly positive original prefix means
on the half-age window; rank loss at individual points is allowed. -/
theorem IsStrongSplittingMap.half_age_prefix_jacobian_integrals_ge
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T η r : ℝ} {p : M} {y : Fin 2 → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T η r p y)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart T η r) (hTb : T ≤ b)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 24)) (hr : 0 < r) :
    r ^ 2 / 4 ≤ (∫ t in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x,
      regularizedGradientLength g (y 0) 0 t x ∂conjugateKernelMeasure g K T p t) ∧
    r ^ 2 / 4 ≤ (∫ t in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x,
      regularizedOrderedTwoJacobian g y 0 t x ∂conjugateKernelMeasure g K T p t) := by
  let s := splittingStart T η r
  let d := splittingEnd T η r
  let v := T - r ^ 2
  let w := T - r ^ 2 / 2
  let ν := fun t => conjugateKernelMeasure g K T p t
  let G := fun (i j : Fin 2) t x => (g t).inner x
    (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)
  let E := fun t x => |G 0 0 t x - 1| + |G 1 1 t x - 1| + |G 0 1 t x|
  have hη1 : η < 1 := by linarith only [hη.2]
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hη.1 hη1 hr
  change s < d at hsd
  change d < T at hdT
  have hηinv : 1 ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hη.1]
    linarith only [hη.2]
  have hsv : s ≤ v := by
    dsimp only [s, v, splittingStart]
    exact sub_le_sub_left (le_mul_of_one_le_left (sq_nonneg r) hηinv) T
  have hwd : w ≤ d := by
    dsimp only [w, d, splittingEnd]
    have hhalf : η ≤ (1 / 2 : ℝ) := by linarith only [hη.2]
    nlinarith only [mul_le_mul_of_nonneg_right hhalf (sq_nonneg r)]
  have hvw : v < w := by dsimp only [v, w]; nlinarith only [sq_pos_of_pos hr]
  have htime : Icc s d ⊆ Icc a T := Icc_subset_Icc ha hdT.le
  have hsub : Icc v w ⊆ Icc s d := Icc_subset_Icc hsv hwd
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hGc (i j : Fin 2) : ContinuousOn (Function.uncurry (G i j)) (Icc s d ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family g hmetric (y i) (y j) (hy.smooth i)
      (hy.smooth j)).continuousOn
  have hEc : ContinuousOn (Function.uncurry E) (Icc s d ×ˢ univ) :=
    ((((hGc 0 0).sub continuousOn_const).abs.add
      (((hGc 1 1).sub continuousOn_const).abs)).add (hGc 0 1).abs)
  have hgband : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc s d) :=
    RicciFlow.Geometry.Metric.Family.LocallySmoothOn.mono hg
      (htime.trans (Icc_subset_Icc le_rfl hTb))
  have hUc1 := regularizedGradientLength_continuousOn g (y 0) hgband (hy.smooth 0) 0
  have hUc2 := regularizedOrderedTwoJacobian_continuousOn g y hgband hy.smooth 0
  have h00c : ContinuousOn (Function.uncurry (fun t x => |G 0 0 t x - 1|))
      (Icc s d ×ˢ univ) := ((hGc 0 0).sub continuousOn_const).abs
  have h11c : ContinuousOn (Function.uncurry (fun t x => |G 1 1 t x - 1|))
      (Icc s d ×ˢ univ) := ((hGc 1 1).sub continuousOn_const).abs
  have h01c : ContinuousOn (Function.uncurry (fun t x => |G 0 1 t x|))
      (Icc s d ×ˢ univ) := (hGc 0 1).abs
  have hi (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : Integrable (F t) (ν t) := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp (hF.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
  have htint (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
      IntervalIntegrable (fun t => ∫ x, F t x ∂ν t) volume s d :=
    (hK.continuousOn_conjugate_moving_integral hg (ha.trans_lt (hsd.trans hdT))
      hTb p htime F hF).intervalIntegrable_of_Icc hsd.le
  have hEbound : (∫ t in s..d, ∫ x, E t x ∂ν t) ≤ 3 * η * r ^ 2 := by
    have he (i j : Fin 2) := (hy.isWeakSplittingMap hη.1 hη1 hr).gram_integral_le
      hK hg ha hTb hη.1 hη1 hr i j
    have hsum : (∫ t in s..d, ∫ x, E t x ∂ν t) =
        (∫ t in s..d, ∫ x, |G 0 0 t x - 1| ∂ν t) +
        (∫ t in s..d, ∫ x, |G 1 1 t x - 1| ∂ν t) +
        ∫ t in s..d, ∫ x, |G 0 1 t x| ∂ν t := by
      have h00i (t : ℝ) (ht : t ∈ Icc s d) := hi (fun t x => |G 0 0 t x - 1|) h00c t ht
      have h11i (t : ℝ) (ht : t ∈ Icc s d) := hi (fun t x => |G 1 1 t x - 1|) h11c t ht
      have h01i (t : ℝ) (ht : t ∈ Icc s d) := hi (fun t x => |G 0 1 t x|) h01c t ht
      have hi00 := htint (fun t x => |G 0 0 t x - 1|) h00c
      have hi11 := htint (fun t x => |G 1 1 t x - 1|) h11c
      have hi01 := htint (fun t x => |G 0 1 t x|) h01c
      have hp (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, E t x ∂ν t) =
          (∫ x, |G 0 0 t x - 1| ∂ν t) + (∫ x, |G 1 1 t x - 1| ∂ν t) +
          ∫ x, |G 0 1 t x| ∂ν t := by
        exact (integral_add ((h00i t ht).add (h11i t ht)) (h01i t ht)).trans
          (congrArg (fun z : ℝ => z + ∫ x, |G 0 1 t x| ∂ν t)
            (integral_add (h00i t ht) (h11i t ht)))
      rw [intervalIntegral.integral_congr (fun t ht => hp t (uIcc_of_le hsd.le ▸ ht)),
        intervalIntegral.integral_add (hi00.add hi11) hi01,
        intervalIntegral.integral_add hi00 hi11]
    have h00 := he 0 0
    have h11 := he 1 1
    have h01 := he 0 1
    simp only [ite_true] at h00 h11
    simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false, sub_zero] at h01
    rw [hsum]
    change (∫ t in s..d, ∫ x, |G 0 0 t x - 1| ∂ν t) ≤ η * r ^ 2 at h00
    change (∫ t in s..d, ∫ x, |G 1 1 t x - 1| ∂ν t) ≤ η * r ^ 2 at h11
    change (∫ t in s..d, ∫ x, |G 0 1 t x| ∂ν t) ≤ η * r ^ 2 at h01
    linarith only [h00, h11, h01]
  have hEsub : (∫ t in v..w, ∫ x, E t x ∂ν t) ≤ 3 * η * r ^ 2 :=
    (intervalIntegral.integral_mono_interval hsv hvw.le hwd
      (Filter.Eventually.of_forall (fun t => integral_nonneg
        (fun x => by dsimp only [E]; positivity))) (htint E hEc)).trans hEbound
  have hpoint1 (t : ℝ) (x : M) :
      |regularizedGradientLength g (y 0) 0 t x - 1| ≤ 2 * E t x := by
    let a := normGradSqFun (g t) (y 0 t) x
    have ha0 : 0 ≤ a := normGradSqFun_nonneg _ _ _
    have hs := Real.sq_sqrt ha0
    have hn := Real.sqrt_nonneg a
    have hab : |Real.sqrt a - 1| ≤ |a - 1| := by
      calc
        _ ≤ |Real.sqrt a - 1| * (Real.sqrt a + 1) :=
          le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hn])
        _ = |a - 1| := by
          rw [← abs_of_nonneg (by linarith only [hn] : 0 ≤ Real.sqrt a + 1), ← abs_mul]
          congr 1
          nlinarith only [hs]
    have he : |a - 1| ≤ 2 * E t x := by
      change |G 0 0 t x - 1| ≤ 2 * E t x
      dsimp only [E]
      linarith only [abs_nonneg (G 0 0 t x - 1), abs_nonneg (G 1 1 t x - 1),
        abs_nonneg (G 0 1 t x)]
    simpa only [regularizedGradientLength, zero_pow (by decide : 2 ≠ 0), add_zero,
      a] using hab.trans he
  have hpoint2 (t : ℝ) (x : M) :
      |regularizedOrderedTwoJacobian g y 0 t x - 1| ≤ 2 * E t x := by
    have hh := sqrt_two_gradient_gram_error_sq_le (g t) x
      (gradientFun (g t) (y 0 t) x) (gradientFun (g t) (y 1 t) x)
    have hsum : (G 0 0 t x - 1) ^ 2 + (G 1 1 t x - 1) ^ 2 + G 0 1 t x ^ 2 ≤
        E t x ^ 2 := by
      dsimp only [E]
      nlinarith only [sq_abs (G 0 0 t x - 1), sq_abs (G 1 1 t x - 1),
        sq_abs (G 0 1 t x), mul_nonneg (abs_nonneg (G 0 0 t x - 1))
          (abs_nonneg (G 1 1 t x - 1)), mul_nonneg (abs_nonneg (G 0 0 t x - 1))
          (abs_nonneg (G 0 1 t x)), mul_nonneg (abs_nonneg (G 1 1 t x - 1))
          (abs_nonneg (G 0 1 t x))]
    apply (sq_le_sq₀ (abs_nonneg _) (by dsimp only [E]; positivity)).mp
    rw [sq_abs]
    simp only [regularizedOrderedTwoJacobian, zero_pow (by decide : 2 ≠ 0), add_zero,
      normSq_orderedDifferentialTensor_two_div_two_eq_gradient_gram]
    change (Real.sqrt (G 0 0 t x * G 1 1 t x - G 0 1 t x ^ 2) - 1) ^ 2 ≤ _
    nlinarith only [hh, hsum, sq_nonneg (E t x)]
  have hfinal (U : ℝ → M → ℝ)
      (hUc : ContinuousOn (Function.uncurry U) (Icc s d ×ˢ univ))
      (hpoint : ∀ t x, |U t x - 1| ≤ 2 * E t x) :
      r ^ 2 / 4 ≤ ∫ t in v..w, ∫ x, U t x ∂ν t := by
    have hstep (t : ℝ) (ht : t ∈ Icc v w) :
        1 - 2 * (∫ x, E t x ∂ν t) ≤ ∫ x, U t x ∂ν t := by
      let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
        (htime (hsub ht)).1 (htime (hsub ht)).2 hTb p
      have hm := integral_mono ((integrable_const (1 : ℝ)).sub
        ((hi E hEc t (hsub ht)).const_mul 2)) (hi U hUc t (hsub ht)) (fun x => by
          have hh := (abs_le.mp (hpoint t x)).1
          change 1 - 2 * E t x ≤ U t x
          linarith only [hh])
      change (∫ x, 1 - 2 * E t x ∂ν t) ≤ ∫ x, U t x ∂ν t at hm
      simpa only [integral_sub (integrable_const (1 : ℝ))
        ((hi E hEc t (hsub ht)).const_mul 2), integral_const, probReal_univ, one_smul,
          integral_const_mul] using hm
    have hu : IntervalIntegrable (fun t => ∫ x, U t x ∂ν t) volume v w :=
      (htint U hUc).mono_set (by
      simpa only [uIcc_of_le hvw.le, uIcc_of_le hsd.le] using hsub)
    have he : IntervalIntegrable (fun t => ∫ x, E t x ∂ν t) volume v w :=
      (htint E hEc).mono_set (by
      simpa only [uIcc_of_le hvw.le, uIcc_of_le hsd.le] using hsub)
    have hm := intervalIntegral.integral_mono_on hvw.le
      (intervalIntegrable_const.sub (he.const_mul 2)) hu hstep
    rw [intervalIntegral.integral_sub intervalIntegrable_const (he.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul, mul_one] at hm
    have hn := mul_le_mul_of_nonneg_right hη.2 (sq_nonneg r)
    dsimp only [v, w] at hm
    linarith only [hm, hEsub, hn]
  exact ⟨hfinal _ hUc1 hpoint1, hfinal _ hUc2 hpoint2⟩
end RicciFlow.Bamler.Structure
