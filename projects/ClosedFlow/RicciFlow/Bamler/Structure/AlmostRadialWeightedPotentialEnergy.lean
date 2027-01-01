/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPotential
import RicciFlow.Bamler.Structure.WeightedPotentialMoments
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateLp

/-! # Uniform doubled-weight absolute radial-potential energy

The centered potential moment, actual exponential mass and fourth coordinate
moments control the actual radial function, including an empty coordinate family.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual absolute radial-potential energy is integrable with a uniform
homogeneous fourth-degree doubled-exponential-weight bound. -/
theorem IsStrongSplittingMap.almostRadial_doubled_weight_abs_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ (min ε (1 / 4)) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 8))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let F := fun t => ∫ x, |almostRadialPotential S.base.metric K T r p y t x| *
      Real.exp (2 * α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (4 * weightedPotentialMomentBound (Module.finrank ℝ E) Y 1 +
          2 * (Module.finrank ℝ E : ℝ) * Real.exp ((Module.finrank ℝ E : ℝ) + 1) +
          12 * (k : ℝ) * Real.sqrt (Real.exp ((Module.finrank ℝ E : ℝ) + 1))) *
          r ^ 4 / ε ^ 2 := by
  classical
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let N : ℝ := Module.finrank ℝ E
  let W := pointedNashEntropy g K (T - r ^ 2) T p
  let f := fun t x => kernelPotential g K t T p x
  let w := fun t x => Real.exp (2 * α * f t x)
  let P := weightedPotentialMomentBound (Module.finrank ℝ E) Y 1
  let C := Real.exp (N + 1)
  let D := 4 * P + 2 * N * C + 12 * (k : ℝ) * Real.sqrt C
  let F := fun t x => |almostRadialPotential g K T r p y t x| * w t x
  let η := min ε (1 / 4 : ℝ)
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hη0 : 0 < η := lt_min hε.1 (by norm_num)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hhalf : δ ≤ ε / 2 := by linarith only [hsmall, hηsq, hηε]
  have hδε : δ ≤ ε := by linarith only [hhalf, hε.1]
  have hδ1 := hδε.trans_lt hε.2
  have hfour : (4 : ℝ) ≤ η⁻¹ := by
    have hh : η ≤ 1 / 4 := min_le_right _ _
    simpa only [one_div, inv_inv] using inv_anti₀ hη0 hh
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have hηsub : Icc s d ⊆ Icc (splittingStart T η r) (splittingEnd T η r) :=
    Icc_subset_Icc
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T)
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hoδ := splitting_time_order (T := T) hδ hδ1 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht =>
    ⟨(htime ht).1, ht.2.trans_lt ho.2⟩
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hfc := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono hbefore Subset.rfl)
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hfc.continuousOn)
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    (almostRadialPotential_contMDiffOn hK hTb hbefore hys r p).continuousOn.abs.mul hw
  have hFt := hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime F hFc
  have hflowδ := (Ioo_subset_Ioo ha le_rfl).trans hflow
  have hcarrierδ := (Icc_subset_Icc le_rfl hoδ.2.le).trans hss.time_domain
  have hK' := hK.restrict hg ha (hoδ.1.trans hoδ.2) hTb
  have hg' := hg.mono ha hTb
  have hmass (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, w t x ∂ν t) ≤ C :=
    hss.integral_exp_potential_le hS hK hg ha hTb hflow hδε
      ⟨by linarith only [hα.1], by linarith only [hα.2]⟩ ht
  have hD : 0 ≤ D := by
    have hP0 := weightedPotentialMomentBound_nonneg (Module.finrank ℝ E) Y 1
    dsimp only [D, P, N, C]
    positivity
  have hmean (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, F t x ∂ν t) ≤ (T - t) * D := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hτ : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
    have hspace (v : M → ℝ) (hv : Continuous v) : Integrable v (ν t) :=
      hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hft : Continuous (f t) := continuousOn_univ.mp (hfc.continuousOn.uncurry_left t ht)
    have hwt : Continuous (w t) := continuousOn_univ.mp (hw.uncurry_left t ht)
    have hyt (i : Fin k) : Continuous (y i t) :=
      continuousOn_univ.mp ((hys i).continuousOn.uncurry_left t ht)
    have hPi := hspace (fun x => |f t x - (N / 2 + W)| * w t x)
      ((hft.sub continuous_const).abs.mul hwt)
    have hwi := hspace (w t) hwt
    have hYi (i : Fin k) := hspace (fun x => y i t x ^ 2 * w t x) ((hyt i).pow 2 |>.mul hwt)
    have hY (i : Fin k) : (∫ x, y i t x ^ 2 * w t x ∂ν t) ≤
        12 * (T - t) * Real.sqrt C := by
      have hcs := integral_sqrt_mul_sqrt_le
        (hspace (fun x => (y i t x ^ 2) ^ 2) ((hyt i).pow 2 |>.pow 2))
        (hspace (fun x => w t x ^ 2) (hwt.pow 2))
        (fun x => sq_nonneg _) (fun x => sq_nonneg _)
      have hw0 (x : M) : 0 ≤ w t x := (Real.exp_pos _).le
      simp only [Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (hw0 _)] at hcs
      have hy4 := hy.even_moment_le_on_epsilon_band hS hK hg ha hTb hflowδ hcarrierδ
        hδ ⟨hη0, hη1⟩ hsmall hr (hηsub ht) (m := 2) (by omega) (by norm_num; exact hfour) i
      norm_num only [Nat.cast_ofNat] at hy4
      have hy4' : (∫ x, (y i t x ^ 2) ^ 2 ∂ν t) ≤ (12 * (T - t)) ^ 2 := by
        have hab : 6 * (T - t) * (1 + δ) ≤ 12 * (T - t) := by
          nlinarith only [mul_nonneg hτ (sub_nonneg.mpr hδ1.le)]
        simpa only [← pow_mul] using hy4.trans
          (pow_le_pow_left₀ (by positivity : 0 ≤ 6 * (T - t) * (1 + δ)) hab 2)
      have hw2 (x : M) : w t x ^ 2 = Real.exp (4 * α * f t x) := by
        dsimp only [w]
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      have hm2 : (∫ x, w t x ^ 2 ∂ν t) ≤ C := by
        simp_rw [hw2]
        exact hss.integral_exp_potential_le hS hK hg ha hTb hflow hδε
          ⟨by linarith only [hα.1], by linarith only [hα.2]⟩ ht
      have hb := hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hy4')
        (Real.sqrt_le_sqrt hm2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      simpa only [Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hτ)] using hb
    have hP : (∫ x, |f t x - (N / 2 + W)| * w t x ∂ν t) ≤ P := by
      simpa only [SolutionOn.family_metric, pow_one, f, N, W, w, ν, P, g] using
        (hss.weighted_potential_moment_integrable_and_le hS hK' hg' le_rfl le_rfl hflowδ
          hss.time_domain hε hhalf
          ⟨by linarith only [hα.1], by linarith only [hα.2]⟩ hanchor ht 1).2
    have hpoint (x : M) : F t x ≤
        4 * (T - t) * (|f t x - (N / 2 + W)| * w t x) +
          (2 * N * (T - t)) * w t x + ∑ i : Fin k, y i t x ^ 2 * w t x := by
      have hfabs : |f t x - W| ≤ |f t x - (N / 2 + W)| + N / 2 := by
        have hh := abs_add_le (f t x - (N / 2 + W)) (N / 2)
        have hN : 0 ≤ N / 2 := by positivity
        rw [abs_of_nonneg hN] at hh
        calc
          _ = |(f t x - (N / 2 + W)) + N / 2| := congrArg abs (by ring)
          _ ≤ _ := hh
      have hqabs : |almostRadialPotential g K T r p y t x| ≤
          4 * (T - t) * |f t x - W| + ∑ i : Fin k, y i t x ^ 2 := by
        have hh := abs_sub (4 * (T - t) * (f t x - W)) (∑ i : Fin k, y i t x ^ 2)
        simpa only [almostRadialPotential, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hτ,
          abs_of_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg (y i t x)))] using hh
      have hb := mul_le_mul_of_nonneg_right
        (hqabs.trans (add_le_add (mul_le_mul_of_nonneg_left hfabs (by positivity)) le_rfl))
        (Real.exp_pos (2 * α * f t x)).le
      calc
        F t x ≤ (4 * (T - t) * (|f t x - (N / 2 + W)| + N / 2) +
            ∑ i : Fin k, y i t x ^ 2) * w t x := hb
        _ = _ := by rw [add_mul, Finset.sum_mul]; ring
    have hFi := hspace (F t) (continuousOn_univ.mp (hFc.uncurry_left t ht))
    have hright := ((hPi.const_mul (4 * (T - t))).add
      (hwi.const_mul (2 * N * (T - t)))).add (integrable_finsetSum Finset.univ (fun i _ => hYi i))
    have hb := integral_mono hFi hright hpoint
    simp only [Pi.add_apply] at hb
    have heq := integral_add ((hPi.const_mul (4 * (T - t))).add
      (hwi.const_mul (2 * N * (T - t))))
      (integrable_finsetSum Finset.univ (fun i _ => hYi i))
    simp only [Pi.add_apply] at heq
    rw [heq, integral_add (hPi.const_mul (4 * (T - t))) (hwi.const_mul (2 * N * (T - t))),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ => hYi i)] at hb
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ => hY i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hfirst := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 4 * (T - t))
    have hsecond := mul_le_mul_of_nonneg_left (hmass t ht)
      (by positivity : 0 ≤ 2 * N * (T - t))
    exact hb.trans ((add_le_add (add_le_add hfirst hsecond) hsum).trans_eq
      (by dsimp only [D]; ring))
  have hbound (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, F t x ∂ν t) ≤ (r ^ 2 / ε) * D := by
    apply (hmean t ht).trans
    apply mul_le_mul_of_nonneg_right _ hD
    have hh := ht.1
    dsimp only [s, splittingStart] at hh
    rw [div_eq_mul_inv]
    linarith only [hh]
  have hb := intervalIntegral.integral_mono_on (μ := volume) ho.1.le
    (hFt.intervalIntegrable_of_Icc ho.1.le) (intervalIntegrable_const (c := (r ^ 2 / ε) * D))
    hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  have hlength : d - s ≤ r ^ 2 / ε := by
    dsimp only [d, s, splittingStart, splittingEnd]
    have hh := mul_nonneg hε.1.le (sq_nonneg r)
    rw [div_eq_mul_inv]
    linarith only [hh]
  refine ⟨hFt.integrableOn_Icc, hb.trans ?_⟩
  calc
    _ ≤ (r ^ 2 / ε) * ((r ^ 2 / ε) * D) :=
      mul_le_mul_of_nonneg_right hlength
        (mul_nonneg (div_nonneg (sq_nonneg r) hε.1.le) hD)
    _ = _ := by dsimp only [D, P, C, N]; ring

end RicciFlow.Bamler.Structure
