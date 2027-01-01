/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedGradient
import RicciFlow.Bamler.Structure.SelfsimilarBounds
import RicciFlow.Bamler.Structure.AlmostStaticSubband
import RicciFlow.Geometry.Metric.Family.TensorNormContinuity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Fourth potential-gradient moment from selfsimilarity and staticity

Bamler III `eq_nabf4_nab2f2` at exponent zero, combined with the actual
soliton and Ricci energies, supplies the potential term of `eq_nabq2_bound_C`
at power four. No entropy, connectedness or positive dimension is needed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual tau-fourth potential-gradient moment is integrable and has
an explicit sixth-degree radius bound in every tangent dimension. -/
theorem IsAlmostSelfsimilar.potential_gradient_fourth_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M}
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε) :
    let n := (Module.finrank ℝ E : ℝ)
    let F := fun t => ∫ x, (T - t) ^ 4 *
      normGradSqFun (S.base.metric t) (kernelPotential S.base.metric K t T p) x ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        4 * (n + 4) * (4 * δ / ε ^ 3 + 4 * δ / ε ^ 4 + n / (2 * ε ^ 3)) * r ^ 6 := by
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let n := (Module.finrank ℝ E : ℝ)
  let U := r ^ 2 / ε
  let f := fun t => kernelPotential g K t T p
  let Q := fun t x => normGradSqFun (g t) (f t) x
  let D := fun t x => (T - t) * kernelSolitonDefectSq g K t T p x
  let C := fun t x => normSq0S (g t) x 2 (metricRicciAt (g t) x)
  let Hf := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x)
  let F := fun t => ∫ x, (T - t) ^ 4 * Q t x ^ 2 ∂ν t
  let A := fun t => ∫ x, D t x ∂ν t
  let B := fun t => ∫ x, C t x ∂ν t
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hU : 0 ≤ U := div_nonneg (sq_nonneg r) hε.1.le
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hss.epsilon_pos hδε)
      (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have ho := splitting_time_order (T := T) hε.1 hε.2 hss.radius_pos
  have hsd : s ≤ d := ho.1.le
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨(ha.trans hstart).trans ht.1, ht.2.trans ho.2.le⟩
  have hcarrier : Icc s d ⊆ J.carrier :=
    (Icc_subset_Icc hstart ho.2.le).trans hss.time_domain
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (fun t ht => ⟨(htime ht).1, ht.2.trans_lt ho.2⟩) Subset.rfl)
  have hQc : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := f) hm hf).continuousOn
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).mul
      (kernelSolitonDefectSq_continuousOn S hS hK hg (ha.trans hstart)
        ho.1 ho.2 hTb hcarrier p)
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x => metricRicciAt (g t) x) := by
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hCc : ContinuousOn (Function.uncurry C) (Icc s d ×ˢ univ) :=
    continuousOn_normSq0S_family g (fun t x => metricRicciAt (g t) x)
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) hRic
  have hmov (u : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, u t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime u hc
  have hFc : ContinuousOn F (Icc s d) :=
    hmov (fun t x => (T - t) ^ 4 * Q t x ^ 2)
      (((continuousOn_const.sub continuousOn_fst).pow 4).mul (hQc.pow 2))
  have hAi := (hmov D hDc).intervalIntegrable_of_Icc (μ := volume) hsd
  have hBi := (hmov C hCc).intervalIntegrable_of_Icc (μ := volume) hsd
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      F t ≤ 4 * (n + 4) * (4 * U ^ 3 * A t + 4 * U ^ 4 * B t + (n / 2) * U ^ 2) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hτ : 0 < T - t := sub_pos.mpr (ht.2.trans_lt ho.2)
    have hτU : T - t ≤ U := by
      have hh := ht.1
      dsimp only [s, splittingStart] at hh
      dsimp only [U]
      rw [div_eq_mul_inv]
      linarith only [hh]
    have hfs := kernelPotential_contMDiff hK (htime ht).1 (ht.2.trans_lt ho.2) hTb p
    have hi {u : M → ℝ} (hc : Continuous u) : Integrable u (ν t) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hHi := hi (normSq_hessTensorAt_contMDiff (g t) hfs).continuous
    have hDi := hi (continuousOn_univ.mp (hDc.uncurry_left t ht))
    have hCi := hi (continuousOn_univ.mp (hCc.uncurry_left t ht))
    have hpoint (x : M) : (T - t) ^ 4 * Hf t x ≤
        4 * U ^ 3 * D t x + 4 * U ^ 4 * C t x + (n / 2) * U ^ 2 := by
      let R := metricRicciAt (g t) x
      let H := hessTensorAt (g t) (f t) x
      let V := (1 / (2 * (T - t))) • metricTensor0S (g t) x
      have h1 := normSq0S_sub_le (g t) x 2 (R + H - V) R
      rw [show R + H - V - R = H - V by abel] at h1
      have h2 := normSq0S_add_le (g t) x 2 (H - V) V
      rw [sub_add_cancel] at h2
      have hV : normSq0S (g t) x 2 V = n / (4 * (T - t) ^ 2) := by
        dsimp only [V]
        rw [normSq0S_smul]
        have hgN : normSq0S (g t) x 2 (metricTensor0S (g t) x) = n := by
          simpa only [normSq0S_eq_inner, metricTracePair0SAt, n] using
            metricTracePair0SAt_metric (g t) x
        rw [hgN]
        field_simp [hτ.ne']
        ring
      rw [hV] at h2
      have hH : Hf t x ≤ 4 * kernelSolitonDefectSq g K t T p x +
          4 * C t x + n / (2 * (T - t) ^ 2) := by
        change normSq0S (g t) x 2 H ≤ 4 * normSq0S (g t) x 2 (R + H - V) +
          4 * normSq0S (g t) x 2 R + n / (2 * (T - t) ^ 2)
        have hc : 2 * (n / (4 * (T - t) ^ 2)) = n / (2 * (T - t) ^ 2) := by
          field_simp [hτ.ne']
          ring
        linarith only [h1, h2, hc]
      have hh := mul_le_mul_of_nonneg_left hH (pow_nonneg hτ.le 4)
      have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le hτU 3)
        (mul_nonneg hτ.le (kernelSolitonDefectSq_nonneg g K t T p x))
      have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le hτU 4)
        (show 0 ≤ C t x from normSq0S_nonneg _ _ _ _)
      have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hτU 2)
        (div_nonneg hn (by norm_num : (0 : ℝ) ≤ 2))
      have hc : (T - t) ^ 4 * (n / (2 * (T - t) ^ 2)) = (n / 2) * (T - t) ^ 2 := by
        field_simp [hτ.ne']
      dsimp only [D]
      nlinarith only [hh, h₁, h₂, h₃, hc]
    have hmean := integral_mono (hHi.const_mul ((T - t) ^ 4))
      (((hDi.const_mul (4 * U ^ 3)).add (hCi.const_mul (4 * U ^ 4))).add
        (integrable_const ((n / 2) * U ^ 2))) hpoint
    have hab : Integrable (fun x => 4 * U ^ 3 * D t x + 4 * U ^ 4 * C t x) (ν t) :=
      (hDi.const_mul _).add (hCi.const_mul _)
    change (∫ x, (T - t) ^ 4 * Hf t x ∂ν t) ≤
      ∫ x, 4 * U ^ 3 * D t x + 4 * U ^ 4 * C t x + (n / 2) * U ^ 2 ∂ν t at hmean
    rw [integral_add hab (integrable_const _),
      integral_add (hDi.const_mul _) (hCi.const_mul _)] at hmean
    simp only [integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hmean
    have hfour := integral_exp_kernelPotential_gradient_four_le_hessian
      hK (htime ht).1 (ht.2.trans_lt ho.2) hTb p (α := 0) (by norm_num)
    simp only [zero_mul, Real.exp_zero, one_mul] at hfour
    change (∫ x, Q t x ^ 2 ∂ν t) ≤ 4 * (n + 4) * (∫ x, Hf t x ∂ν t) at hfour
    calc
      F t = (T - t) ^ 4 * ∫ x, Q t x ^ 2 ∂ν t := integral_const_mul _ _
      _ ≤ (T - t) ^ 4 * (4 * (n + 4) * ∫ x, Hf t x ∂ν t) :=
        mul_le_mul_of_nonneg_left hfour (pow_nonneg hτ.le 4)
      _ = 4 * (n + 4) * ((T - t) ^ 4 * ∫ x, Hf t x ∂ν t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by positivity)
  have hb := intervalIntegral.integral_mono_on (μ := volume) hsd
    (hFc.intervalIntegrable_of_Icc hsd)
    ((((hAi.const_mul (4 * U ^ 3)).add (hBi.const_mul (4 * U ^ 4))).add
      (intervalIntegrable_const (c := (n / 2) * U ^ 2))).const_mul (4 * (n + 4))) hp
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hAi.const_mul _).add (hBi.const_mul _))
      (intervalIntegrable_const (c := (n / 2) * U ^ 2)),
    intervalIntegral.integral_add (hAi.const_mul _) (hBi.const_mul _)] at hb
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hb
  have hAb : (∫ t in s..d, A t) ≤ δ := by
    rw [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
    exact hss.integral_tensor_defect_le hS hK hg ha hTb hδε hε.2
  have hCb := (hst.ricci_energy_on_subband_le hS hK hg ha hTb hflow hsd hsub).2
  have hBb : (∫ t in s..d, B t) ≤ δ / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hss.radius_pos)).mpr (by simpa only [mul_comm] using hCb)
  have hlen : d - s ≤ U := by
    dsimp only [d, s, U, splittingStart, splittingEnd]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  refine ⟨hFc.integrableOn_Icc, hb.trans ?_⟩
  calc
    _ ≤ 4 * (n + 4) * (4 * U ^ 3 * δ + 4 * U ^ 4 * (δ / r ^ 2) +
        (n / 2) * (U * U ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hAb (by positivity))
          (mul_le_mul_of_nonneg_left hBb (by positivity)))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlen (sq_nonneg U)) (by positivity))) (by positivity)
    _ = _ := by
      dsimp only [U, n]
      field_simp [hss.radius_pos.ne', hε.1.ne']

end RicciFlow.Bamler.Structure
