/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplitting
import RicciFlow.Bamler.Structure.AlmostStatic
import RicciFlow.Analysis.Heat.Evolving.KernelRelativeTerminalContinuity
import DifferentialGeometry.Geometry.Curvature.Metric.Defs

/-! # Actual split/static tests at a nearby earlier pole

A domination of the actual new conjugate measures controls nonnegative Gram
and Ricci energies. One conserved new mean re-centers every caloric coordinate.
For the SIGNED scalar mean, the old lower bound is first added to make the
integrand nonnegative; the new probability normalization is then subtracted.
No unsigned-integral comparison is applied directly to scalar curvature.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure

private theorem band_lintegral_le_of_measure_domination
    {α : Type*} [MeasurableSpace α] (μ ν : ℝ → Measure α) (F : ℝ → α → ℝ≥0∞)
    {U V : Set ℝ} (hU : MeasurableSet U) (hUV : U ⊆ V)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμν : ∀ t ∈ U, μ t ≤ c • ν t) :
    (∫⁻ t in U, ∫⁻ x, F t x ∂μ t) ≤ c * ∫⁻ t in V, ∫⁻ x, F t x ∂ν t := by
  calc
    _ ≤ ∫⁻ t in U, c * ∫⁻ x, F t x ∂ν t := by
      apply setLIntegral_mono' hU
      intro t ht
      simpa only [lintegral_smul_measure, smul_eq_mul] using
        (lintegral_mono' (hμν t ht) (le_refl (F t)))
    _ = c * ∫⁻ t in U, ∫⁻ x, F t x ∂ν t := lintegral_const_mul' _ _ hc
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hUV) c

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Transfer to the actual new pole and kernel, with a freshly conserved
mean-zero vector. The explicit error budget is weightFactorδ ≤ εr². -/
theorem IsStronglySplit.transfer_pole_of_measure_domination
    {g : ℝ → SmoothRiemannianMetric I M} {K L : KernelFunction M}
    {a b T T' δ ε r weightFactor : ℝ} {p : M} {k : ℤ}
    (h : IsStronglySplit g K T δ 1 p k) (hL : IsEvolvingHeatKernel g a b L)
    (ha : a ≤ splittingStart T' ε r) (hTb : T' ≤ b)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (hweightFactor : 0 ≤ weightFactor)
    (hband : Icc (splittingStart T' ε r) (splittingEnd T' ε r) ⊆
      Icc (splittingStart T δ 1) (splittingEnd T δ 1))
    (hdom : ∀ t ∈ Icc (splittingStart T' ε r) (splittingEnd T' ε r),
      conjugateKernelMeasure g L T' p t ≤ ENNReal.ofReal weightFactor • conjugateKernelMeasure g
          K T p t)
    (hbudget : weightFactor * δ ≤ ε * r ^ 2) : IsStronglySplit g L T' ε r p k := by
  obtain ⟨y, hy⟩ := h
  have hsmooth (i : Fin k.toNat) := (hy.smooth i).mono (prod_mono hband Subset.rfl)
  have hheat (i : Fin k.toNat) (t : ℝ)
      (ht : t ∈ Icc (splittingStart T' ε r) (splittingEnd T' ε r)) (x : M) :=
    (hy.heat i t (hband ht) x).mono hband
  have hgram (i j : Fin k.toNat) : splittingGramError g L T' ε r p y i j ≤ ENNReal.ofReal ε := by
    let F (t : ℝ) (x : M) := ENNReal.ofReal |(g t).inner x
      (Geometry.Operator.gradientFun (g t) (y i t) x)
      (Geometry.Operator.gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)|
    have hh := band_lintegral_le_of_measure_domination
      (fun t => conjugateKernelMeasure g L T' p t) (fun t => conjugateKernelMeasure g K T p t)
      F measurableSet_Icc hband ENNReal.ofReal_ne_top hdom
    have hold := hy.gram i j
    simp only [splittingGramError, inv_one, one_pow, ENNReal.ofReal_one, one_mul] at hold
    have hreal : r⁻¹ ^ 2 * (weightFactor * δ) ≤ ε := by
      calc
        _ ≤ r⁻¹ ^ 2 * (ε * r ^ 2) := mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)
        _ = ε := by field_simp [hr.ne']
    change ENNReal.ofReal (r⁻¹ ^ 2) * (∫⁻ t in _, ∫⁻ x, F t x ∂_) ≤ _
    apply (mul_le_mul_right (hh.trans (mul_le_mul_right hold _)) _).trans
    rw [← ENNReal.ofReal_mul hweightFactor, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hreal
  obtain ⟨v, hv⟩ := exists_strongSplittingMap_sub_const hL ha hTb hε.1 hε.2 hr p y
    hsmooth hheat hgram
  exact ⟨_, hv⟩

omit [I.Boundaryless] in
/-- Actual literal staticity transfers with tolerance 2δ under a three-halves
measure bound, at any radius at most one. The original full source carrier
is retained and the signed scalar-mean argument uses probability mass one. -/
theorem IsAlmostStatic.transfer_pole_two_mul_of_measure_domination
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {K L : KernelFunction M} {a b a' b' T T' δ r : ℝ} {p : M}
    (h : IsAlmostStatic S K T δ 1 p)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hL : IsEvolvingHeatKernel S.base.metric a' b' L)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b)
    (ha' : a' ≤ splittingStart T' (2 * δ) r) (hTb' : T' ≤ b')
    (hδ : δ < 1 / 2) (hr : r ∈ Ioc (0 : ℝ) 1) (hT'T : T' ≤ T)
    (hband : Icc (splittingStart T' (2 * δ) r) (splittingEnd T' (2 * δ) r) ⊆
      Icc (splittingStart T δ 1) (splittingEnd T δ 1))
    (hdom : ∀ t ∈ Icc (splittingStart T' (2 * δ) r) (splittingEnd T' (2 * δ) r),
      conjugateKernelMeasure S.base.metric L T' p t ≤
        ENNReal.ofReal (3 / 2 : ℝ) • conjugateKernelMeasure S.base.metric K T p t) :
    IsAlmostStatic S L T' (2 * δ) r p := by
  have hδpos : 0 < δ := h.epsilon_pos
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hδpos, by linarith only [hδ]⟩
  have hneworder := splitting_time_order (T := T') hε.1 hε.2 hr.1
  have hstart := (hband ⟨le_rfl, hneworder.1.le⟩).1
  have hrsq : r ^ 2 ≤ 1 := by nlinarith only [hr.1, hr.2]
  refine ⟨hε.1, hε.2, hr.1, (Icc_subset_Icc hstart hT'T).trans h.time_domain, ?_, ?_, ?_⟩
  · let F (t : ℝ) (x : M) := ENNReal.ofReal
      (Tensor0SBundle.normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
    have hh := band_lintegral_le_of_measure_domination
      (fun t => conjugateKernelMeasure S.base.metric L T' p t)
      (fun t => conjugateKernelMeasure S.base.metric K T p t) F measurableSet_Icc hband
      ENNReal.ofReal_ne_top hdom
    have hold := h.ricci_energy
    simp only [staticRicciEnergy, one_pow, ENNReal.ofReal_one, one_mul] at hold
    have hreal : r ^ 2 * ((3 / 2 : ℝ) * δ) ≤ 2 * δ := by
      have hh' := mul_le_mul_of_nonneg_right hrsq (by positivity : 0 ≤ (3 / 2 : ℝ) * δ)
      nlinarith only [hh', h.epsilon_pos]
    change ENNReal.ofReal (r ^ 2) * (∫⁻ t in _, ∫⁻ x, F t x ∂_) ≤ _
    apply (mul_le_mul_right (hh.trans (mul_le_mul_right hold _)) _).trans
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hreal
  · intro t ht
    have htold := hband ht
    have htT := htold.2.trans_lt (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one
      (by norm_num : (0 : ℝ) < 1)).2
    have htT' := ht.2.trans_lt hneworder.2
    let μ := conjugateKernelMeasure S.base.metric K T p t
    let ν := conjugateKernelMeasure S.base.metric L T' p t
    let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate (ha.trans htold.1) htT.le
        hTb p
    let : IsProbabilityMeasure ν := hL.isProbabilityMeasure_conjugate (ha'.trans ht.1) htT'.le
        hTb' p
    let R := metricScalarAt (S.base.metric t)
    have hcont : Continuous R := (metricScalar_smooth (S.base.metric t)).continuous
    have hμ : Integrable R μ := hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hν : Integrable R ν := hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnonneg (x : M) : 0 ≤ R x + δ := by
      have hh := h.scalar_lower t htold x
      simp only [inv_one, one_pow, mul_one] at hh
      dsimp only [R]
      linarith only [hh]
    have hh := integral_mono_measure (hdom t ht) (Eventually.of_forall hnonneg)
      ((hμ.add (integrable_const δ)).smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2),
        smul_eq_mul] at hh
    have hμeq : (∫ x, (R x + δ) ∂μ) = (∫ x, R x ∂μ) + δ := by
      rw [integral_add hμ (integrable_const δ)]; simp
    have hνeq : (∫ x, (R x + δ) ∂ν) = (∫ x, R x ∂ν) + δ := by
      rw [integral_add hν (integrable_const δ)]; simp
    rw [hμeq, hνeq] at hh
    have hold := h.scalar_upper t htold
    change (∫ x, R x ∂ν) ≤ 2 * δ
    change (∫ x, R x ∂μ) ≤ δ at hold
    nlinarith only [hh, hold]
  · intro t ht x
    have hh := h.scalar_lower t (hband ht) x
    simp only [inv_one, one_pow, mul_one] at hh
    have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr.1).mpr hr.2
    have hs : 1 ≤ r⁻¹ ^ 2 := one_le_pow₀ hinv
    have hb := mul_le_mul_of_nonneg_left hs hε.1.le
    nlinarith only [hb, hh, h.epsilon_pos]

/-- Simultaneous transfer of the actual one-coordinate and literal static
tests. The three-quarter radius-square margin pays the Gram normalization;
the same conserved re-centering vector is used across the entire new band. -/
theorem oneSplit_static_transfer_pole_two_mul
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {K L : KernelFunction M} {a b a' b' T T' δ r : ℝ} {p : M}
    (hsplit : IsStronglySplit S.base.metric K T δ 1 p 1)
    (hstatic : IsAlmostStatic S K T δ 1 p)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hL : IsEvolvingHeatKernel S.base.metric a' b' L)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b)
    (ha' : a' ≤ splittingStart T' (2 * δ) r) (hTb' : T' ≤ b')
    (hδ : δ < 1 / 2) (hr : r ∈ Ioc (0 : ℝ) 1) (hrsq : (3 / 4 : ℝ) ≤ r ^ 2)
    (hT'T : T' ≤ T)
    (hband : Icc (splittingStart T' (2 * δ) r) (splittingEnd T' (2 * δ) r) ⊆
      Icc (splittingStart T δ 1) (splittingEnd T δ 1))
    (hdom : ∀ t ∈ Icc (splittingStart T' (2 * δ) r) (splittingEnd T' (2 * δ) r),
      conjugateKernelMeasure S.base.metric L T' p t ≤
        ENNReal.ofReal (3 / 2 : ℝ) • conjugateKernelMeasure S.base.metric K T p t) :
    IsStronglySplit S.base.metric L T' (2 * δ) r p 1 ∧ IsAlmostStatic S L T' (2 * δ) r p := by
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hstatic.epsilon_pos, by linarith only [hδ]⟩
  have hbudget : (3 / 2 : ℝ) * δ ≤ (2 * δ) * r ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hrsq hε.1.le
    nlinarith only [hh]
  exact ⟨hsplit.transfer_pole_of_measure_domination hL ha' hTb' hε hr.1
    (by norm_num) hband hdom hbudget,
    hstatic.transfer_pole_two_mul_of_measure_domination hK hL ha hTb ha' hTb' hδ hr hT'T hband hdom⟩

end RicciFlow.Bamler.Structure
