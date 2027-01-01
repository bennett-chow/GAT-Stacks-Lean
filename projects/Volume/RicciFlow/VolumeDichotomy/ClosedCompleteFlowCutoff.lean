/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Integration.RadialIntegralParameter
import DifferentialGeometry.Topology.Manifold.CompactCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Compact smooth tests with small derivative along a complete flow

The cutoff equals one on a given compact set. Averaging a larger compactly
supported bump over a finite flow tube bounds its derivative along the
orbits independently of the derivatives of the bump.
-/

noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

/-- A complete smooth action of the real line admits compact cutoffs whose
orbital derivative is at most the reciprocal of the averaging time. -/
theorem closedLine_compact_cutoff_for_complete_flow
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (φ : ℝ → M → M) (smooth : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry φ))
    (zero : ∀ x, φ 0 x = x) (add : ∀ s t x, φ s (φ t x) = φ (s + t) x)
    {K : Set M} (hK : IsCompact K) {T : ℝ} (hT : 0 < T) :
    ∃ χ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x ∈ K, χ x = 1) ∧
      ∀ x, ∃ d : ℝ, HasDerivAt (fun s => χ (φ s x)) d 0 ∧ |d| ≤ 1 / T := by
  classical
  let tube := uncurry φ '' (Icc (0 : ℝ) T ×ˢ K)
  have compact : IsCompact tube := (isCompact_Icc.prod hK).image smooth.continuous
  obtain ⟨β, hβ, supp, _, unit, one⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := 𝓘(ℝ, E))
      compact isOpen_univ (subset_univ _)
  let f (x : M) (t : ℝ) := β (φ t x)
  have orbit (x : M) : Continuous (f x) := hβ.continuous.comp
    (smooth.continuous.comp (continuous_id.prodMk continuous_const))
  let χ (x : M) := ∫ t in (0 : ℝ)..1, f x (t * T)
  have avg (x : M) : χ x = T⁻¹ * ∫ t in (0 : ℝ)..T, f x t := by
    simpa only [χ, zero_mul, one_mul, smul_eq_mul] using
      intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (f x) hT.ne'
  have tubeOne (x : M) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Icc 0 T) : f x t = 1 :=
    (subset_of_mem_nhdsSet one ⟨(t,x), ⟨ht,hx⟩, rfl⟩)
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · have joint : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (uncurry f) :=
      hβ.comp (smooth.comp (contMDiff_snd.prodMk contMDiff_fst))
    have int := DifferentialGeometry.Integral.contMDiffOn_radialIntegral_joint
      (IP := 𝓘(ℝ, E)) (f := f) (⊤ : ℕ∞) 0 isOpen_univ isOpen_univ (starConvex_univ 0)
      (joint.contMDiffOn : ContMDiffOn _ _ _ _ (univ ×ˢ univ))
    have sl : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ)) ∞ (fun x : M => (x,T)) :=
      contMDiff_id.prodMk contMDiff_const
    have smoothAvg := int.comp sl.contMDiffOn (s := univ) (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    simpa only [contMDiffOn_univ, comp_def, DifferentialGeometry.Integral.radialIntegral,
      pow_zero, one_smul, smul_eq_mul, one_mul, χ] using smoothAvg
  · let back := uncurry φ '' (Icc (-T) (0 : ℝ) ×ˢ tsupport β)
    have hb : IsCompact back := (isCompact_Icc.prod supp).image smooth.continuous
    apply HasCompactSupport.of_support_subset_isCompact hb
    intro x hx
    by_contra outside
    apply hx
    rw [avg]
    have vanish (t : ℝ) (ht : t ∈ uIcc 0 T) : f x t = 0 := by
      rw [uIcc_of_le hT.le] at ht
      change β (φ t x) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hit
      apply outside
      refine ⟨(-t, φ t x), ⟨⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩, hit⟩, ?_⟩
      simp only [uncurry_apply_pair, add, neg_add_cancel, zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) vanish]
    simp
  · intro x
    rw [avg]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hT.le) (intervalIntegral.integral_nonneg_of_forall hT.le
        (fun t => (unit _).1))
    · have bound := intervalIntegral.integral_mono_on (μ := volume) hT.le
        ((orbit x).intervalIntegrable ..)
        (intervalIntegrable_const (c := (1 : ℝ))) (fun t _ => (unit (φ t x)).2)
      have mass : (∫ t in (0 : ℝ)..T, f x t) ≤ T := by simpa using bound
      simpa only [inv_mul_cancel₀ hT.ne'] using
        mul_le_mul_of_nonneg_left mass (inv_nonneg.mpr hT.le)
  · intro x hx
    rw [avg, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))
      (fun t ht => tubeOne x hx t (uIcc_of_le hT.le ▸ ht))]
    simp [hT.ne']
  · intro x
    let F (s : ℝ) := ∫ t in (0 : ℝ)..s, f x t
    have deriv (s : ℝ) : HasDerivAt F (f x s) s :=
      intervalIntegral.integral_hasDerivAt_right ((orbit x).intervalIntegrable ..)
        (orbit x).stronglyMeasurable.stronglyMeasurableAtFilter (orbit x).continuousAt
    have law (s : ℝ) : χ (φ s x) = T⁻¹ * (F (T + s) - F s) := by
      rw [avg]
      congr 1
      change (∫ t in (0 : ℝ)..T, β (φ t (φ s x))) = _
      simp_rw [add]
      change (∫ t in (0 : ℝ)..T, f x (t+s)) = _
      rw [intervalIntegral.integral_comp_add_right, zero_add]
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((orbit x).intervalIntegrable 0 s) ((orbit x).intervalIntegrable s (T+s))
      change _ = (∫ t in (0 : ℝ)..T+s, f x t) - ∫ t in (0 : ℝ)..s, f x t
      linarith
    have d := ((deriv (T+0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add T)).sub (deriv 0)
    refine ⟨T⁻¹ * (f x T - f x 0), ?_, ?_⟩
    · simp only [funext law]
      simpa only [add_zero, mul_one, comp_def, id_eq, Pi.sub_apply] using d.const_mul T⁻¹
    · rw [abs_mul, abs_of_pos (inv_pos.mpr hT), one_div]
      have dist : |f x T - f x 0| ≤ 1 := abs_le.mpr
        ⟨by linarith [(unit (φ T x)).1, (unit (φ 0 x)).2], by linarith [(unit (φ T x)).2,
          (unit (φ 0 x)).1]⟩
      exact mul_le_of_le_one_right (inv_nonneg.mpr hT.le) dist

end RicciFlow.VolumeDichotomy
