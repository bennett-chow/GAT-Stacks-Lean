/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Time splitting for bounded production

An integrated basepoint budget and a square-root comparison control the early
part of the time integral. The final interval costs only its length times the
source bound. Integrability is explicit; no Bochner integral is used as a
substitute for proving integrability.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace MeasureTheory
/-- Cauchy-Schwarz for a nonnegative integrable function on a finite measure
space, including the integrability of its square root. -/
theorem integrable_sqrt_and_integral_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (hpos : 0 ≤ᵐ[μ] f) :
    Integrable (fun x => Real.sqrt (f x)) μ ∧
      (∫ x, Real.sqrt (f x) ∂μ) ≤
        Real.sqrt (μ.real univ) * Real.sqrt (∫ x, f x ∂μ) := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have he : (fun x => Real.sqrt (f x) ^ 2) =ᵐ[μ] f := by
    filter_upwards [hpos] with x hx
    exact Real.sq_sqrt hx
  have h2 : MemLp (fun x => Real.sqrt (f x)) 2 μ :=
    (memLp_two_iff_integrable_sq hm).mpr (hf.congr he.symm)
  refine ⟨h2.integrable (by norm_num), ?_⟩
  have h1 : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : X => show (0 : ℝ) ≤ 1 by norm_num))
    (Eventually.of_forall (fun x => Real.sqrt_nonneg (f x)))
    (by simpa using h1) (by simpa using h2)
  simpa only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    integral_congr_ae he, ← Real.sqrt_eq_rpow] using hh
end MeasureTheory

namespace intervalIntegral
/-- The quantitative recent-production estimate as a numerical time-integral
lemma. Only interior values of the two time functions matter. -/
theorem recent_production_bound
    {σ t b η C A ε : ℝ} {f g : ℝ → ℝ}
    (hη : 0 < η) (hgap : η < t - σ) (htb : t ≤ b)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hf : IntervalIntegrable f volume σ t) (hg : IntervalIntegrable g volume σ b)
    (hf0 : ∀ r ∈ Ioo σ t, 0 ≤ f r)
    (hg0 : ∀ r ∈ Ioo σ b, 0 ≤ g r)
    (hbound : ∀ r ∈ Ioo σ t, f r ≤ C)
    (hcompare : ∀ r ∈ Ioo σ (t - η), f r ≤ A * Real.sqrt (C * g r))
    (hbudget : (∫ r in σ..b, g r) ≤ ε) :
    0 ≤ (∫ r in σ..t, f r) ∧
      (∫ r in σ..t, f r) ≤ A * Real.sqrt (C * (b - σ) * ε) + C * η := by
  have hσcut : σ < t - η := by linarith
  have hcutt : t - η < t := by linarith
  have hσt : σ < t := by linarith
  have hσb : σ < b := hσt.trans_le htb
  have hfi : IntervalIntegrable f volume σ (t - η) := hf.mono_set (by
    simp only [uIcc_of_le hσcut.le, uIcc_of_le hσt.le]
    exact Icc_subset_Icc le_rfl hcutt.le)
  have hfj : IntervalIntegrable f volume (t - η) t := hf.mono_set (by
    simp only [uIcc_of_le hcutt.le, uIcc_of_le hσt.le]
    exact Icc_subset_Icc hσcut.le le_rfl)
  have hgi : IntervalIntegrable g volume σ (t - η) := hg.mono_set (by
    simp only [uIcc_of_le hσcut.le, uIcc_of_le hσb.le]
    exact Icc_subset_Icc le_rfl (hcutt.le.trans htb))
  have hgpos : 0 ≤ᵐ[volume.restrict (Ioo σ b)] g :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hg0)
  have hge : 0 ≤ᵐ[volume.restrict (Ioc σ b)] g := by
    simpa only [restrict_Ioo_eq_restrict_Ioc] using hgpos
  have hcg : 0 ≤ᵐ[volume.restrict (Ioc σ (t - η))] (fun r => C * g r) := by
    filter_upwards [hge.filter_mono
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl (hcutt.le.trans htb)) le_rfl))]
      with r hr
    exact mul_nonneg hC hr
  obtain ⟨hsqrt, hcs⟩ := integrable_sqrt_and_integral_le (hgi.1.const_mul C) hcg
  have hsqrti : IntervalIntegrable (fun r => Real.sqrt (C * g r)) volume σ (t - η) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσcut.le).mpr hsqrt
  have hgbound : (∫ r in σ..(t - η), g r) ≤ ε :=
    (integral_mono_interval le_rfl hσcut.le (hcutt.le.trans htb) hge hg).trans hbudget
  have hgint0 : 0 ≤ ∫ r in σ..b, g r := by
    rw [integral_of_le hσb.le]
    exact MeasureTheory.integral_nonneg_of_ae hge
  have hε : 0 ≤ ε := hgint0.trans hbudget
  have hearly : (∫ r in σ..(t - η), f r) ≤
      A * Real.sqrt (C * (b - σ) * ε) := by
    have hi := integral_mono_on_of_le_Ioo hσcut.le hfi (hsqrti.const_mul A) hcompare
    rw [integral_const_mul] at hi
    have hcs' : (∫ r in σ..(t - η), Real.sqrt (C * g r)) ≤
        Real.sqrt (t - η - σ) * Real.sqrt (C * ∫ r in σ..(t - η), g r) := by
      simpa only [integral_of_le hσcut.le, MeasureTheory.integral_const_mul,
        Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hσcut.le)] using hcs
    apply hi.trans
    apply mul_le_mul_of_nonneg_left _ hA
    calc
      _ ≤ Real.sqrt (t - η - σ) *
          Real.sqrt (C * ∫ r in σ..(t - η), g r) := hcs'
      _ ≤ Real.sqrt (t - η - σ) * Real.sqrt (C * ε) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hgbound hC)) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((t - η - σ) * (C * ε)) :=
        (Real.sqrt_mul (sub_nonneg.mpr hσcut.le) _).symm
      _ ≤ Real.sqrt (C * (b - σ) * ε) := by
        apply Real.sqrt_le_sqrt
        nlinarith [mul_nonneg hC hε]
  have hlate : (∫ r in (t - η)..t, f r) ≤ C * η := by
    have hh := integral_mono_on_of_le_Ioo hcutt.le hfj
      (intervalIntegrable_const (c := C)) (fun r hr => hbound r ⟨hσcut.trans hr.1, hr.2⟩)
    rw [integral_const, smul_eq_mul] at hh
    convert hh using 1
    ring
  refine ⟨?_, ?_⟩
  · rw [integral_of_le hσt.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo (fun r hr => hf0 r hr)
  · rw [← integral_add_adjacent_intervals hfi hfj]
    exact add_le_add hearly hlate
end intervalIntegral

namespace RicciFlow.Analysis
/-- The time-splitting estimate implies uniform convergence on an arbitrary
target set. The split is chosen before passing to the limit in the index. -/
theorem tendstoUniformlyOn_zero_of_recent_production_bound
    {ι X : Type*} {l : Filter ι} {S : Set X} {R : ι → X → ℝ} {ε : ι → ℝ}
    {C L M δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hε : Tendsto ε l (𝓝 0))
    (hbound : ∀ η ∈ Ioo (0 : ℝ) δ, ∀ i, ∀ x ∈ S,
      0 ≤ R i x ∧ R i x ≤
        Real.exp (M / (4 * η)) * Real.sqrt (C * L * ε i) + C * η) :
    TendstoUniformlyOn R (fun _ => 0) l S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  let η := min (δ / 2) (e / (2 * (C + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  have hηe : C * η < e / 2 := by
    have hh := min_le_right (δ / 2) (e / (2 * (C + 1)))
    have hc : 0 < 2 * (C + 1) := by positivity
    have hm := (le_div_iff₀ hc).mp hh
    change η * (2 * (C + 1)) ≤ e at hm
    nlinarith
  have ht : Tendsto
      (fun i => Real.exp (M / (4 * η)) * Real.sqrt (C * L * ε i)) l (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero, Function.comp_apply] using
      (Real.continuous_sqrt.tendsto 0 |>.comp (by
        simpa only [mul_zero] using hε.const_mul (C * L))).const_mul
          (Real.exp (M / (4 * η)))
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < e / 2 by positivity))]
    with i hi x hx
  obtain ⟨hR0, hR⟩ := hbound η ⟨hη, hηδ⟩ i x hx
  have hh : R i x < e := by linarith
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hR0] using hh
end RicciFlow.Analysis
