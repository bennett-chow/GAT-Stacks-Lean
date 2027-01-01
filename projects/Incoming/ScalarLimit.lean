/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarMonotone
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Ring

/-! # The local initial trace of the incoming scalar potential

A lower bound on the integral over a given compact regular set suffices.
Use the restricted smooth measure as μ. The choice of pointwise trace
is independent of μ. Identifying this trace with the prescribed potential
up to a single additive constant is a separate geometric step.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section
namespace MMPCheck

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- On each compact restriction the increasing nonnegative differences
H(b) − H(σ n) have bounded integral. Their supremum is finite almost
everywhere. Monotonicity upgrades the sequential limit to the full filter. -/
theorem scalar_monotone_exists_limit {H : ℝ → X → ℝ} {b m : ℝ} (hb : 0 < b)
    (hm : ∀ᵐ x ∂μ, MonotoneOn (fun t => H t x) (Ioc 0 b))
    (hi : ∀ t ∈ Ioc 0 b, Integrable (H t) μ)
    (hl : ∀ t ∈ Ioc 0 b, m ≤ ∫ x, H t x ∂μ) :
    ∃ u : X → ℝ, Integrable u μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun t => H t x) (𝓝[>] 0) (𝓝 (u x)) := by
  obtain ⟨σ, hσ, hs, hz⟩ := exists_seq_strictAnti_tendsto' hb
  have hs' (n : ℕ) : σ n ∈ Ioc 0 b := Ioo_subset_Ioc_self (hs n)
  have hbb : b ∈ Ioc 0 b := ⟨hb, le_rfl⟩
  let f : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal (H b x - H (σ n) x)
  have hf (n : ℕ) : AEMeasurable (f n) μ :=
    ((hi b hbb).sub' (hi _ (hs' n))).aemeasurable.ennreal_ofReal
  have hmono : ∀ᵐ x ∂μ, Monotone (fun n => f n x) := by
    filter_upwards [hm] with x hx
    intro n j hnj
    exact ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (hx (hs' j) (hs' n) (hσ.antitone hnj)) _)
  let W : X → ℝ≥0∞ := fun x => ⨆ n, f n x
  have hw : AEMeasurable W μ := AEMeasurable.iSup hf
  have hfin : (∫⁻ x, W x ∂μ) ≠ ∞ := by
    have hu : (∫⁻ x, W x ∂μ) ≤ ENNReal.ofReal ((∫ x, H b x ∂μ) - m) := by
      unfold W
      rw [lintegral_iSup' hf hmono]
      refine iSup_le fun n => ?_
      have hnn : 0 ≤ᵐ[μ] fun x => H b x - H (σ n) x := by
        filter_upwards [hm] with x hx
        exact sub_nonneg.mpr (hx (hs' n) hbb (hs' n).2)
      unfold f
      rw [← ofReal_integral_eq_lintegral_ofReal ((hi b hbb).sub' (hi _ (hs' n))) hnn,
        integral_sub (hi b hbb) (hi _ (hs' n))]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hl _ (hs' n)) _)
    exact (hu.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun x => H b x - (W x).toReal,
    (hi b hbb).sub' (integrable_toReal_of_lintegral_ne_top hw hfin), ?_⟩
  filter_upwards [hm, hmono, ae_lt_top' hw hfin] with x hx hmx htop
  apply scalar_tendsto_of_monotone_seq hx hs hz
  have hlim : Tendsto (fun n => (f n x).toReal) atTop (𝓝 (W x).toReal) :=
    (ENNReal.tendsto_toReal htop.ne).comp (tendsto_atTop_iSup hmx)
  have hc : Tendsto (fun _ : ℕ => H b x) atTop (𝓝 (H b x)) := tendsto_const_nhds
  refine (hc.sub hlim).congr' (Eventually.of_forall fun n => ?_)
  change H b x - (ENNReal.ofReal (H b x - H (σ n) x)).toReal = H (σ n) x
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hx (hs' n) hbb (hs' n).2)), sub_sub_cancel]

/-- One representative for all compact sets. Its values at points without
a finite right limit do not enter the integrals. -/
def scalarTrace (φ : ℝ → X → ℝ) (x : X) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t => φ t x)

variable [IsFiniteMeasure μ]

/-- The mean bound is on φ itself and is allowed to hold only eventually.
Both the bound and the onset time may depend on the restricted measure. -/
theorem scalar_trace_ae {φ : ℝ → X → ℝ} {b d k m : ℝ} (hb : 0 < b)
    (hm : ∀ᵐ x ∂μ, MonotoneOn (fun t => φ t x - scalarShift d k t) (Ioc 0 b))
    (hi : ∀ t ∈ Ioc 0 b, Integrable (φ t) μ)
    (hl : ∀ᶠ t in 𝓝[>] 0, m ≤ ∫ x, φ t x ∂μ) :
    Integrable (scalarTrace φ) μ ∧
    ∀ᵐ x ∂μ, Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (scalarTrace φ x)) := by
  have hsh := scalarShift_tendsto d k
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Ioc 0 b ∧ scalarShift d k t ≤ 1 ∧ m ≤ ∫ x, φ t x ∂μ := by
    filter_upwards [Ioo_mem_nhdsGT hb, hsh.eventually (gt_mem_nhds zero_lt_one), hl]
      with t ht hc h
    exact ⟨Ioo_subset_Ioc_self ht, (show scalarShift d k t < 1 from hc).le, h⟩
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  let H := fun t x => φ t x - scalarShift d k t
  have hm' : ∀ᵐ x ∂μ, MonotoneOn (fun t => H t x) (Ioc 0 r) := by
    filter_upwards [hm] with x hx
    exact hx.mono (fun _ ht => (hsub ht).1)
  have hi' (t : ℝ) (ht : t ∈ Ioc 0 r) : Integrable (H t) μ :=
    (hi t (hsub ht).1).sub' (integrable_const _)
  have hl' (t : ℝ) (ht : t ∈ Ioc 0 r) :
      m - μ.real univ ≤ ∫ x, H t x ∂μ := by
    obtain ⟨ht', hsh', hlo⟩ := hsub ht
    unfold H
    rw [integral_sub (hi _ ht') (integrable_const _), integral_const, smul_eq_mul]
    exact sub_le_sub hlo (mul_le_of_le_one_right measureReal_nonneg hsh')
  obtain ⟨u, hu, ht⟩ := scalar_monotone_exists_limit (show 0 < r from hr) hm' hi' hl'
  have hu' : ∀ᵐ x ∂μ, Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (u x)) := by
    filter_upwards [ht] with x hx
    simpa only [H, sub_add_cancel, add_zero] using hx.add hsh
  have heq : u =ᵐ[μ] scalarTrace φ := by
    filter_upwards [hu'] with x hx
    exact hx.limUnder_eq.symm
  refine ⟨hu.congr heq, ?_⟩
  filter_upwards [hu', heq] with x hx heqx
  rwa [← heqx]

/-- After pointwise identification, the local integral bound is no longer
needed. This applies to compact sets meeting the deleted analytic set when
the pointwise trace and monotonicity hold off a null set. The old gauge
is φ(t) + A + tB and its trace is u + A. -/
theorem scalar_trace_gauge {φ : ℝ → X → ℝ} {b d k : ℝ} (hb : 0 < b)
    (hm : ∀ᵐ x ∂μ, MonotoneOn (fun t => φ t x - scalarShift d k t) (Ioc 0 b))
    (hi : ∀ t ∈ Ioc 0 b, Integrable (φ t) μ)
    {u : X → ℝ} (hu : Integrable u μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (u x)))
    (A B : X → ℝ) (hB : Integrable B μ) :
    Tendsto (fun t => eLpNorm ((fun x => φ t x + A x + t * B x) -
      (fun x => u x + A x)) 1 μ) (𝓝[>] 0) (𝓝 0) := by
  let E := fun t x => φ t x - u x + t * B x
  have hE (t : ℝ) (ht : t ∈ Ioc 0 b) : Integrable (E t) μ :=
    ((hi _ ht).sub' hu).add (hB.const_mul t)
  let R := fun x => φ b x - scalarShift d k b - u x + 1 + |B x|
  have hR : Integrable R μ :=
    ((((hi b ⟨hb, le_rfl⟩).sub' (integrable_const _)).sub' hu).add
      (integrable_const (1 : ℝ))).add hB.abs
  have hsh := scalarShift_tendsto d k
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖‖E t x‖‖ ≤ R x := by
    have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), |scalarShift d k t| < 1 := by
      exact hsh.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))
    filter_upwards [Ioo_mem_nhdsGT hb, Ioo_mem_nhdsGT (zero_lt_one' ℝ), hc]
      with t ht ht₁ hc'
    filter_upwards [hm, hlim] with x hx htx
    have hlo : u x ≤ φ t x - scalarShift d k t := by
      have htend : Tendsto (fun r => φ r x - scalarShift d k r) (𝓝[>] 0)
          (𝓝 (u x)) := by simpa only [sub_zero] using htx.sub hsh
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
      exact hx ⟨hr.1, (hr.2.trans ht.2).le⟩ (Ioo_subset_Ioc_self ht) hr.2.le
    have hhi : φ t x - scalarShift d k t ≤ φ b x - scalarShift d k b :=
      hx (Ioo_subset_Ioc_self ht) ⟨hb, le_rfl⟩ ht.2.le
    have he : |t * B x| ≤ |B x| := by
      rw [abs_mul, abs_of_pos ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht₁.2.le
    rw [norm_norm, Real.norm_eq_abs]
    unfold E R
    apply abs_le.mpr
    constructor <;> linarith only [hlo, hhi, (abs_lt.mp hc').1, (abs_lt.mp hc').2,
      (abs_le.mp he).1, (abs_le.mp he).2]
  have hzero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun t => ‖E t x‖) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    have hc : Tendsto (fun _ : ℝ => u x) (𝓝[>] 0) (𝓝 (u x)) := tendsto_const_nhds
    simpa only [E, sub_self, zero_mul, add_zero, norm_zero] using
      ((hx.sub hc).add (hzero.mul_const (B x))).norm
  have hmeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun x => ‖E t x‖) μ := by
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    exact (hE t (Ioo_subset_Ioc_self ht)).norm.aestronglyMeasurable
  have hint : Tendsto (fun t => ∫ x, ‖E t x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (F := fun t x => ‖E t x‖)
        (f := fun _ => (0 : ℝ)) R hmeas hbound hR hpt
  have hto := ENNReal.tendsto_ofReal hint
  rw [ENNReal.ofReal_zero] at hto
  refine hto.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  have heq : (fun x => φ t x + A x + t * B x) - (fun x => u x + A x) = E t := by
    funext x
    simp only [Pi.sub_apply, E]
    ring
  have heI := hE t (Ioo_subset_Ioc_self ht)
  rw [heq, eLpNorm_one_eq_lintegral_enorm heI.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_enorm heI]

/-- The full early-time implication on any compact restriction. Take d
to be the real dimension in the positive-time affine clock theorem. -/
theorem scalar_trace_of_concavity {φ : ℝ → X → ℝ} {T b d D m : ℝ}
    (hb : 0 < b) (hT : 2 * b < T)
    (hc : ∀ᵐ x ∂μ, ConcaveOn ℝ (Ioo 0 T) (fun t => φ t x - d * t * Real.log t))
    (hsl : ∀ᵐ x ∂μ, |φ b x| ≤ D ∧ |φ (2 * b) x| ≤ D)
    (hi : ∀ t ∈ Ioc 0 b, Integrable (φ t) μ)
    (hl : ∀ᶠ t in 𝓝[>] 0, m ≤ ∫ x, φ t x ∂μ) :
    Integrable (scalarTrace φ) μ ∧
    (∀ᵐ x ∂μ, Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (scalarTrace φ x))) ∧
    Tendsto (fun t => eLpNorm (φ t - scalarTrace φ) 1 μ) (𝓝[>] 0) (𝓝 0) := by
  let k := (-D - d * (2 * b) * Real.log (2 * b) - (D - d * b * Real.log b)) / b
  have hm : ∀ᵐ x ∂μ, MonotoneOn (fun t => φ t x - scalarShift d k t) (Ioc 0 b) := by
    filter_upwards [hc, hsl] with x hx hs
    exact scalar_monotone_of_concavity hb hT hx hs.1 hs.2
  obtain ⟨hu, ht⟩ := scalar_trace_ae hb hm hi hl
  refine ⟨hu, ht, ?_⟩
  simpa only [mul_zero, add_zero] using
    scalar_trace_gauge hb hm hi hu ht (fun _ => 0) (fun _ => 0) (integrable_const 0)

end MMPCheck
end
