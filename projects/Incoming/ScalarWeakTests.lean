/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarLimit
import ScalarMollify
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Passing the weak initial tests to the right limit

On a compact chart restriction ν is the smooth physical volume in coordinates,
μ the coordinate Haar measure. For η supported in the interior, test the
current difference with 2η β^(n-1)/(n-1)!, β = (i/2) Σ dz ∧ d z̄.
The scalar integral plus t times the fixed pairing with χ tends to zero.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal Laplacian ContDiff

namespace MMPCheck

theorem scalar_pairing_limit {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {φ : ℝ → X → ℝ} {f u g : X → ℝ} {C : ℝ≥0∞} {B : ℝ}
    (hC : C ≠ ⊤) (hμ : μ ≤ C • ν)
    (hφ : ∀ᶠ t in 𝓝[>] 0, Integrable (φ t) ν)
    (hf : Integrable f ν) (hu : Integrable u ν)
    (hl : Tendsto (fun t => eLpNorm (φ t - f) 1 ν) (𝓝[>] 0) (𝓝 0))
    (hg : AEStronglyMeasurable g μ) (hB : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) :
    Tendsto (fun t => ∫ x, (φ t x - u x) * g x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (f x - u x) * g x ∂μ)) := by
  have h1 : Tendsto (fun t => eLpNorm (φ t - f) 1 μ) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hl (Or.inr hC)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun t => ?_)
    refine (eLpNorm_mono_measure _ hμ).trans ?_
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top one_ne_zero ENNReal.one_ne_top]
    simp
  have hi (v : X → ℝ) (hv : Integrable v ν) :
      Integrable (fun x => (v x - u x) * g x) μ :=
    (Integrable.of_measure_le_smul hC hμ (hv.sub' hu)).mul_bdd hg hB
  refine tendsto_integral_of_L1' (μ := μ) (fun x => (f x - u x) * g x)
    (F := fun t x => (φ t x - u x) * g x) (hφ.mono fun _ ht => hi _ ht) ?_
  have h2 := ENNReal.Tendsto.const_mul (a := ‖B‖ₑ) h1 (Or.inr (by simp))
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hφ] with t ht
  rw [← eLpNorm_const_smul]
  refine eLpNorm_mono_ae ((hi _ ht).sub (hi _ hf)).aestronglyMeasurable ?_
  filter_upwards [hB] with x hx
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul, sub_sub_sub_cancel_right,
    norm_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hx.trans ((le_abs_self B).trans_eq (Real.norm_eq_abs B).symm))
    (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} {K : Set E} {φ : ℝ → E → ℝ} {u : E → ℝ}

/-- The full family of current tests implies these scalar tests by the
flat trace identity. There is a separate fixed number d = ⟨χ,ψ⟩ for
each η. It need not be uniformly bounded over the test functions. -/
theorem scalarWeakLaplace_of_initial_tests (hK : IsCompact K)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : μ.restrict K ≤ C • ν.restrict K)
    (hφ : ∀ᶠ t in 𝓝[>] 0, IntegrableOn (φ t) K ν)
    (hf : IntegrableOn (scalarTrace φ) K ν) (hu : IntegrableOn u K ν)
    (hl : Tendsto (fun t => eLpNorm (φ t - scalarTrace φ) 1 (ν.restrict K))
      (𝓝[>] 0) (𝓝 0))
    (htest : ∀ η : E → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ interior K →
      ∃ d : ℝ, Tendsto (fun t => (∫ y in K, (φ t y - u y) * Δ η y ∂μ) + t * d)
        (𝓝[>] 0) (𝓝 0)) :
    IntegrableOn (scalarTrace φ - u) K μ ∧ scalarWeakLaplace μ K (scalarTrace φ - u) := by
  refine ⟨Integrable.of_measure_le_smul hC hμ (hf.integrable.sub hu.integrable), ?_⟩
  intro η hη hs
  have hc : Continuous (Δ η) := by
    have hd : ContDiff ℝ 1 (fderiv ℝ η) := hη.fderiv_right (by simp)
    have h2 := hd.continuous_fderiv one_ne_zero
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [iteratedFDeriv_two_apply]
    exact continuous_finsetSum _ fun _ _ =>
      (h2.clm_apply continuous_const).clm_apply continuous_const
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc.norm.continuousOn
  have hb : ∀ᵐ y ∂μ.restrict K, ‖Δ η y‖ ≤ B := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact hB (mem_image_of_mem _ hy)
  obtain ⟨d, hd⟩ := htest η hη hs
  have hi := scalar_pairing_limit hC hμ hφ hf hu hl hc.aestronglyMeasurable hb
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := tendsto_nhds_unique (hi.add (ht.mul_const d)) hd
  simpa only [zero_mul, add_zero, Pi.sub_apply] using he

end MMPCheck
