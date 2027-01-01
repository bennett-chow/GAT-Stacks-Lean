/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Weak convergence with varying test functions

Integration is jointly continuous for weak convergence of finite measures and uniform
convergence of bounded continuous real functions. On a compact space this gives endpoint
limits for jointly continuous integrands, including when the limiting measure is a Dirac mass.

The use of finite measures, rather than probability measures alone, permits application to
both spatial delta limits of an evolving heat kernel: its forward-variable mass need not be one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Weak convergence of finite measures and uniform convergence of bounded continuous test
functions imply convergence of their integrals. -/
theorem tendsto_integral_of_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    {fs : ι → X →ᵇ ℝ} {f : X →ᵇ ℝ}
    (hμ : Tendsto μs l (𝓝 μ)) (hf : Tendsto fs l (𝓝 f)) :
    Tendsto (fun i => ∫ x, fs i x ∂(μs i : Measure X)) l
      (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have hmass : Tendsto (fun i => (μs i : Measure X).real univ) l
      (𝓝 ((μ : Measure X).real univ)) := by
    simpa using (tendsto_iff_forall_integral_tendsto.mp hμ)
      (BoundedContinuousFunction.const X (1 : ℝ))
  have hnorm : Tendsto (fun i => ‖fs i - f‖) l (𝓝 0) := by
    simpa using (hf.sub (tendsto_const_nhds : Tendsto (fun _ : ι => f) l (𝓝 f))).norm
  have hzero : Tendsto (fun i =>
      (∫ x, fs i x ∂(μs i : Measure X)) - ∫ x, f x ∂(μs i : Measure X)) l
      (𝓝 0) := by
    apply squeeze_zero_norm (a := fun i => (μs i : Measure X).real univ * ‖fs i - f‖)
    · intro i
      rw [← integral_sub ((fs i).integrable _) (f.integrable _)]
      exact (fs i - f).norm_integral_le_mul_norm _
    · simpa using hmass.mul hnorm
  have hfixed := (tendsto_iff_forall_integral_tendsto.mp hμ) f
  simpa only [sub_add_cancel, zero_add] using hzero.add hfixed

/-- Integration is jointly continuous in a finite measure with its weak topology and a bounded
continuous real function with its uniform topology. -/
theorem continuous_integral :
    Continuous (fun p : FiniteMeasure X × (X →ᵇ ℝ) => ∫ x, p.2 x ∂(p.1 : Measure X)) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact tendsto_integral_of_tendsto continuousAt_fst continuousAt_snd

variable [CompactSpace X]

/-- A jointly continuous integrand on an allowed parameter set can be evaluated against weakly
converging finite measures. The parameter limit is within that set, so no extension of the
integrand beyond a terminal time is required. -/
theorem tendsto_integral_of_continuousOn {ι T : Type*} [TopologicalSpace T]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    {ts : ι → T} {t : T} {S : Set T} {w : T → X → ℝ}
    (hμ : Tendsto μs l (𝓝 μ)) (ht : Tendsto ts l (𝓝[S] t)) (htS : t ∈ S)
    (hw : ContinuousOn (Function.uncurry w) (S ×ˢ univ)) :
    Tendsto (fun i => ∫ x, w (ts i) x ∂(μs i : Measure X)) l
      (𝓝 (∫ x, w t x ∂(μ : Measure X))) := by
  classical
  let W : C(S × X, ℝ) :=
    ⟨fun p => w p.1.val p.2,
      hw.comp_continuous (continuous_subtype_val.prodMap continuous_id)
        (fun p => ⟨p.1.property, mem_univ p.2⟩)⟩
  let fs : S → X →ᵇ ℝ := fun q => ContinuousMap.equivBoundedOfCompact X ℝ (W.curry q)
  have hfs : Continuous fs :=
    (ContinuousMap.isometryEquivBoundedOfCompact X ℝ).continuous.comp W.curry.continuous
  let ts' : ι → S := fun i => if hi : ts i ∈ S then ⟨ts i, hi⟩ else ⟨t, htS⟩
  have hval : (fun i => (ts' i : T)) =ᶠ[l] ts := by
    filter_upwards [ht self_mem_nhdsWithin] with i hi
    change ts i ∈ S at hi
    simp only [ts', dite_eq_left hi]
  have hts' : Tendsto ts' l (𝓝 (⟨t, htS⟩ : S)) := by
    apply tendsto_subtype_rng.mpr
    exact (ht.mono_right nhdsWithin_le_nhds).congr' hval.symm
  have h := tendsto_integral_of_tendsto hμ ((hfs.tendsto ⟨t, htS⟩).comp hts')
  change Tendsto (fun i => ∫ x, w (ts' i).val x ∂(μs i : Measure X)) l
    (𝓝 (∫ x, w t x ∂(μ : Measure X))) at h
  exact h.congr' (hval.mono fun i hi => by simp only [hi])

/-- The moving-test endpoint limit at a Dirac measure. The measures before the endpoint may have
any finite mass; weak convergence itself forces their masses to tend to one. -/
theorem tendsto_integral_dirac_of_continuousOn {ι T : Type*} [TopologicalSpace T]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {ts : ι → T} {t : T} {x₀ : X}
    {S : Set T} {w : T → X → ℝ}
    (hμ : Tendsto μs l (𝓝 (diracProba x₀).toFiniteMeasure))
    (ht : Tendsto ts l (𝓝[S] t)) (htS : t ∈ S)
    (hw : ContinuousOn (Function.uncurry w) (S ×ˢ univ)) :
    Tendsto (fun i => ∫ x, w (ts i) x ∂(μs i : Measure X)) l (𝓝 (w t x₀)) := by
  have hwt : Continuous (w t) :=
    hw.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨htS, mem_univ x⟩)
  have h := tendsto_integral_of_continuousOn hμ ht htS hw
  change Tendsto (fun i => ∫ x, w (ts i) x ∂(μs i : Measure X)) l
    (𝓝 (∫ x, w t x ∂Measure.dirac x₀)) at h
  rwa [integral_dirac' _ _ hwt.stronglyMeasurable] at h

end MeasureTheory.FiniteMeasure
