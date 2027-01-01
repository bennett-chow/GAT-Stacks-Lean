/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conjugate heat-kernel measures from a reproducing density

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7
(arXiv 2008.09298v2, Subsection `subsec_superRF_met_flow`). For a heat kernel `K(x,t;y,s)` on
a background family of measures `μ_s`, the source sets
`ν_{x,t;s} := K(x,t;·,s) μ_s` for `s < t` and `ν_{x,t;t} := δ_x`. The proof of Theorem 3.36
says that Property (7) of Definition 3.1 "follows from the reproduction formula"
`K(x,t₃;z,t₁) = ∫ K(x,t₃;y,t₂) K(y,t₂;z,t₁) dμ_{t₂}(y)`.

This file proves exactly that measure-theoretic step, for an arbitrary measurable space and
arbitrary s-finite background measures. The density is a hypothesis-carrying input
(`IsReproducingDensity`): positivity, joint measurability, unit earlier mass and the
reproduction formula. These are outputs of a heat-kernel existence theorem (for instance the
fields `positive`, `mass` and `composition` of the unproved contract
`RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel`); nothing here asserts that such a
kernel exists.

Main results:
- `densityKernel`: the kernel `x ↦ k(x,·) μ`;
- `isMarkovKernel_densityKernel`: unit mass gives probability rows;
- `IsReproducingDensity.timeKernel_comp`: the Chapman–Kolmogorov law for all `r ≤ s ≤ t`,
  including both equal-time cases;
- `isReproducingDensity_one`: a non-vacuous example, the constant density on probability
  spaces, whose kernels are the constant kernels `μ_s`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

/-- The Borel structure of a topological space, as a named local instance for manifolds, which
carry no global measurable-space instance. Every file of this development uses this one. -/
abbrev borelOf (M : Type*) [TopologicalSpace M] : MeasurableSpace M := borel M

/-- The named Borel structure is a Borel structure. -/
theorem borelSpace_borelOf (M : Type*) [TopologicalSpace M] :
    @BorelSpace M _ (borelOf M) :=
  @BorelSpace.mk M _ (borelOf M) rfl

variable {X : Type*} [MeasurableSpace X]

/-- The kernel with rows `k(x,·) μ`, i.e. density `ENNReal.ofReal ∘ k x` against `μ`. -/
def densityKernel (μ : Measure X) [SFinite μ] (k : X → X → ℝ) : Kernel X X :=
  Kernel.withDensity (Kernel.const X μ) fun x y => ENNReal.ofReal (k x y)

/-- Measurability of the extended-real density from that of the real density. -/
theorem measurable_uncurry_ofReal {k : X → X → ℝ} (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry fun x y => ENNReal.ofReal (k x y)) :=
  ENNReal.measurable_ofReal.comp hk

/-- The value of a density-kernel row on a set. -/
theorem densityKernel_apply (μ : Measure X) [SFinite μ] {k : X → X → ℝ}
    (hk : Measurable (Function.uncurry k)) (x : X) (A : Set X) :
    densityKernel μ k x A = ∫⁻ y in A, ENNReal.ofReal (k x y) ∂μ := by
  rw [densityKernel, Kernel.withDensity_apply' _ (measurable_uncurry_ofReal hk),
    Kernel.const_apply]

/-- Lower integrals against a density-kernel row. -/
theorem lintegral_densityKernel (μ : Measure X) [SFinite μ] {k : X → X → ℝ}
    (hk : Measurable (Function.uncurry k)) (x : X) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂densityKernel μ k x = ∫⁻ y, ENNReal.ofReal (k x y) * φ y ∂μ := by
  rw [densityKernel, Kernel.lintegral_withDensity _ (measurable_uncurry_ofReal hk) _ hφ,
    Kernel.const_apply]

/-- A nonnegative density with unit Bochner mass in every row gives a Markov kernel. -/
theorem isMarkovKernel_densityKernel (μ : Measure X) [SFinite μ] {k : X → X → ℝ}
    (hk : Measurable (Function.uncurry k)) (hnn : ∀ x y, 0 ≤ k x y)
    (hmass : ∀ x, ∫ y, k x y ∂μ = 1) : IsMarkovKernel (densityKernel μ k) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [densityKernel_apply μ hk, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (by rw [hmass x]; exact one_ne_zero))
      (ae_of_all _ (hnn x)), hmass x, ENNReal.ofReal_one]

/-- The space-time family of conjugate heat-kernel measures: the density row at strictly
earlier times and the point mass (identity kernel) otherwise. The later point comes first:
`timeKernel μ K s t x` is the measure `K(x,t;·,s) μ_s` on the time-`s` slice. -/
def timeKernel (μ : ℝ → Measure X) [∀ s, SFinite (μ s)] (K : X → ℝ → X → ℝ → ℝ)
    (s t : ℝ) : Kernel X X :=
  if s < t then densityKernel (μ s) (fun x y => K x t y s) else Kernel.id

/-- At strictly earlier times the family is the density kernel. -/
theorem timeKernel_of_lt (μ : ℝ → Measure X) [∀ s, SFinite (μ s)] (K : X → ℝ → X → ℝ → ℝ)
    {s t : ℝ} (hst : s < t) :
    timeKernel μ K s t = densityKernel (μ s) (fun x y => K x t y s) := by
  simp [timeKernel, hst]

/-- At equal times the family is the identity kernel, i.e. `ν_{x,t;t} = δ_x`. -/
@[simp] theorem timeKernel_self (μ : ℝ → Measure X) [∀ s, SFinite (μ s)]
    (K : X → ℝ → X → ℝ → ℝ) (t : ℝ) : timeKernel μ K t t = Kernel.id := by
  simp [timeKernel]

/-- The hypotheses on a heat-kernel density used by the measure construction, on a set `J`
of times. The fields are outputs of a heat-kernel existence theorem; they are inputs here. -/
structure IsReproducingDensity (μ : ℝ → Measure X) (K : X → ℝ → X → ℝ → ℝ) (J : Set ℝ) :
    Prop where
  /-- For `s < t` in `J`, the density is jointly measurable in the two space variables. -/
  measurable : ∀ s ∈ J, ∀ t ∈ J, s < t → Measurable (Function.uncurry fun x y => K x t y s)
  /-- The density is positive at strictly separated times. -/
  pos : ∀ s ∈ J, ∀ t ∈ J, s < t → ∀ x y, 0 < K x t y s
  /-- Every row has unit mass against the earlier background measure. -/
  mass : ∀ s ∈ J, ∀ t ∈ J, s < t → ∀ x, ∫ y, K x t y s ∂μ s = 1
  /-- The reproduction formula at three strictly increasing times. -/
  reproduction : ∀ r ∈ J, ∀ s ∈ J, ∀ t ∈ J, r < s → s < t → ∀ x z,
    K x t z r = ∫ y, K x t y s * K y s z r ∂μ s

namespace IsReproducingDensity

variable {μ : ℝ → Measure X} [∀ s, SFinite (μ s)] {K : X → ℝ → X → ℝ → ℝ} {J : Set ℝ}

/-- Every member of the family is a Markov kernel. -/
theorem isMarkovKernel_timeKernel (hK : IsReproducingDensity μ K J) {s t : ℝ} (hs : s ∈ J)
    (ht : t ∈ J) : IsMarkovKernel (timeKernel μ K s t) := by
  by_cases hst : s < t
  · rw [timeKernel_of_lt μ K hst]
    exact isMarkovKernel_densityKernel _ (hK.measurable s hs t ht hst)
      (fun x y => (hK.pos s hs t ht hst x y).le) (hK.mass s hs t ht hst)
  · simp only [timeKernel, hst, ite_false]
    infer_instance

/-- The Chapman–Kolmogorov law at three strictly increasing times, set by set. -/
theorem densityKernel_comp_apply (hK : IsReproducingDensity μ K J) {r s t : ℝ} (hr : r ∈ J)
    (hs : s ∈ J) (ht : t ∈ J) (hrs : r < s) (hst : s < t) (x : X) {A : Set X}
    (hA : MeasurableSet A) :
    (densityKernel (μ r) (fun y z => K y s z r) ∘ₖ densityKernel (μ s) (fun x y => K x t y s))
      x A = densityKernel (μ r) (fun x z => K x t z r) x A := by
  have hm_rs := hK.measurable r hr s hs hrs
  have hm_st := hK.measurable s hs t ht hst
  have hm_rt := hK.measurable r hr t ht (hrs.trans hst)
  have hrow : Measurable fun y => K x t y s := hm_st.comp measurable_prodMk_left
  rw [Kernel.comp_apply' _ _ _ hA,
    lintegral_densityKernel _ hm_st x (Kernel.measurable_coe _ hA),
    densityKernel_apply _ hm_rt]
  simp_rw [densityKernel_apply _ hm_rs]
  -- move the earlier density inside and swap the order of integration
  have hjoint : Measurable fun p : X × X =>
      ENNReal.ofReal (K x t p.1 s) * ENNReal.ofReal (K p.1 s p.2 r) :=
    (ENNReal.measurable_ofReal.comp (hrow.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp hm_rs)
  calc ∫⁻ y, ENNReal.ofReal (K x t y s) * ∫⁻ z in A, ENNReal.ofReal (K y s z r) ∂μ r ∂μ s
      = ∫⁻ y, ∫⁻ z in A, ENNReal.ofReal (K x t y s) * ENNReal.ofReal (K y s z r) ∂μ r ∂μ s := by
        refine lintegral_congr fun y => ?_
        have hz : Measurable fun z => ENNReal.ofReal (K y s z r) :=
          ENNReal.measurable_ofReal.comp (hm_rs.comp measurable_prodMk_left)
        rw [lintegral_const_mul _ hz]
    _ = ∫⁻ z in A, ∫⁻ y, ENNReal.ofReal (K x t y s) * ENNReal.ofReal (K y s z r) ∂μ s ∂μ r :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ z in A, ENNReal.ofReal (K x t z r) ∂μ r := by
        refine lintegral_congr fun z => ?_
        have hrep := hK.reproduction r hr s hs t ht hrs hst x z
        have hint : Integrable (fun y => K x t y s * K y s z r) (μ s) :=
          Integrable.of_integral_ne_zero
            (by rw [← hrep]; exact (hK.pos r hr t ht (hrs.trans hst) x z).ne')
        rw [hrep, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y =>
          mul_nonneg (hK.pos s hs t ht hst x y).le (hK.pos r hr s hs hrs y z).le)]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (hK.pos s hs t ht hst x y).le]

/-- The Chapman–Kolmogorov law for the full family, for all `r ≤ s ≤ t` in `J`, including
the equal-time cases where one factor is the identity kernel. -/
theorem timeKernel_comp (hK : IsReproducingDensity μ K J) {r s t : ℝ} (hr : r ∈ J)
    (hs : s ∈ J) (ht : t ∈ J) (hrs : r ≤ s) (hst : s ≤ t) :
    timeKernel μ K r s ∘ₖ timeKernel μ K s t = timeKernel μ K r t := by
  rcases hrs.eq_or_lt with rfl | hrs'
  · simp
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  rw [timeKernel_of_lt μ K hrs', timeKernel_of_lt μ K hst', timeKernel_of_lt μ K
    (hrs'.trans hst')]
  ext x A hA
  exact hK.densityKernel_comp_apply hr hs ht hrs' hst' x hA

end IsReproducingDensity

/-- The constant density `1` on probability backgrounds is reproducing on every set of times. -/
theorem isReproducingDensity_one (μ : ℝ → Measure X) [∀ s, IsProbabilityMeasure (μ s)]
    (J : Set ℝ) : IsReproducingDensity μ (fun _ _ _ _ => (1 : ℝ)) J where
  measurable _ _ _ _ _ := measurable_const
  pos _ _ _ _ _ _ _ := one_pos
  mass _ _ _ _ _ _ := by simp
  reproduction _ _ _ _ _ _ _ _ _ _ := by simp

/-- For the constant density the strictly earlier kernels are the constant kernels `μ_s`. -/
theorem timeKernel_one_of_lt (μ : ℝ → Measure X) [∀ s, IsProbabilityMeasure (μ s)]
    {s t : ℝ} (hst : s < t) :
    timeKernel μ (fun _ _ _ _ => (1 : ℝ)) s t = Kernel.const X (μ s) := by
  rw [timeKernel_of_lt _ _ hst, densityKernel]
  simp

end RicciFlow.Analysis.Heat.SmoothKernel

end
