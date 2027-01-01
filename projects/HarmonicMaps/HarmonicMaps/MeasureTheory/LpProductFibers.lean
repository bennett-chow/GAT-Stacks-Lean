/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Lp.Product
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import HarmonicMaps.MeasureTheory.LpRepresentatives

/-!
# Summability and convergence of the same Lp sequence on product fibers

Actual bulk norms control almost every original fiber, including when the
parameter measure is infinite. No fiber-dependent subsequence is chosen.
-/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup E] {μ : Measure A} {ν : Measure B} [SFinite ν]
  {p : ℝ≥0∞}

/-- A summable family of actual bulk Lp norms has summable actual fiber
Lp norms at almost every parameter. No finite parameter-measure or
second-countability hypothesis on an Lp space is required. -/
theorem ae_tsum_eLpNorm_prodMk_left_ne_top
    {ι : Type*} [Countable ι] {f : ι → A × B → E}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : ∀ i, MemLp (f i) p (μ.prod ν))
    (hsum : (∑' i, eLpNorm (f i) p (μ.prod ν)) ≠ ∞) :
    ∀ᵐ a ∂μ,
      (∀ i, MemLp (fun b => f i (a, b)) p ν) ∧
      (∑' i, eLpNorm (fun b => f i (a, b)) p ν) ≠ ∞ := by
  let N : ι → A → ℝ≥0∞ := fun i a => eLpNorm (fun b => f i (a, b)) p ν
  have hbulk : (∑' i, eLpNorm (fun a => (N i a).toReal) p μ) ≠ ∞ := by
    have heq (i : ι) : eLpNorm (fun a => (N i a).toReal) p μ =
        eLpNorm (f i) p (μ.prod ν) := eLpNorm_eLpNorm_toReal (hf i) hp_top
    simpa only [heq] using hsum
  have hpoint := summable_norm_of_tsum_eLpNorm_ne_top hp hbulk
  have hmem : ∀ᵐ a ∂μ, ∀ i, MemLp (fun b => f i (a, b)) p ν :=
    ae_all_iff.mpr fun i => (hf i).prodMk_left hp_top
  filter_upwards [hpoint, hmem] with a ha hma
  refine ⟨hma, ?_⟩
  have hreal : Summable (fun i => (N i a).toReal) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using ha
  have hfinite (i : ι) : ENNReal.ofReal (N i a).toReal = N i a :=
    ENNReal.ofReal_toReal (hma i).eLpNorm_ne_top
  have hs : (∑' i, N i a) ≠ ∞ := by
    simpa only [hfinite] using hreal.tsum_ofReal_ne_top
  exact hs

/-- The SAME original sequence has Lp members and summable Lp increments on
almost every product fiber. The conclusion is about its literal restrictions;
no fiber-dependent subsequence is extracted. -/
theorem ae_summable_eLpNorm_sub_prodMk_left
    {f : ℕ → A × B → E}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : ∀ n, MemLp (f n) p (μ.prod ν))
    (hsum : (∑' n, eLpNorm (f (n + 1) - f n) p (μ.prod ν)) ≠ ∞) :
    ∀ᵐ a ∂μ,
      (∀ n, MemLp (fun b => f n (a, b)) p ν) ∧
      (∑' n, eLpNorm (fun b => f (n + 1) (a, b) - f n (a, b)) p ν) ≠ ∞ := by
  have hmem : ∀ᵐ a ∂μ, ∀ n, MemLp (fun b => f n (a, b)) p ν :=
    ae_all_iff.mpr fun n => (hf n).prodMk_left hp_top
  have hdiff := ae_tsum_eLpNorm_prodMk_left_ne_top hp hp_top
    (fun n => (hf (n + 1)).sub (hf n)) hsum
  filter_upwards [hmem, hdiff] with a ha hda
  refine ⟨ha, ?_⟩
  simpa only [Pi.sub_apply] using hda.2

end MeasureTheory
end

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup E] [CompleteSpace E]
  {μ : Measure A} {ν : Measure B} [SFinite ν] {p : ℝ≥0∞}

/-- Summable bulk Lp increments and convergence to the actual original function
imply convergence of the SAME sequence on almost every product fiber. The
literal limUnder, fiber Lp convergence, and pointwise a.e. convergence all have
that original fiber as their limit. No finite parameter-measure is assumed. -/
theorem ae_tendsto_eLpNorm_sub_prodMk_left_of_summable
    {f : ℕ → A × B → E} {u : A × B → E}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : ∀ n, MemLp (f n) p (μ.prod ν)) (hu : MemLp u p (μ.prod ν))
    (hsum : (∑' n, eLpNorm (f (n + 1) - f n) p (μ.prod ν)) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (f n - u) p (μ.prod ν)) atTop (𝓝 0)) :
    ∀ᵐ a ∂μ,
      (∀ n, MemLp (fun b => f n (a, b)) p ν) ∧
      MemLp (fun b => u (a, b)) p ν ∧
      (∑' n, eLpNorm (fun b => f (n + 1) (a, b) - f n (a, b)) p ν) ≠ ∞ ∧
      Tendsto (fun n => eLpNorm (fun b => f n (a, b) - u (a, b)) p ν)
        atTop (𝓝 0) ∧
      ((fun b => limUnder atTop (fun n => f n (a, b))) =ᵐ[ν]
        fun b => u (a, b)) ∧
      ∀ᵐ b ∂ν, Tendsto (fun n => f n (a, b)) atTop (𝓝 (u (a, b))) := by
  have hsame := limUnder_ae_eq_of_summable_eLpNorm_sub hp hf hu hsum hlim
  have hfiber := ae_summable_eLpNorm_sub_prodMk_left hp hp_top hf hsum
  filter_upwards [hfiber, hu.prodMk_left hp_top, Measure.ae_ae_of_ae_prod hsame]
    with a hfa hua heqa
  obtain ⟨_, hconv, hpoint⟩ := memLp_limUnder_of_summable_eLpNorm_sub hp hfa.1 hfa.2
  refine ⟨hfa.1, hua, hfa.2, ?_, heqa, ?_⟩
  · apply hconv.congr'
    exact Eventually.of_forall fun n =>
      eLpNorm_congr_ae (EventuallyEq.rfl.sub heqa)
  · filter_upwards [hpoint, heqa] with b hb heb
    rwa [heb] at hb

end MeasureTheory
end
