/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # The positive initial-current cutoff on a larger chart compact

The index runs over a real orthonormal basis. For the coefficients
wᵢ = 2 (ω(t) − A)(eᵢ, Jeᵢ) the sum is four times the difference of
the complex traces. Only continuity, positivity of tr, and convergence
tested against a single nonnegative cutoff enter the mass bound.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {K L : Set E}
    {ι : Type*} [Fintype ι]

theorem scalar_trace_mass (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) {a : E → ℝ} (ha : ContinuousOn a L)
    {tr : ℝ → E → ℝ} {w : ℝ → ι → E → ℝ}
    (ht : ∀ᶠ t in 𝓝[>] 0, ContinuousOn (tr t) L ∧
      (∀ i, ContinuousOn (w t i) L) ∧
      ∀ x ∈ L, 0 ≤ tr t x ∧ 4 * tr t x = a x + ∑ i, w t i x)
    (hw : ∀ η : E → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ interior L →
      ∃ d : ι → ℝ, ∀ i, Tendsto (fun t => ∫ x in L, w t i x * η x ∂μ)
        (𝓝[>] 0) (𝓝 (d i))) :
    ∃ (W : ℝ → ℝ) (r : ℝ),
      (∀ᶠ t in 𝓝[>] 0, (∫ x in K, tr t x ∂μ) ≤ W t) ∧
      Tendsto W (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨U, hU, hKU, hUL, _⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_interior hKL
  obtain ⟨η, hη, hηr, hηs, hη1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hK.isClosed hKU
  have hs : tsupport η ⊆ interior L := by rw [tsupport, hηs]; exact hUL
  obtain ⟨d, hd⟩ := hw η hη hs
  refine ⟨fun t => ∫ x in L, tr t x * η x ∂μ,
    ((∫ x in L, a x * η x ∂μ) + ∑ i, d i) / 4, ?_, ?_⟩
  · filter_upwards [ht] with t h
    have hi : IntegrableOn (fun x => tr t x * η x) L μ :=
      (h.1.mul hη.continuous.continuousOn).integrableOn_compact hL
    have hn : 0 ≤ᵐ[μ.restrict L] (fun x => tr t x * η x) :=
      (ae_restrict_mem hL.measurableSet).mono fun x hx =>
        mul_nonneg (h.2.2 x hx).1 (hηr (mem_range_self x)).1
    refine le_trans ?_ (setIntegral_mono_set hi hn
      (Eventually.of_forall (hKL.trans interior_subset)))
    exact le_of_eq (setIntegral_congr_fun hK.measurableSet fun x hx => by
      rw [(hη1 x).mp hx, mul_one])
  · have hlim := ((tendsto_finsetSum Finset.univ (fun i _ => hd i)).const_add
      (∫ x in L, a x * η x ∂μ)).div_const 4
    refine hlim.congr' ?_
    filter_upwards [ht] with t h
    have hi (i : ι) (_ : i ∈ Finset.univ) :
        Integrable (fun x => w t i x * η x) (μ.restrict L) :=
      ((h.2.1 i).mul hη.continuous.continuousOn).integrableOn_compact hL
    have ha' : Integrable (fun x => a x * η x) (μ.restrict L) :=
      (ha.mul hη.continuous.continuousOn).integrableOn_compact hL
    rw [← integral_finsetSum Finset.univ hi,
      ← integral_add ha' (integrable_finsetSum Finset.univ hi), ← integral_div]
    refine setIntegral_congr_fun hL.measurableSet fun x hx => ?_
    rw [← Finset.sum_mul, ← add_mul, ← (h.2.2 x hx).2]
    ring

end MMPCheck
end
