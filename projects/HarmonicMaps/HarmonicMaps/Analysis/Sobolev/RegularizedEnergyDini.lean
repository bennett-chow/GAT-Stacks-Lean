/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergy
import HarmonicMaps.MeasureTheory.LogarithmicWindow

/-!
# The actual regularized-energy window down to its density limit

The map and stationary witness are retained. At positive floors, pinching
compares the actual floor with radius two; at a zero floor it uses the
actual right-limit density. In both cases, the logarithmic integral is proved from it.
Source: working revision2026-10-26-v97, Chapter9,
`c:annular_decomp:zero_floor_energy_window`.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

private theorem IsDomainStationary.lintegral_regularized_window_above_floor_le_positive
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : EuclideanSpace ℝ (Fin d)) (hball : ball a 2 ⊆ Ω)
    {q R U L ζ : ℝ} (hq : 0 < q) (hq2 : q ≤ 2)
    (hR : 0 < R) (hL : 0 < L) (hLU : L < U) (hUR : U * R ≤ 2)
    (hpinch : regularizedDirichletEnergy hu a 2 - regularizedDirichletEnergy hu a q ≤ ζ) :
    (∫⁻ r in Ioc 0 R, ENNReal.ofReal
      (regularizedDirichletEnergy hu a (U * r) -
        regularizedDirichletEnergy hu a (max q (L * r)))
      ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))) ≤
        ENNReal.ofReal (2 * Real.log (U / L)) * ENNReal.ofReal ζ := by
  let θ := regularizedDirichletEnergy hu a
  let f := fun t : ℝ => θ (max q t)
  have hU : 0 < U := hL.trans hLU
  have hmono : MonotoneOn θ (Ioc 0 2) :=
    h.monotoneOn_regularizedDirichletEnergy hΩ hΩb a hball
  have hf : MonotoneOn f (Icc 0 2) := by
    intro s hs t ht hst
    exact hmono ⟨hq.trans_le (le_max_left _ _), max_le hq2 hs.2⟩
      ⟨hq.trans_le (le_max_left _ _), max_le hq2 ht.2⟩ (max_le_max_left q hst)
  have hprofile : f (U * R) - f 0 ≤ ζ := by
    have hh := hmono ⟨hq.trans_le (le_max_left _ _), max_le hq2 hUR⟩
      ⟨by norm_num, le_rfl⟩ (max_le hq2 hUR)
    have heq : f 0 = θ q := by dsimp only [f]; rw [max_eq_left hq.le]
    rw [heq]
    exact (sub_le_sub_right hh (θ q)).trans hpinch
  calc
    _ ≤ ∫⁻ r in Ioc 0 R, ENNReal.ofReal (f (U * r) - f (L * r))
        ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro r hr
      have hur : U * r ≤ 2 :=
        (mul_le_mul_of_nonneg_left hr.2 hU.le).trans hUR
      have hh := hmono ⟨mul_pos hU hr.1, hur⟩
        ⟨hq.trans_le (le_max_left _ _), max_le hq2 hur⟩ (le_max_right _ _)
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hh _)
    _ ≤ ENNReal.ofReal (2 * Real.log (U / L)) *
        ENNReal.ofReal (f (U * R) - f 0) :=
      MeasureTheory.lintegral_monotone_window_invDensity_le hR hL hLU hUR hf
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hprofile)

end DeGiorgi
end

/-!
# A regularized-energy window down to the actual density

The existing positive-floor theorem is unchanged. At a zero floor, the actual
right-limit density replaces the value of the energy profile at radius zero.
Monotonicity and convergence imply that this density is at most every
positive-radius energy. The resulting monotone extension uses the same
logarithmic-window estimate and the same factor two. The integrand still uses
the original map and original positive radii, never an artificial energy at
zero. This is a pointwise-center analytic lemma; no limit-carrier coherence,
Dini-measurability, or mass conclusion is asserted here.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

private theorem monotoneOn_Icc_of_right_limit
    {f : ℝ → ℝ} {T density : ℝ}
    (hf : MonotoneOn f (Ioc 0 T))
    (hlimit : Tendsto f (𝓝[>] 0) (𝓝 density)) :
    MonotoneOn (fun t => if t = 0 then density else f t) (Icc 0 T) := by
  have hlower {t : ℝ} (ht : 0 < t) (htT : t ≤ T) : density ≤ f t := by
    apply le_of_tendsto hlimit
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hf ⟨hs.1, hs.2.le.trans htT⟩ ⟨ht, htT⟩ hs.2.le
  intro s hs t ht hst
  by_cases ht0 : t = 0
  · have hs0 : s = 0 := le_antisymm (by simpa only [ht0] using hst) hs.1
    simp only [hs0, ht0, ite_true, le_refl]
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    by_cases hs0 : s = 0
    · simpa only [hs0, ite_true, ite_eq_right ht0] using hlower htpos ht.2
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      simpa only [ite_eq_right hs0, ite_eq_right ht0] using
        hf ⟨hspos, hs.2⟩ ⟨htpos, ht.2⟩ hst

namespace DeGiorgi

/-- The actual energy-window estimate permits a zero floor when its pinching
is measured against the actual right-limit density. Positive floors use the
unchanged positive-floor theorem. -/
theorem IsDomainStationary.lintegral_regularized_window_above_nonnegative_floor_le
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : EuclideanSpace ℝ (Fin d)) (hball : ball a 2 ⊆ Ω)
    {q R U L ζ : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hR : 0 < R) (hL : 0 < L) (hLU : L < U) (hUR : U * R ≤ 2)
    (hpositive : 0 < q →
      regularizedDirichletEnergy hu a 2 - regularizedDirichletEnergy hu a q ≤ ζ)
    (hzero : q = 0 → ∃ density : ℝ,
      Tendsto (regularizedDirichletEnergy hu a) (𝓝[>] 0) (𝓝 density) ∧
        regularizedDirichletEnergy hu a 2 - density ≤ ζ) :
    (∫⁻ r in Ioc 0 R, ENNReal.ofReal
      (regularizedDirichletEnergy hu a (U * r) -
        regularizedDirichletEnergy hu a (max q (L * r)))
      ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))) ≤
        ENNReal.ofReal (2 * Real.log (U / L)) * ENNReal.ofReal ζ := by
  by_cases hqzero : q = 0
  · obtain ⟨density, hdensity, hpinch⟩ := hzero hqzero
    subst q
    let θ := regularizedDirichletEnergy hu a
    let f := fun t : ℝ => if t = 0 then density else θ t
    have hU : 0 < U := hL.trans hLU
    have hmono : MonotoneOn θ (Ioc 0 2) :=
      h.monotoneOn_regularizedDirichletEnergy hΩ hΩb a hball
    have hf : MonotoneOn f (Icc 0 2) :=
      monotoneOn_Icc_of_right_limit hmono hdensity
    have hprofile : f (U * R) - f 0 ≤ ζ := by
      have hh := hmono ⟨mul_pos hU hR, hUR⟩
        ⟨by norm_num, le_rfl⟩ hUR
      have hUR0 : U * R ≠ 0 := (mul_pos hU hR).ne'
      simpa only [f, ite_eq_right hUR0, ite_true] using
        (sub_le_sub_right hh density).trans hpinch
    calc
      _ = ∫⁻ r in Ioc 0 R, ENNReal.ofReal (f (U * r) - f (L * r))
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro r hr
        have hUr : U * r ≠ 0 := (mul_pos hU hr.1).ne'
        have hLr : L * r ≠ 0 := (mul_pos hL hr.1).ne'
        simp only [f, θ, max_eq_right (mul_pos hL hr.1).le,
          ite_eq_right hUr, ite_eq_right hLr]
      _ ≤ ENNReal.ofReal (2 * Real.log (U / L)) *
          ENNReal.ofReal (f (U * R) - f 0) :=
        MeasureTheory.lintegral_monotone_window_invDensity_le hR hL hLU hUR hf
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hprofile)
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hqzero)
    exact h.lintegral_regularized_window_above_floor_le_positive hΩ hΩb a hball
      hqpos hq2 hR hL hLU hUR (hpositive hqpos)

end DeGiorgi
end

namespace DeGiorgi

/-- Positive-floor specialization of the actual nonnegative-floor window. -/
theorem IsDomainStationary.lintegral_regularized_window_above_floor_le
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : EuclideanSpace ℝ (Fin d)) (hball : ball a 2 ⊆ Ω)
    {q R U L ζ : ℝ} (hq : 0 < q) (hq2 : q ≤ 2)
    (hR : 0 < R) (hL : 0 < L) (hLU : L < U) (hUR : U * R ≤ 2)
    (hpinch : regularizedDirichletEnergy hu a 2 - regularizedDirichletEnergy hu a q ≤ ζ) :
    (∫⁻ r in Ioc 0 R, ENNReal.ofReal
      (regularizedDirichletEnergy hu a (U * r) -
        regularizedDirichletEnergy hu a (max q (L * r)))
      ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))) ≤
        ENNReal.ofReal (2 * Real.log (U / L)) * ENNReal.ofReal ζ := by
  exact h.lintegral_regularized_window_above_nonnegative_floor_le
    hΩ hΩb a hball hq.le hq2 hR hL hLU hUR (fun _ => hpinch)
    (fun hqzero => False.elim (hq.ne' hqzero))

end DeGiorgi
