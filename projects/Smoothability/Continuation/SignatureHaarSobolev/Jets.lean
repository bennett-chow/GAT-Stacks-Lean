import Continuation.SignatureHaarSobolev.Weak
import TauCeti.Analysis.Sobolev.Wkp.Basic

/-! Sobolev values and weak jets under a change of additive Haar normalization. -/
noncomputable section

open Set TopologicalSpace MeasureTheory TauCeti Filter
open scoped ENNReal

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} (ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Under another additive Haar normalization the Sobolev jet has a representative with
the same value and highest weak derivative. This holds at every positive order. -/
theorem exists_Wkp_value_iteratedGradient_ae_eq_of_addHaar :
    ∀ (k : ℕ) (u : Wkp μ Ω p (k + 1)), ∃ w : Wkp ν Ω p (k + 1),
      Wkp.value (k + 1) w =ᵐ[ν.restrict Ω] Wkp.value (k + 1) u ∧
      Wkp.iteratedGradient k w =ᵐ[ν.restrict Ω] Wkp.iteratedGradient k u := by
  intro k
  induction k with
  | zero =>
    intro u
    have hu := memLp_restrict_of_addHaar ν (Lp.memLp (W1p.value u))
    have hg := memLp_restrict_of_addHaar ν (Lp.memLp (W1p.gradient u))
    let v := hu.toLp (W1p.value u)
    let g := hg.toLp (W1p.gradient u)
    have hv : v =ᵐ[ν.restrict Ω] W1p.value u := hu.coeFn_toLp
    have he : g =ᵐ[ν.restrict Ω] W1p.gradient u := hg.coeFn_toLp
    have h := (hasWeakFDerivOn_of_addHaar ν (W1p.hasWeakFDerivOn u)).congr_ae hv.symm
    have hD : HasWeakFDerivOn ν Ω v (fun x => innerSL ℝ (g x)) :=
      h.congr_ae_deriv (he.symm.mono fun _ hx => congrArg (innerSL ℝ) hx)
    refine ⟨W1p.mk v g hD, ?_, ?_⟩
    · simpa only [Nat.reduceAdd, Wkp.value_one, Wkp.value_one (W1p.mk v g hD),
        W1p.value_mk] using hv
    · simpa only [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero (W1p.mk v g hD),
        W1p.gradient_mk] using he
  | succ k ih =>
    intro u
    obtain ⟨v, hv, hDv⟩ := ih (Wkp.lowerOrder (k + 1) u)
    have hD := memLp_restrict_of_addHaar ν (Lp.memLp (Wkp.iteratedGradient (k + 1) u))
    let D := hD.toLp (Wkp.iteratedGradient (k + 1) u)
    have he : D =ᵐ[ν.restrict Ω] Wkp.iteratedGradient (k + 1) u := hD.coeFn_toLp
    have hw : HasWeakFDerivOn ν Ω (Wkp.iteratedGradient k v) D :=
      (((hasWeakFDerivOn_of_addHaar ν (Wkp.hasWeakFDerivOn_iteratedGradient k u)).congr_ae
        hDv.symm).congr_ae_deriv he.symm)
    refine ⟨Wkp.mk k v D hw, ?_, ?_⟩
    · simpa only [Wkp.value_succ (k + 1), Wkp.lowerOrder_mk] using hv
    · simpa only [Wkp.iteratedGradient_mk] using he

/-- Every Sobolev order, including Lᵖ at order zero, has the original value almost everywhere
after changing additive Haar normalization. -/
theorem exists_Wkp_value_ae_eq_of_addHaar (k : ℕ) (u : Wkp μ Ω p k) :
    ∃ w : Wkp ν Ω p k, Wkp.value k w =ᵐ[ν.restrict Ω] Wkp.value k u := by
  cases k with
  | zero =>
    have h := memLp_restrict_of_addHaar ν (Lp.memLp (Wkp.value 0 u))
    exact ⟨h.toLp _, h.coeFn_toLp⟩
  | succ k =>
    obtain ⟨w, hw, _⟩ := exists_Wkp_value_iteratedGradient_ae_eq_of_addHaar ν k u
    exact ⟨w, hw⟩

/-- Equality of values across two Haar normalizations implies equality of the highest weak
derivative as well. Applied to each lower-order projection, this identifies the entire jet. -/
theorem Wkp_iteratedGradient_ae_eq_of_addHaar_value_ae_eq (k : ℕ)
    {u : Wkp μ Ω p (k + 1)} {v : Wkp ν Ω p (k + 1)}
    (hv : Wkp.value (k + 1) v =ᵐ[ν.restrict Ω] Wkp.value (k + 1) u) :
    Wkp.iteratedGradient k v =ᵐ[ν.restrict Ω] Wkp.iteratedGradient k u := by
  obtain ⟨w, hw, hd⟩ := exists_Wkp_value_iteratedGradient_ae_eq_of_addHaar ν k u
  have he : v = w := Wkp.ext (k + 1) (Lp.ext (hv.trans hw.symm))
  rw [he]
  exact hd

end Smoothability
