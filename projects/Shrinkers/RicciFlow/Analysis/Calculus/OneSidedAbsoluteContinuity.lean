/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.AbsolutelyContinuousMonotonicity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Integration up to an endpoint with only a one-sided trace

Local absolute continuity and a nonnegative derivative, together with a finite
left limit, imply derivative integrability all the way to the endpoint. The
function's value at that endpoint is arbitrary and is not used.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.Analysis

/-- The fundamental theorem up to a missing right endpoint. Integrability
is a conclusion, not a hypothesis; the one-sided limit supplies the trace. -/
theorem integrableOn_deriv_and_integral_eq_sub_left_limit {e : ℝ → ℝ} {a b L : ℝ}
    (hab : a < b)
    (he : ∀ c ∈ Ioo a b, AbsolutelyContinuousOnInterval e a c)
    (hd : ∀ᵐ t, t ∈ Ioo a b → 0 ≤ deriv e t)
    (hL : Tendsto e (𝓝[<] b) (𝓝 L)) :
    IntegrableOn (deriv e) (Ioo a b) ∧ (∫ t in Ioo a b, deriv e t) = L - e a := by
  obtain ⟨u, _, hu, hulim⟩ := exists_seq_strictMono_tendsto' hab
  let μ := volume.restrict (Ioo a b)
  have hm (n : ℕ) : μ.restrict (Ioc a (u n)) = volume.restrict (Ioc a (u n)) := by
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc a (u n) ⊆ Ioo a b from
        fun t ht => ⟨ht.1, ht.2.trans_lt (hu n).2⟩)]
  have hfi (n : ℕ) : IntegrableOn (deriv e) (Ioc a (u n)) μ := by
    rw [IntegrableOn, hm n]
    exact (he (u n) (hu n)).intervalIntegrable_deriv.1
  have hcover : AECover μ atTop (fun n => Ioc a (u n)) :=
    aecover_Ioo_of_Ioc tendsto_const_nhds hulim
  have hpos : ∀ᵐ t ∂μ, 0 ≤ deriv e t := (ae_restrict_iff' measurableSet_Ioo).mpr hd
  have hid (n : ℕ) : (∫ t in Ioc a (u n), deriv e t ∂μ) = e (u n) - e a := by
    rw [hm n, ← intervalIntegral.integral_of_le (hu n).1.le]
    exact (he (u n) (hu n)).integral_deriv_eq_sub
  have hulim' : Tendsto u atTop (𝓝[<] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨hulim, Eventually.of_forall (fun n => (hu n).2)⟩
  have hlim : Tendsto (fun n => ∫ t in Ioc a (u n), deriv e t ∂μ)
      atTop (𝓝 (L - e a)) := by
    simpa only [hid, Function.comp_apply] using (hL.comp hulim').sub_const (e a)
  have hi := hcover.integrable_of_integral_tendsto_of_nonneg_ae (L - e a) hfi hpos hlim
  exact ⟨hi, hcover.integral_eq_of_tendsto (L - e a) hi hlim⟩

end RicciFlow.Analysis
