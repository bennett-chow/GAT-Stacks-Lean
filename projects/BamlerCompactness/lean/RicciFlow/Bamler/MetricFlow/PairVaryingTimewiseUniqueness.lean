/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairVaryingTimewiseLimit
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness
/-!
# Journal Theorem 7.7 over varying intervals, with its uniqueness clause

Journal Theorem 7.7 (Inventiones 2023, p. 1225; arXiv label `Thm_compactness_CF_conv_timewise`,
l. 4252-4262 of the pinned TeX) asserts that the limit is unique up to isometry. Over varying
intervals (unbounded past, non-attained top allowed) this is the reserved contract
`exists_timewise_limit_of_varying_intervals` (W-6) together with P-F's
`ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise`, read for the varying family through
`withLimit_varyingFamily`: every H-concentrated competitor limit over `I^∞`, to which the SAME
original subsequence converges time-wise on compact time-intervals at every limit time in ANY
correspondence (of any universe), is isometric to the produced limit at every time of `I^∞`.
The varying-interval form of journal Theorem 7.6 is P-H2's
`exists_futureContinuous_limit_of_varying_intervals` (module `PairFutureContinuousVaryingFull`).
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
universe u w
namespace Bamler.MetricFlowPair

/-- **Journal Theorem 7.7 over varying intervals, with uniqueness.** All conclusions of the
reserved contract `exists_timewise_limit_of_varying_intervals` (in its order), together with
uniqueness of the limit up to an actual almost-everywhere flow isometry: every H-concentrated pair
`Q'` over `Iinf` to which the SAME original subsequence converges time-wise on compact
time-intervals at every limit time, in ANY correspondence of any universe, is isometric to `Q` at
every time of `Iinf`. The uniqueness is
P-F's `ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise`, read for the varying family through
`withLimit_varyingFamily`. -/
theorem exists_timewise_limit_of_varying_intervals_unique
    {I : ℕ → Set ℝ} {Iinf : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t, t ∈ Iinf ↔ ∀ᶠ n in atTop, t ∈ I n)
    (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ Q : MetricFlowPair.{u} Iinf, Q.times = Iinf ∧
      Q.CompactnessBounds Iinf H V b r ∧ Q.CompactnessBounds ∅ H V b r ∧
    ∃ D : Iinf → ℝ, (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
    ∃ C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) Iinf,
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
      C.times none = Iinf ∧
      ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C ∅ ∧
      (∀ t ∈ Iinf,
        ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C {t}) ∧
      (∀ J : Set ℝ, IsCompact J → J ⊆ Iinf → ContinuousOn D {t | (t : ℝ) ∈ J} →
        ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J) ∧
      (BddBelow Iinf →
        ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C ∅ ∧
        (∀ t ∈ Iinf,
          ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C {t}) ∧
        ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf → ContinuousOn D {t | (t : ℝ) ∈ J} →
          ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J) ∧
      ∀ (Q' : MetricFlowPair.{u} Iinf) {A' : Set ℝ}
        (C' : MetricFlow.Correspondence.{u, w}
          (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q' o).flow) A'),
        Q'.flow.IsHConcentrated H →
        (∀ t ∈ Iinf, ConvergesWithinOnCompacts
          (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q') C' {t}) →
        Q.IsAEIsometricOn Q' Iinf := by
  obtain ⟨φ, hφ, Q, hQ, hQb, hQe, D, hQm, C, hCc, hCs, hCn, h0, h1, hJ, hB⟩ :=
    exists_timewise_limit_of_varying_intervals hI hIinf hbdd hsup hmem hr hb P hfull hP
  refine ⟨φ, hφ, Q, hQ, hQb, hQe, D, hQm, C, hCc, hCs, hCn, h0, h1, hJ, hB, fun Q' A' => ?_⟩
  have hconc : ∀ o, (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow.IsHConcentrated H
    | some n => (hP (φ n)).concentrated
    | none => hQb.concentrated
  rw [← withLimit_varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q Q']
  exact fun C' hQ' h₂ => ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise
    (C₁ := C) (C₂ := C') hIinf hconc hQ' h1 h₂

end Bamler.MetricFlowPair
