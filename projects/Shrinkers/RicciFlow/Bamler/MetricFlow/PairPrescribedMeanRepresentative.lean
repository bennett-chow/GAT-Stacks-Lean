/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureCompletionMean
import RicciFlow.Bamler.MetricFlow.FutureContinuityRestrict
import RicciFlow.Bamler.MetricFlow.PairFutureRepresentative
import RicciFlow.Bamler.MetricFlow.TimeContinuityWitness
/-!
# Fully defined representatives with a prescribed mean distance

Let `P` be an actual H-concentrated metric flow pair over an ambient set `I` with finite
distinguished variances, and suppose `I` lies in the right-limit closure of the actual
domain `P.times`. Let `D : I → ℝ` agree with the actual real mean distance of `P` on
`P.times` and be continuous at every missing time. Restricting the actual future
completion of `P` to `I` gives an ACTUAL pair `Q` with `Q.times = I`, the SAME
H-concentration, finite variances, real mean distance exactly `D` at every time, future
continuity at every newly added time, and an actual probability- and kernel-preserving
almost-always isometry from `P` retaining ALL of `P.times`. Every affine past variance bound
`B + H (T - t)` of `P` transfers with the same constants. No limiting flow, extension or
compatibility witness is assumed; this is a general construction engine, not Theorem 7.7.

For any H-concentrated pair with finite variances, Theorem 4.9 identifies time continuity
at a time with continuity of the real mean distance there
(`Bamler.MetricFlowPair.isTimeContinuousAt_iff_continuousAt_meanDistance`); for the
representative above this is continuity of `D`.

`Bamler.MetricFlowPair.exists_full_representative_with_prescribed_mean` was promoted from
main Codex's Section 7 WIP handoff (project notes),
originally unaccepted; independently re-elaborated and gated here. Its conclusion is
strengthened by the time-continuity characterization and the variance-bound transfer.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow
universe u
variable {I : Set ℝ}

/-- Journal Theorem 4.9 for an actual pair: with H-concentration and finite distinguished
variances, the full-support distinguished flow is a witness, so time continuity at a time
is exactly continuity of the actual real mean distance there. -/
theorem isTimeContinuousAt_iff_continuousAt_meanDistance (Q : MetricFlowPair.{u} I)
    {H : NNReal} (hH : Q.flow.IsHConcentrated H) (hfin : ∀ t, Q.conjugate.variance t ≠ ∞)
    (t : Q.times) :
    Q.flow.IsTimeContinuousAt t ↔ ContinuousAt Q.conjugate.meanDistance t := by
  constructor
  · intro h
    exact h Q.times Subset.rfl t.2 (Q.conjugate.restrict Q.flow Subset.rfl) (fun s => hfin s)
  · intro h
    exact Q.flow.isTimeContinuousAt_of_fullSupport_conjugateHeatFlow hH Q.conjugate t hfin
      (Q.fullSupport t) h

/-- If a pair is defined at every ambient time and its real mean distance is the
prescribed `D`, continuity of its mean at a time is continuity of `D` there. -/
theorem continuousAt_meanDistance_iff_of_times_eq (Q : MetricFlowPair.{u} I)
    (hQ : Q.times = I) (D : I → ℝ)
    (hm : ∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) (t : Q.times) :
    ContinuousAt Q.conjugate.meanDistance t ↔ ContinuousAt D ⟨t, Q.subset t.2⟩ := by
  have hfun : Q.conjugate.meanDistance = D ∘ Homeomorph.setCongr hQ := funext hm
  rw [hfun, Homeomorph.comp_continuousAt_iff']
  rfl

/-- Fill every missing ambient time of an actual H-concentrated pair by its actual future
completion, prescribing the real mean distance `D`: the representative is defined at
EVERY ambient time, keeps the SAME H, has finite variances and mean exactly `D`, is future
continuous at new times, is time continuous exactly where `D` is continuous, inherits every
affine past variance bound, and is actual-isometric to `P` on all of `P.times`. -/
theorem exists_full_representative_with_prescribed_mean
    (P : MetricFlowPair.{u} I) {H : NNReal} (hH : P.flow.IsHConcentrated H)
    (hIC : I ⊆ rightLimitClosure P.times) (hfin : ∀ t, P.conjugate.variance t ≠ ∞)
    (D : I → ℝ) (hDold : ∀ t, P.conjugate.meanDistance t = D ⟨t, P.subset t.2⟩)
    (hDnew : ∀ t : I, (t : ℝ) ∉ P.times → ContinuousAt D t) :
    ∃ Q : MetricFlowPair.{u} I, Q.times = I ∧ Q.flow.IsHConcentrated H ∧
      (∀ t, Q.conjugate.variance t ≠ ∞) ∧
      (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
      (∀ t : Q.times, (t : ℝ) ∉ P.times → Q.flow.IsFutureContinuousAt t) ∧
      (∀ t : Q.times, Q.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, Q.subset t.2⟩) ∧
      (∀ T B : ℝ, 0 ≤ B → (∀ t : P.times, (t : ℝ) < T →
          P.conjugate.variance t ≤ ENNReal.ofReal (B + (H : ℝ) * (T - t))) →
        ∀ t : Q.times, (t : ℝ) < T →
          Q.conjugate.variance t ≤ ENNReal.ofReal (B + (H : ℝ) * (T - t))) ∧
      ∃ e : P.AEIsometry Q, e.IsFullyDefinedOn P.times := by
  obtain ⟨C, hC, _⟩ := P.flow.exists_futureCompletion hH
  have hCH : C.flow.IsHConcentrated H := hC ▸ C.concentrated
  let Q := P.futureCompletionPair C Subset.rfl hIC (by simp)
  have hQH : Q.flow.IsHConcentrated H := fun s t hst x y =>
    hCH ⟨s, hIC s.2⟩ ⟨t, hIC t.2⟩ hst x y
  have hQfin (t : Q.times) : Q.conjugate.variance t ≠ ∞ :=
    C.extendConjugate_variance_ne_top P.conjugate hfin ⟨t, hIC t.2⟩
  have hQm (t : Q.times) : Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩ :=
    C.extendConjugate_meanDistance_eq_on_ambient P.conjugate hfin P.subset hIC D hDold hDnew t
  refine ⟨Q, rfl, hQH, hQfin, hQm, ?_, fun t => ?_, ?_,
    P.futureCompletionPairIsometry C Subset.rfl hIC (by simp), fun t ht => ⟨ht, P.subset ht⟩⟩
  · intro t ht
    exact IsFutureContinuousAt.restrict C.flow hIC t (C.futureContinuous ⟨t, hIC t.2⟩ ht)
  · exact (Q.isTimeContinuousAt_iff_continuousAt_meanDistance hQH hQfin t).trans
      (Q.continuousAt_meanDistance_iff_of_times_eq rfl D hQm t)
  · intro T B hB hv t ht
    exact C.extendConjugate_variance_le P.conjugate hCH hB hv ⟨t, hIC t.2⟩ ht
end Bamler.MetricFlowPair
