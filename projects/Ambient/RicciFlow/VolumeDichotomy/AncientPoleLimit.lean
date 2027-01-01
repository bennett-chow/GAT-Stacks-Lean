/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedDiagonalSource
import RicciFlow.Bamler.MetricFlow.PairFutureContinuousVaryingFull
import RicciFlow.Bamler.MetricFlow.HeatEquality
import RicciFlow.Bamler.MetricFlow.PairSingletonSlice
import RicciFlow.MeasureTheory.MetricVariance.Center
import RicciFlow.MeasureTheory.MetricVariance.Concentration

/-! # A pointed ancient metric-flow limit on the expanding closed slabs -/

noncomputable section
open Filter Set MeasureTheory Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.Correspondence
open scoped Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- A terminal variance bound of zero makes the actual full-support slice a singleton. -/
theorem hasSingletonSlice_of_terminal_zero_variance
    {I : Set ℝ} (P : MetricFlowPair.{u} I) {H : ℝ≥0} {b : ℝ → ℝ} {r : ℝ}
    (hT : sSup I ∈ I) (hP : P.CompactnessBounds I H 0 b r) :
    P.HasSingletonSlice (sSup I) := by
  let t : P.times := ⟨sSup I, hP.fully hT⟩
  let μ : Measure (P.flow.Slice t) := P.conjugate.probability t
  have hμ : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (P.conjugate.probability t : Measure (P.flow.Slice t)))
  have hv : metricVariance μ μ ≤ 0 := by simpa only [NNReal.coe_zero, zero_mul,
    ENNReal.ofReal_zero] using (hP.terminal hT).1
  obtain ⟨z, hz⟩ := exists_metricVariance_dirac_le μ
  have hdir := (metricVariance_dirac_eq_zero_iff μ z).mp (nonpos_iff_eq_zero.mp (hz.trans hv))
  have hall : ({z} : Set (P.flow.Slice t)) = univ := by
    rw [← P.flow.support_dirac_slice t z, ← hdir]
    exact P.fullSupport t
  have eqz (x : P.flow.Slice t) : x = z := mem_singleton_iff.mp (hall ▸ mem_univ x)
  exact ⟨t.2, ⟨fun x y => (eqz x).trans (eqz y).symm⟩⟩

/-- The same selected rows and comparison spaces serve every compact ancient
time window. The pole and almost every earlier time also have timewise convergence. -/
structure AncientPoleLimit {h : ℝ} (hh : 0 ≤ h) (H : ℝ≥0)
    (P : ∀ n, MetricFlowPair.{u} (closedPoleSlab n h hh).carrier) where
  seq : ℕ → ℕ
  seq_strict : StrictMono seq
  limit : MetricFlowPair.{u} (Iic h)
  allTimes : limit.times = Iic h
  futureContinuous : limit.flow.IsFutureContinuous
  bounds : ∀ J ⊆ Iic h, limit.CompactnessBounds J H 0 (fun _ => 1) 1
  pole : limit.HasSingletonSlice h
  mean : Iic h → ℝ
  meanLimit : ∀ t : Iic h, Tendsto (fun n => (P (seq n)).meanDistanceAt t) atTop (𝓝 (mean t))
  exceptional : {t | ¬ ContinuousAt mean t}.Countable
  comparison : Correspondence.{u,u}
    (fun o => (varyingFamily (I := fun n => (closedPoleSlab (seq n) h hh).carrier)
      (fun n => P (seq n)) limit o).flow) (Iic h)
  complete : ∀ t, CompleteSpace (comparison.Space t)
  separable : ∀ t, TopologicalSpace.SeparableSpace (comparison.Space t)
  normal : ConvergesWithinOnCompacts (varyingFamily (fun n => P (seq n)) limit) comparison ∅
  timewise : ∀ t : Iic h, (ContinuousAt mean t ∨ (t : ℝ) = h) →
    ConvergesWithinOnCompacts (varyingFamily (fun n => P (seq n)) limit) comparison {(t : ℝ)}
  uniform : ∀ J : Set ℝ, IsCompact J → J ⊆ Iic h →
    (∀ t : Iic h, (t : ℝ) ∈ J → ContinuousAt mean t ∨ (t : ℝ) = h) →
    ContinuousOn mean {t | (t : ℝ) ∈ J} →
    ConvergesWithinOnCompacts (varyingFamily (fun n => P (seq n)) limit) comparison J

/-- Bamler's varying-interval compactness theorem applied to the actual
row pairs. Every time before the fixed pole belongs to all sufficiently long
slabs. The result retains the pole itself in the correspondence. -/
theorem exists_ancientPoleLimit_of_closedPoleSlabs {h : ℝ} (hh : 0 ≤ h)
    (H : ℝ≥0) (P : ∀ n, MetricFlowPair.{u} (closedPoleSlab n h hh).carrier)
    (hfull : ∀ n, (P n).IsFullyDefinedOn (closedPoleSlab n h hh).carrier)
    (hbound : ∀ n, (P n).CompactnessBounds {h} H 0 (fun _ => 1) 1) :
    Nonempty (AncientPoleLimit hh H P) := by
  let I := fun n => (closedPoleSlab n h hh).carrier
  have hmem (t : ℝ) : t ∈ Iic h ↔ ∀ᶠ n in atTop, t ∈ I n := by
    constructor
    · intro ht
      obtain ⟨N, hN⟩ := exists_nat_ge (-t)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact ⟨by linarith [show (N : ℝ) ≤ n by exact_mod_cast hn], ht⟩
    · intro ht
      obtain ⟨n, hn⟩ := ht.exists
      exact hn.2
  have hsup : sSup (Iic h) = h := csSup_Iic
  obtain ⟨k, hk, D, hD, hexc, R, hR, hfc, hRb, _, _, C, hCc, hCs, _, hnorm, htime, _,
      hunif, _⟩ := exists_futureContinuous_limit_of_varying_intervals (I := I) (Iinf := Iic h)
    (fun _ => ordConnected_Icc) ordConnected_Iic bddAbove_Iic
    (fun n => by rw [hsup]; exact fun t ht => ht.2) hmem zero_lt_one
    (fun _ _ => zero_lt_one) P hfull (fun n => by simpa [hsup] using hbound n)
  have hp := hasSingletonSlice_of_terminal_zero_variance R
    (show sSup (Iic h) ∈ Iic h by simp [hsup]) (hRb _ Subset.rfl)
  rw [hsup] at hp
  refine ⟨⟨k, hk, R, hR, hfc, hRb, hp, D, hD, hexc, C, hCc, hCs, hnorm, ?_, ?_⟩⟩
  · simpa only [hsup] using htime
  · simpa only [hsup] using hunif

end RicciFlow.VolumeDichotomy
