/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairStarGluing
import RicciFlow.Bamler.MetricFlow.PairDisjointCorrespondence
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithin
import RicciFlow.Order.Filter.DiagonalEventually
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Actual realization of intrinsic convergence in one correspondence -/
open Set Function TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
open Filter MetricFlow.Correspondence
open scoped Topology ENNReal
universe u
variable {A : Set ℝ}

/-- Intrinsic convergence for every set in an increasing countable family
has ONE actual complete separable common correspondence realizing ALL the
within-distance limits. EVERY original actual time domain and the GIVEN actual
limit pair are retained. A slow diagonal selects actual comparisons; finitely
many early terms may have infinite distance. No common ambient is assumed. -/
theorem exists_correspondence_of_tendsto_increasing
    (P : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A)
    (J : ℕ → Set ℝ) (hJ : Monotone J)
    (hlim : ∀ k, Tendsto (fun n => fDistance (P n) Q (J k)) atTop (𝓝 0)) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P Q o).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      (∀ n, D.times (some n) = (P n).times) ∧ D.times none = Q.times ∧
      ∀ k, Tendsto (fun n => D.fDistanceWithin (some n) none
        (P n).conjugate Q.conjugate (J k)) atTop (𝓝 0) := by
  classical
  let r (k : ℕ) : ℝ := (1 / 2) ^ k
  have hr (k : ℕ) : 0 < r k := pow_pos (by norm_num) k
  have hev (k : ℕ) : ∀ᶠ n in atTop, fDistance (P n) Q (J k) < ENNReal.ofReal (r k) :=
    (hlim k).eventually_lt_const (ENNReal.ofReal_pos.mpr (hr k))
  obtain ⟨κ, hκ, hh⟩ := Filter.exists_diagonal_eventually hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  have hex (n : ℕ) : ∃ C : BinaryCorrespondence.{u, u} (P n) Q,
      (N ≤ n → Nonempty
        (C.AdmissibleComparison false true (P n).conjugate Q.conjugate (J (κ n)) (r (κ n)))) := by
    by_cases hn : N ≤ n
    · obtain ⟨C, a, ⟨B⟩, ha⟩ := (fDistance_lt_iff_comparison (P n) Q (J (κ n))).mp (hN n hn)
      exact ⟨C, fun _ => ⟨B.monoRadius
        (((ENNReal.ofReal_lt_ofReal_iff (hr (κ n))).mp ha).le)⟩⟩
    · exact ⟨BinaryCorrespondence.disjoint (P n) Q, fun h => False.elim (hn h)⟩
  choose C hB using hex
  obtain ⟨D, hc, hs, ht, hnone, hd⟩ := exists_complete_full_correspondence_of_star_family P Q C
  refine ⟨D, hc, hs, ht, hnone, fun k => ?_⟩
  have hreal : Tendsto (fun n => r (κ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp hκ
  have hrzero : Tendsto (fun n => ENNReal.ofReal (r (κ n))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop N, hκ.eventually (eventually_ge_atTop k),
    hrzero.eventually_lt_const hε] with n hn hkn hbound
  let B := Classical.choice (hB n hn)
  exact (hd n (J k)).trans ((MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
    (B.monoRetained (hJ hkn))).trans hbound.le)

/-- Realize intrinsic convergence retaining J in an actual complete separable
correspondence fully defined on J. All pairs retain their actual flows and the
new flow is precisely the given limiting pair. -/
theorem exists_correspondence_of_tendsto
    (P : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A) (J : Set ℝ)
    (hP : ∀ n, (P n).IsFullyDefinedOn J) (hQ : Q.IsFullyDefinedOn J)
    (hlim : Tendsto (fun n => fDistance (P n) Q J) atTop (𝓝 0)) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P Q o).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      D.IsFullyDefinedOn J ∧ D.times none = Q.times ∧
      Tendsto (fun n => D.fDistanceWithin (some n) none (P n).conjugate Q.conjugate J)
        atTop (𝓝 0) := by
  obtain ⟨D, hc, hs, ht, hnone, hconv⟩ := exists_correspondence_of_tendsto_increasing
    P Q (fun _ => J) monotone_const (fun _ => hlim)
  have hD : D.IsFullyDefinedOn J := by
    intro o
    cases o with
    | none => exact hQ.trans hnone.symm.subset
    | some n => exact (hP n).trans (ht n).symm.subset
  exact ⟨D, hc, hs, hD, hnone, hconv 0⟩
end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
open Filter MeasureTheory
open scoped Topology ENNReal
universe u
variable {A : Set ℝ}

/-- Full journal Theorem6.5, primary statement: intrinsic convergence of
actual pairs fully defined on J is realized as the EXACT Definition6.1
convergence within ONE actual correspondence fully defined on J. The ambient
slices may moreover be chosen complete, separable and in the source universe.
The proof works for arbitrary ambient time sets, specializing to intervals. -/
theorem exists_convergesWithin
    (P : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A) (J : Set ℝ)
    (hP : ∀ n, (P n).IsFullyDefinedOn J) (hQ : Q.IsFullyDefinedOn J)
    (hlim : Tendsto (fun n => fDistance (P n) Q J) atTop (𝓝 0)) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P Q o).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      D.IsFullyDefinedOn J ∧ ConvergesWithin (sequenceFamily P Q) D J := by
  obtain ⟨D, hc, hs, hD, _, hl⟩ := exists_correspondence_of_tendsto P Q J hP hQ hlim
  exact ⟨D, hc, hs, hD, (convergesWithin_iff _ _ _).mpr ⟨by simp, hl⟩⟩

/-- Journal Theorem6.5, increasing-retained-set refinement: ONE actual
correspondence realizes Definition6.1 convergence for EVERY set in the given
increasing family. Every original actual time domain and the given limit's
entire actual time domain are embedded, so any separately prescribed initial
common retained set remains fully embedded. Initial indices need not already
be defined on every set of the increasing family. -/
theorem exists_convergesWithin_increasing
    (P : ℕ → MetricFlowPair.{u} A) (Q : MetricFlowPair.{u} A)
    (J : ℕ → Set ℝ) (hJ : Monotone J)
    (hlim : ∀ k, Tendsto (fun n => fDistance (P n) Q (J k)) atTop (𝓝 0)) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun o => (sequenceFamily P Q o).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      (∀ n, D.times (some n) = (P n).times) ∧ D.times none = Q.times ∧
      ∀ k, ConvergesWithin (sequenceFamily P Q) D (J k) := by
  obtain ⟨D, hc, hs, ht, hnone, hl⟩ := exists_correspondence_of_tendsto_increasing P Q J hJ hlim
  exact ⟨D, hc, hs, ht, hnone, fun k => (convergesWithin_iff _ _ _).mpr ⟨by simp, hl k⟩⟩
end Bamler.MetricFlowPair
