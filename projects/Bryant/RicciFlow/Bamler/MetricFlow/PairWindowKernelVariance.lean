/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceConcentrationLimit
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact

/-! # Kernel variance at two retained times of a compact-window limit

Extracted from Bennett Chow's `PairVaryingConullLimit.lean` at commit
`f563ae1b1235ab3f40448fa2d1d703210f2f1b54` to isolate this window estimate.
The public declaration has a separate name so both modules may be imported together.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}

/-- The restriction of a correspondence to a window inherits separable slices. -/
private theorem separable_restrictTime
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    [∀ t, SeparableSpace (C.Space t)] {B : Set ℝ} (hB : B ⊆ A) (t : B) :
    SeparableSpace ((C.restrictTime hB).Space t) :=
  inferInstanceAs (SeparableSpace (C.Space ⟨t, hB t.2⟩))

/-- Convergence on compact time-intervals and concentrated source flows preserve the kernel
variance bound at every ordered pair of retained limit times, over an interval limit domain.

Source: adapted from main's `ConvergesWithin.kernel_variance_le` (`PairConcentrationStability`).
Exactly what changed: the hypothesis is convergence on compact time-intervals over an
order-connected limit domain; main's `Correspondence.kernel_variance_le_of_tendsto_within` is
applied to the restriction of the correspondence to the window `[s, t]`, with the eventual
source embeddings and the within-distance limit taken from the window clause of
`ConvergesWithinOnCompacts`. -/
theorem ConvergesWithinOnCompacts.kernel_variance_le_of_retained_window
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)] (hI : (I none).OrdConnected)
    (h : ConvergesWithinOnCompacts P C J) {H : NNReal}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H)
    (s t : (P none).times) (hs : (s : ℝ) ∈ J) (ht : (t : ℝ) ∈ J)
    (hst : s ≤ t) (x y : (P none).flow.Slice t) :
    metricVariance ((P none).flow.kernel s t hst x) ((P none).flow.kernel s t hst y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ))) := by
  have hab : Icc (s : ℝ) t ⊆ I none :=
    hI.out ((P none).subset s.2) ((P none).subset t.2)
  obtain ⟨-, hev, hlim⟩ := h s t hab
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hsI : (s : ℝ) ∈ J ∩ Icc (s : ℝ) t := ⟨hs, le_rfl, hst⟩
  have htI : (t : ℝ) ∈ J ∩ Icc (s : ℝ) t := ⟨ht, hst, le_rfl⟩
  let D := C.restrictTime (inter_subset_left : A ∩ Icc (s : ℝ) t ⊆ A)
  have hsN (n : ℕ) : (s : ℝ) ∈ D.times (some (n + N)) :=
    ⟨((hN (n + N) (Nat.le_add_left N n)).2 hsI).1,
      C.subset_ambient _ ((hN (n + N) (Nat.le_add_left N n)).2 hsI).1, hsI.2⟩
  have htN (n : ℕ) : (t : ℝ) ∈ D.times (some (n + N)) :=
    ⟨((hN (n + N) (Nat.le_add_left N n)).2 htI).1,
      C.subset_ambient _ ((hN (n + N) (Nat.le_add_left N n)).2 htI).1, htI.2⟩
  have hsj : (s : ℝ) ∈ D.times none :=
    ⟨((hN N le_rfl).2 hsI).2, (hsN 0).2⟩
  have htj : (t : ℝ) ∈ D.times none :=
    ⟨((hN N le_rfl).2 htI).2, (htN 0).2⟩
  let sA : (A ∩ Icc (s : ℝ) t : Set ℝ) := ⟨s, (hsN 0).2⟩
  let tA : (A ∩ Icc (s : ℝ) t : Set ℝ) := ⟨t, (htN 0).2⟩
  have := separable_restrictTime C (inter_subset_left : A ∩ Icc (s : ℝ) t ⊆ A) sA
  have := separable_restrictTime C (inter_subset_left : A ∩ Icc (s : ℝ) t ⊆ A) tA
  have hx : x ∈ ((P none).conjugate.probability t : Measure _).support := by
    rw [(P none).fullSupport]
    trivial
  have hy : y ∈ ((P none).conjugate.probability t : Measure _).support := by
    rw [(P none).fullSupport]
    trivial
  exact D.kernel_variance_le_of_tendsto_within (fun o => (P o).conjugate)
    (fun n => some (n + N)) none sA tA hsN htN hsj htj hst hsI htI
    (hlim.comp (tendsto_add_atTop_nat N)) (fun n => hH (n + N)) x y hx hy

end Bamler.MetricFlowPair
