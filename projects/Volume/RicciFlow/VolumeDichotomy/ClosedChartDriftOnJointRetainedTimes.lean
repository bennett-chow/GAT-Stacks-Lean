/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDiracKernelMomentComparison
import RicciFlow.VolumeDichotomy.ClosedTimewiseChartPairDistance
import RicciFlow.VolumeDichotomy.ClosedJointRetainedTimes

/-! # First moments of ordinary two-point kernels on two prescribed comparison charts -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- On one subsequence outside one null set, bounds on the actual approximating
moments pass to all pairs of original chart points at both times. The earlier
point and the later pole can belong to different charts. -/
theorem closedChart_first_moments_on_conull_time_pairs
    (hI : (I none).OrdConnected) (conv : ConvergesWithinOnCompacts P C ∅)
    (complete : ∀ t, CompleteSpace (C.Space t)) (sep : ∀ t, SeparableSpace (C.Space t)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Z : Set ℝ, volume Z = 0 ∧
      ∀ (K H : ConvergenceChart P C ∅), TimewiseTendsto K → TimewiseTendsto H →
      ∀ s ∈ I none \ Z, ∀ t ∈ I none \ Z, ∀ (st : s ≤ t),
      (∀ T, IsGreatest (I none) T → t < T) →
      ∀ (hs : s ∈ K.lim.times) (ht : t ∈ H.lim.times)
        (y : K.lim.Carrier) (x : H.lim.Carrier) (B : ℝ≥0∞),
      (∀ᶠ i in atTop, ∀ (hi : s ∈ (K.chart (σ i)).times) (hj : t ∈ (H.chart (σ i)).times),
        (∫⁻ z, edist ((K.chart (σ i)).slice ⟨s,hi⟩ (K.toCarrier (σ i) y)) z
          ∂(P (some (σ i))).flow.kernel _ _ st
            ((H.chart (σ i)).slice ⟨t,hj⟩ (H.toCarrier (σ i) x))) ≤ B) →
      (∫⁻ z, edist (K.lim.slice ⟨s,hs⟩ y) z
        ∂(P none).flow.kernel _ _ st (H.lim.slice ⟨t,ht⟩ x)) ≤ B := by
  obtain ⟨σ,hσ,Z,null,common⟩ := exists_subsequence_retaining_every_good_time_pair P C hI conv
  refine ⟨σ,hσ,Z,null,?_⟩
  intro K H cy cx s goodS t goodT st top hs ht y x B cap
  have jointly := common s goodS t goodT
  have near {r : ℝ} (K : ConvergenceChart P C ∅) (wise : TimewiseTendsto K)
      (hr : r ∈ K.lim.times) (pr : ∀ T, IsGreatest (I none) T → r < T)
      (mem : r ∈ ({s,t} : Set ℝ)) (z : K.lim.Carrier) (ε : ℝ) (pos : 0 < ε) := by
    have one := ConvergesWithinOnCompacts.mono jointly
      (show (∅ ∪ {r} : Set ℝ) ⊆ {s,t} by simpa only [empty_union,singleton_subset_iff] using mem)
    exact (wise σ hσ r hr one pr {z} isCompact_singleton ε pos).mono
      (fun i hi => hi z (mem_singleton z))
  have earlier := near K cy hs (fun T hg => st.trans_lt (top T hg))
    (mem_insert s {t}) y
  have later := near H cx ht top (show t ∈ ({s,t} : Set ℝ) by simp) x
  obtain ⟨k,ok⟩ := eventually_atTop.mp ((earlier 1 one_pos).and (later 1 one_pos))
  let j (i : ℕ) := i+k
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_right h k
  let Y i := (ok (j i) (Nat.le_add_left k i)).1
  let X i := (ok (j i) (Nat.le_add_left k i)).2
  let W := Icc s t
  have sw : s ∈ W := left_mem_Icc.mpr st
  have tw : t ∈ W := right_mem_Icc.mpr st
  have si := (Y 0).choose_spec.choose
  have ti := (X 0).choose_spec.choose
  let R := (C.reindex (Option.map σ)).restrictTime (inter_subset_left : A ∩ W ⊆ A)
  let sn : ↥(A ∩ W) := ⟨s,C.subset_ambient none si.2,sw⟩
  let tn : ↥(A ∩ W) := ⟨t,C.subset_ambient none ti.2,tw⟩
  have sm (i : ℕ) : s ∈ R.times (some (j i)) :=
    ⟨(Y i).choose_spec.choose.1,sn.property⟩
  have tm (i : ℕ) : t ∈ R.times (some (j i)) :=
    ⟨(X i).choose_spec.choose.1,tn.property⟩
  let : CompleteSpace (R.Space sn) := complete _
  let : SeparableSpace (R.Space sn) := sep _
  apply closed_dirac_kernel_moment_of_retained_comparison (J := {s,t} ∩ W) R
    (fun o => (P (o.map σ)).conjugate) (fun i => some (j i)) none sn tn sm tm
    ⟨si.2,sn.property⟩ ⟨ti.2,tn.property⟩ st ⟨mem_insert s {t},sw⟩
    ⟨(by change t ∈ ({s,t} : Set ℝ); simp),tw⟩
    ((jointly s t (fun _ h => hI.out goodS.1 goodT.1 h)).2.2.comp hj.tendsto_atTop)
    (H.lim.slice ⟨t,ht⟩ x) (by
      exact ((P none).fullSupport ⟨t,H.lim.times_subset ht⟩).symm ▸ mem_univ _)
    (fun i => (H.chart (σ (j i))).slice ⟨t,(X i).choose⟩ (H.toCarrier (σ (j i)) x)) ?_
    (K.lim.slice ⟨s,hs⟩ y)
    (fun i => (K.chart (σ (j i))).slice ⟨s,(Y i).choose⟩ (K.toCarrier (σ (j i)) y)) ?_ B ?_
  · apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [hj.tendsto_atTop.eventually (later ε pos)] with i hi
    exact edist_lt_ofReal.mp hi.choose_spec.choose_spec
  · apply Metric.tendsto_nhds.mpr
    intro ε pos
    filter_upwards [hj.tendsto_atTop.eventually (earlier ε pos)] with i hi
    exact edist_lt_ofReal.mp hi.choose_spec.choose_spec
  · filter_upwards [hj.tendsto_atTop.eventually cap] with i hi
    exact hi (Y i).choose (X i).choose

end RicciFlow.VolumeDichotomy
