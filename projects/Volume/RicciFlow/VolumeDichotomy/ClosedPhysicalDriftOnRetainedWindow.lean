/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalTrajectoryDrift
import RicciFlow.VolumeDichotomy.ClosedJointRetainedTimes

/-! # First moments on the physical rows pass to both retained endpoints -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped ENNReal Topology Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A physical moment bound at the two actual row points passes to the prescribed
limit. Membership in a comparison slice is needed only on a tail of the rows. -/
theorem original_trajectory_drift_at_retained_times (σ : ℕ → ℕ) (s t : Iic h) (st : s ≤ t)
    [CompleteSpace (P.comparison.Space s)] [SeparableSpace (P.comparison.Space s)]
    (conv : ConvergesWithinOnCompacts (fun o => P.poleRows (o.map σ))
      (P.comparison.reindex (Option.map σ)) {(s : ℝ),(t : ℝ)})
    (hs : (s : ℝ) ∈ P.comparison.times none) (ht : (t : ℝ) ∈ P.comparison.times none)
    (y : Q.flow.Slice ⟨s, P.comparison.subset_domain none hs⟩)
    (x : Q.flow.Slice ⟨t, P.comparison.subset_domain none ht⟩)
    (yn : ∀ n (hn : (s : ℝ) ∈ P.comparison.times (some (σ n))),
      (P.poleRows (some (σ n))).flow.Slice ⟨s, P.comparison.subset_domain _ hn⟩)
    (xn : ∀ n (hn : (t : ℝ) ∈ P.comparison.times (some (σ n))),
      (P.poleRows (some (σ n))).flow.Slice ⟨t, P.comparison.subset_domain _ hn⟩)
    (cy : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ hn, dist
      (P.comparison.embedding _ ⟨s,hn⟩ (yn n hn)) (P.comparison.embedding none ⟨s,hs⟩ y) < ε)
    (cx : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ hn, dist
      (P.comparison.embedding _ ⟨t,hn⟩ (xn n hn)) (P.comparison.embedding none ⟨t,ht⟩ x) < ε)
    (B : ℝ≥0∞) (cap : ∀ᶠ n in atTop, ∀ hsn htn,
      (∫⁻ z, riemannianEDistOf (P.metric (σ n) s) (yn n hsn).val z
        ∂conjugateKernelMeasure (P.metric (σ n)) (P.originalKernel (σ n)) t (xn n htn).val s) ≤ B) :
    (∫⁻ z, edist y z ∂Q.flow.kernel ⟨s, P.comparison.subset_domain none hs⟩
      ⟨t, P.comparison.subset_domain none ht⟩ st x) ≤ B := by
  let J := Icc (s : ℝ) (t : ℝ)
  have hJ : J ⊆ Iic h := fun z hz => hz.2.trans t.2
  let C := (P.comparison.reindex (Option.map σ)).restrictTime
    (inter_subset_left : Iic h ∩ J ⊆ Iic h)
  have sj : (s : ℝ) ∈ {(s : ℝ),(t : ℝ)} ∩ J := ⟨by simp,left_mem_Icc.mpr st⟩
  have tj : (t : ℝ) ∈ {(s : ℝ),(t : ℝ)} ∩ J := ⟨by simp,right_mem_Icc.mpr st⟩
  obtain ⟨k,late⟩ := eventually_atTop.mp (conv s t hJ).2.1
  let ι (n : ℕ) := n+k
  have hi : StrictMono ι := fun _ _ hlt => Nat.add_lt_add_right hlt k
  have past (n : ℕ) : (s : ℝ) ∈ C.times (some (ι n)) :=
    ⟨((late _ (Nat.le_add_left k n)).2 sj).1,s.2,sj.2⟩
  have future (n : ℕ) : (t : ℝ) ∈ C.times (some (ι n)) :=
    ⟨((late _ (Nat.le_add_left k n)).2 tj).1,t.2,tj.2⟩
  let sn : ↥(Iic h ∩ J) := ⟨s,s.2,sj.2⟩
  let : SeparableSpace (C.Space sn) := ‹SeparableSpace (P.comparison.Space s)›
  let : CompleteSpace (C.Space sn) := ‹CompleteSpace (P.comparison.Space s)›
  apply closed_dirac_kernel_moment_of_retained_comparison C
    (fun o => (P.poleRows (o.map σ)).conjugate) (fun n => some (ι n)) none
    sn ⟨t,t.2,tj.2⟩ past future ⟨hs,s.2,sj.2⟩ ⟨ht,t.2,tj.2⟩ st sj tj
    ((conv s t hJ).2.2.comp hi.tendsto_atTop) x (by
      exact (Q.fullSupport ⟨t, P.comparison.subset_domain none ht⟩).symm ▸ mem_univ x)
    (fun n => xn _ (future n).1)
    (Metric.tendsto_nhds.mpr (fun ε pos =>
      (hi.tendsto_atTop.eventually (cx ε pos)).mono (fun n hn => hn (future n).1)))
    y (fun n => yn _ (past n).1) (Metric.tendsto_nhds.mpr (fun ε pos =>
      (hi.tendsto_atTop.eventually (cy ε pos)).mono (fun n hn => hn (past n).1))) B
  filter_upwards [hi.tendsto_atTop.eventually cap] with n hn
  exact (P.original_dirac_kernel_moment_eq_physical _ _ _ st _ _).le.trans
    (hn (past n).1 (future n).1)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
