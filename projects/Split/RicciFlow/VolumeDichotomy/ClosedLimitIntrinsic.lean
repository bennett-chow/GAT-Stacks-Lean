/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.VolumeDichotomy.ClosedStrongLimitLine
import RicciFlow.Bamler.MetricFlow.SmoothFlowIntrinsic
import RicciFlow.Bamler.MetricFlow.IntrinsicLimit
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsic

/-! # All strict-past slices of the actual ancient closed limit are length spaces -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The terminal pole is a singleton; every strictly earlier closed source
slice has its original smooth length metric. -/
theorem closedPoleHeatPair_intrinsic {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N) :
    (closedPoleHeatPair hh n g hg p).flow.IsIntrinsic := by
  exact isIntrinsic_superRicciFlowHeatKernelPair _ _ _ _ _ _

/-- Native closed-flow compactness and future continuity give intrinsicness
at *every* time below the pole, before any regularity or splitting theorem. -/
theorem AncientPoleLimit.strictPast_intrinsic {h : ℝ} (hh : 0 ≤ h)
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier) (p : ℕ → N)
    (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n))) :
    X.strictPast.IsIntrinsic := by
  let F := X.limit.flow
  have hF := (X.bounds _ Subset.rfl).concentrated
  have hconc (n : ℕ) : (closedPoleHeatPair hh n (g n) (hg n) (p n)).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
    have hgreat : IsGreatest (closedPoleSlab n h hh).carrier h :=
      isGreatest_Icc (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (superRicciFlowHeatKernelPair_compactnessBounds_of_locallySmooth ordConnected_Icc
      (hg n).locallySmooth ((hg n).isSuperRicciFlowOn.mono interior_subset)
      hgreat (p n) (singleton_subset_iff.mpr hgreat.1)
      zero_le_one (fun _ _ => le_rfl)).1.concentrated
  have hai : F.IsAlmostAlwaysIntrinsic := X.normal.isAlmostAlwaysIntrinsic ordConnected_Iic
    (fun o => match o with | none => hF | some n => hconc (X.seq n))
    (fun n => (closedPoleHeatPair_intrinsic hh (X.seq n) (g (X.seq n)) (hg (X.seq n))
      (p (X.seq n))).isAlmostAlwaysIntrinsic)
  have hI : X.limit.times.OrdConnected := by
    rw [X.allTimes]; exact ordConnected_Iic
  have hfull : Iic h ⊆ X.limit.times := X.allTimes.ge
  let T : Set X.limit.times := {t | F.IsIntrinsicAt t}
  have hdense : Dense T := by
    intro t
    have ht : (t : ℝ) ≤ h := X.limit.subset t.2
    have hbelow : ∃ s ∈ X.limit.times, s < (t : ℝ) :=
      ⟨t-1,hfull (show (t : ℝ)-1 ≤ h by linarith),by linarith⟩
    obtain ⟨u,_,hu,htend⟩ := hai.exists_seq_isIntrinsicAt_tendsto hI hbelow
    exact mem_closure_of_tendsto (tendsto_subtype_rng.mpr htend) (Eventually.of_forall hu)
  intro t
  let τ : X.limit.times := ⟨(t : ℝ),hfull (le_of_lt (show (t : ℝ) < h from t.2))⟩
  let pole : X.limit.times := ⟨h,hfull (show h ≤ h from le_rfl)⟩
  exact F.isIntrinsicAt_of_isFutureContinuous hI hF X.limit.sliceSupport_eq_univ hdense
    (fun _ ht => ht) X.futureContinuous (t := τ) ⟨pole,t.2,X.limit.nonempty_slice pole⟩

end RicciFlow.VolumeDichotomy
