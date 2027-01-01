/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedIntrinsicNashAtZeroAge

/-! # All finite entropy ages on the actual closed representatives used for tangent selection -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One choice of rows compares native and physical entropies at every fixed earlier time
of every converging family of strict-past poles on the original full slabs. -/
theorem exists_full_row_entropy_limits_at_original_poles
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ (X : ∀ o, (P.poleRows o).flow.SpaceTime) (J : Set ℝ),
      P.comparison.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J →
      ((X none).time : ℝ) < h → ∀ r : Iio ((X none).time : ℝ),
        Tendsto (fun i => pointedNashEntropy (P.metric (σ i))
          (heatKernelOverOfLocallySmooth _ ordConnected_Icc (P.ricciFlow (σ i)).locallySmooth)
          r (X (some (σ i))).time (X (some (σ i))).point.val) atTop
          (𝓝 (ambientPointedNashBefore Q full (X none) r)) := by
  obtain ⟨σ,hσ,limits⟩ := P.exists_original_rows_with_physical_pointed_nash_entropy
    dim full pole conc h17 hthree
  refine ⟨σ,hσ,?_⟩
  intro X J hx early r
  obtain ⟨u,base,agree,conv⟩ := P.exists_original_strict_past_admitted_points_identity X hx early
  let x := u none
  let xs (i : ℕ) := u (some (σ i))
  let fam := fun o : Option ℕ => P.originalOpenPairs (o.map σ)
  have eq : extend (P := fam) x xs = fun o : Option ℕ => u (o.map σ) := by funext o; cases o <;> rfl
  have conv' : (P.originalOpenComparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (extend (P := fam) x xs o).time) (fun o => (extend (P := fam) x xs o).point) J := by
    rw [eq]
    exact conv.comp_strictMono hσ
  have before : (r : ℝ) < (x.time : ℝ) := by
    change (r : ℝ) < ((P.originalOpenPoint none x).time : ℝ)
    rw [base]
    exact r.2
  let s : (P.originalOpenPairs none).times := ⟨r,
    (show (r : ℝ) < (X none).time from r.2).trans early,
    full.ge ((show (r : ℝ) < (X none).time from r.2).le.trans (Q.subset (X none).time.2))⟩
  have lim := (limits x xs J conv' s before).1.2
  change P.originalOpenPoint none x = X none at base
  simp only [dim,Nat.cast_ofNat] at lim
  norm_num only at lim
  change Tendsto _ atTop (𝓝 (ambientPointedNashBefore Q full (P.originalOpenPoint none x)
    ⟨r,before⟩)) at lim
  have same {v w : Q.flow.SpaceTime} (eq : v = w) {t : ℝ} (a : t < (v.time : ℝ))
      (b : t < (w.time : ℝ)) : ambientPointedNashBefore Q full v ⟨t,a⟩ =
        ambientPointedNashBefore Q full w ⟨t,b⟩ := by subst w; rfl
  rw [same base before r.2] at lim
  apply lim.congr'
  filter_upwards [hσ.tendsto_atTop.eventually agree] with i same
  exact congrArg (fun v : (P.poleRows (some (σ i))).flow.SpaceTime =>
    pointedNashEntropy (P.metric (σ i))
      (heatKernelOverOfLocallySmooth _ ordConnected_Icc (P.ricciFlow (σ i)).locallySmooth)
      r v.time v.point.val) same

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
