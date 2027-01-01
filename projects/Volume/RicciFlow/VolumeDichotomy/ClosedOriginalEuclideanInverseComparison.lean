/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactObservableJets
import RicciFlow.VolumeDichotomy.ClosedExhaustionCompactCoordinateObservables

/-! # One physical inverse comparison near a compact subset of the regular atlas -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The physical maps take values in one Euclidean space and the retraction recovers the
identity on a neighborhood of the chosen compact. Every physical chart reads the same maps,
with convergence of all coordinate derivatives on compact sets. -/
theorem original_euclidean_inverse_comparison_on_compact_atlas (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) :
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K t n
    let e (x : V) := SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) t.2 x.val
    ∀ [SigmaCompactSpace V] (C : Set V), IsCompact C → C.Nonempty →
      ∃ (m : ℕ) (f : Fin m → V → ℝ) (W : Opens V) (T : Opens (EuclideanSpace ℝ (Fin m)))
        (q : EuclideanSpace ℝ (Fin m) → V), C ⊆ W ∧
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f j) ∧ HasCompactSupport (f j)) ∧
      ContMDiffOn (𝓡 m) (𝓡 n) ∞ q T ∧
      (∀ x ∈ W, let a := WithLp.toLp 2 (fun j => f j x); a ∈ T ∧ q a = x) ∧
      ∃ off : ℕ, ∀ θ : ℕ → ℕ, StrictMono θ → (∀ i, off ≤ θ i) →
      ∃ u : ℕ → N → EuclideanSpace ℝ (Fin m), (∀ i, ContMDiff 𝓘(ℝ, E) (𝓡 m) ∞ (u i)) ∧
      ∀ (A : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
          (P.originalOpenComparison.reindex (Option.map σ)) ∅)
        (ha : t.val ∈ interior A.lim.times) (a : ℕ → A.lim.Carrier → N),
        (∀ᶠ i in atTop, ∃ hi : t.val ∈ (A.chart (θ i)).times, ∀ x,
          a i x = ((A.chart (θ i)).slice ⟨t,hi⟩ (A.toCarrier (θ i) x)).val) →
        (∀ i, ContMDiff (𝓡 A.lim.dim) 𝓘(ℝ, E) ∞ (a i)) → ∀ (x : A.lim.Carrier) (j : Fin m),
        MapCInfConvergenceOnCompacts (extChartAt (𝓡 A.lim.dim) x).target
          (fun i => scalarOnE (I := 𝓡 A.lim.dim) x (fun y => u i (a i y) j))
          (scalarOnE (I := 𝓡 A.lim.dim) x
            (e.extend (f j) 0 ∘ A.lim.slice ⟨t,interior_subset ha⟩)) := by
  classical
  intro n V e _ C cC occupied
  obtain ⟨m,f,W,T,q,inc,sm,sq,retr⟩ :=
    closedRegularSlice_compact_coordinate_observables (d := n) C cC occupied
  choose off lift using fun j =>
    P.original_compact_observable_jets_in_all_charts full conc σ hσ K t (f j) (sm j).1 (sm j).2
  refine ⟨m,f,W,T,q,inc,sm,sq,retr,Finset.univ.sup off,?_⟩
  intro θ hθ deep
  choose u su limits using fun j =>
    lift j θ hθ (fun i => (Finset.le_sup (Finset.mem_univ j)).trans (deep i))
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  refine ⟨fun i z => A (fun j => u j i z),?_,?_⟩
  · intro i
    exact A.contDiff.contMDiff.comp (contMDiff_pi_space.mpr fun j => su j i)
  · intro chart ha a row smooth x j
    exact limits j chart ha a row smooth x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
