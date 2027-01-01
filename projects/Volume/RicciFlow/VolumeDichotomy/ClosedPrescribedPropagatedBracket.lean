/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalWindowEvolvedDriftSeed

/-! # The propagated initial bracket on a prescribed comparison, without any new extraction -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

open Classical in
/-- On any specified sequence of chart embeddings, propagation of a physical
weighted Laplacian and propagation of the transplanted limiting bracket differ
by a uniformly vanishing error at all subsequent closed poles. -/
theorem original_window_propagated_bracket_on_prescribed_maps {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (θ : ℕ → ℕ) (hθ : StrictMono θ) (V : Opens K.lim.Carrier)
    [Nonempty V] [SigmaCompactSpace V] {t : ℝ} (ht : t ∈ interior K.lim.times)
    (e : ℕ → V → N) (maps : ∀ i, ∃ ht' : t ∈ (K.chart (θ i)).times, ∀ y : V,
      e i y = ((K.chart (θ i)).slice ⟨t,ht'⟩ (K.toCarrier (θ i) y.val)).val) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let m := (K.lim.metric t).restrictOpen V
    let c := (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-t))
    let f (y : V) := -Real.log (v (t,y.val)) - c
    let F i := kernelPotential (P.metric (σ (θ i))) (P.originalKernel (σ (θ i))) t 0
      (P.pole (σ (θ i)))
      ∀ φ : V → ℝ, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        let u i := (e i).extend φ 0
        let S i (x : N) := (0-t)*(sliceLaplacian (P.metric (σ (θ i))) t (u i) x -
          (P.metric (σ (θ i)) t).inner x (gradientFun (P.metric (σ (θ i)) t) (F i) x)
            (gradientFun (P.metric (σ (θ i)) t) (u i) x))
        let l (x : V) := (0-t)*(laplacian (LeviCivita m) m φ x -
          m.inner x (gradientFun m f x) (gradientFun m φ x))
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ r ∈ Icc t 0, ∀ z,
          |kernelEvolution (P.metric (σ (θ i))) (P.originalKernel (σ (θ i))) t (S i) r z -
            kernelEvolution (P.metric (σ (θ i))) (P.originalKernel (σ (θ i))) t
              ((e i).extend l 0) r z| < ε := by
  intro R hI v m c f F φ smooth compact u S l ε pos
  let A := (K.comp hθ).ofMapMap
  let W : Opens A.lim.Carrier := V
  let : Nonempty W := ‹Nonempty V›
  let : SigmaCompactSpace W := ‹SigmaCompactSpace V›
  obtain ⟨o,admit,allSeeds⟩ := P.original_window_evolved_compact_drift_laplacian hb htimes
    (σ ∘ θ) (hσ.comp hθ) A W ht
  have em (i : ℕ) : e (i+o) = fun y : V =>
      ((A.chart (i+o)).slice ⟨t,admit i⟩ (A.toCarrier (i+o) y.val)).val :=
    funext (maps (i+o)).choose_spec
  rw [← map_add_atTop_eq_nat o,Filter.eventually_map]
  dsimp only [S,u]
  simp only [em]
  exact allSeeds φ smooth compact ε pos

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
