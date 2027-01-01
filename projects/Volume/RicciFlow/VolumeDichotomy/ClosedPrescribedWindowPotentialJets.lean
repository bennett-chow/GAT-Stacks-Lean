/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalWindowPotentialJets
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition

/-! # The potential jet limit on any previously selected family of physical slice maps -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

open Classical in
/-- Recover the spatial jets of the normalized logarithmic density on every
prescribed slice embedding of a later extraction. The comparison indices and
maps precede the choice of a coordinate center. -/
theorem original_window_potential_jets_on_prescribed_embeddings {a b : ℝ} (hb : b ≤ 0)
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
    let f (y : V) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-t))
    let F i := kernelPotential (P.metric (σ (θ i))) (P.originalKernel (σ (θ i))) t 0
      (P.pole (σ (θ i)))
    ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f ∧
      (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i)) ∧
      ∀ x : V, MapCInfConvergenceOnCompacts (extChartAt (𝓡 K.lim.dim) x).target
        (fun i => scalarOnE (I := 𝓡 K.lim.dim) x (F i ∘ e i))
        (scalarOnE (I := 𝓡 K.lim.dim) x f) := by
  intro R hI v f F
  let A := (K.comp hθ).ofMapMap
  let W : Opens A.lim.Carrier := V
  let : Nonempty W := ‹Nonempty V›
  let : SigmaCompactSpace W := ‹SigmaCompactSpace V›
  obtain ⟨o,admit,_,_,_,hf,reg,jets⟩ := P.original_window_slice_metric_and_potential_jets
    hb htimes (σ ∘ θ) (hσ.comp hθ) A W ht
  refine ⟨hf,?_,?_⟩
  · have shifted : ∀ᶠ i in Filter.map (fun i : ℕ => i+o) atTop,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i) := reg
    simpa only [map_add_atTop_eq_nat] using shifted
  · intro x
    apply (mapCInfConvergenceOnCompacts_shift_iff _ _ _ o).mp
    have em (i : ℕ) : e (i+o) = fun y : V =>
        ((A.chart (i+o)).slice ⟨t,admit i⟩ (A.toCarrier (i+o) y.val)).val :=
      funext (maps (i+o)).choose_spec
    simp only [em]
    exact jets x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
