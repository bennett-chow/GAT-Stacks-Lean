/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedAtlas
import RicciFlow.VolumeDichotomy.ClosedStrongLinePhysicalBands
import RicciFlow.VolumeDichotomy.ClosedStrongLineStageCoordinate
import RicciFlow.VolumeDichotomy.ClosedOriginalChartTimeWindows
import RicciFlow.VolumeDichotomy.ClosedSignedHeatAtlasCoordinate

/-! # A physical signed caloric field on the full strict-past atlas -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The same closed splitting coordinate has one smooth caloric limit over
all rational bands of any prescribed countable strict-past atlas. Overlaps
have identical values and the glued height is continuous on their union. -/
theorem closedStrongLine_common_caloric_on_original_ancient_atlas
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    let P := X.closedNoncollapsedPresentation hh g hg p L hN
    ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (ι : Type*) [Countable ι]
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      let A := (i : ι) × OriginalChartTimeWindow (K i).lim h
      let D (k : A) := Ioo (k.2.left : ℝ) (k.2.right : ℝ) ×ˢ (univ : Set (K k.1).lim.Carrier)
      let F (k : A) i := pullFun ((K k.1).chart i) ((K k.1).toCarrier i)
        (fun z => y (X.seq (σ i)) 0 z.time z.point.val)
      let S (k : A) := {p : (K k.1).lim.Carrier × (K k.1).lim.times | ((p.2 : ℝ), p.1) ∈ D k}
      ∃ (τ : ℕ → ℕ) (u : (P.originalOpenPairs none).flow.SpaceTime → ℝ)
        (v : ∀ k : A, ℝ × (K k.1).lim.Carrier → ℝ), StrictMono τ ∧
        ContinuousOn u (⋃ k : A, (K k.1).lim.toSpaceTime '' S k) ∧
        ∀ k, ContMDiffOn (𝓘(ℝ).prod (𝓡 (K k.1).lim.dim)) 𝓘(ℝ) ∞ (v k) (D k) ∧
          TendstoLocallyUniformlyOn (fun i => F k (τ i)) (v k) atTop (D k) ∧
          (∀ c : OpenPartialHomeomorph (ℝ × (K k.1).lim.Carrier)
              (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ
                (EuclideanSpace ℝ (Fin (K k.1).lim.dim))))),
            ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ
              (EuclideanSpace ℝ (Fin (K k.1).lim.dim)))))
              (𝓘(ℝ).prod (𝓡 (K k.1).lim.dim)) ∞ c.symm c.target →
            MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D k)
              (fun i z => F k (τ i) (c.symm z)) (fun z => v k (c.symm z))) ∧
          (∀ p ∈ S k, u ((K k.1).lim.toSpaceTime p) = v k (p.2, p.1)) ∧
          ∀ t ∈ Ioo (k.2.left : ℝ) (k.2.right : ℝ), ∀ x : (⊤ : Opens (K k.1).lim.Carrier),
            let m := ((K k.1).lim.metric t).restrictOpen ⊤
            HasDerivAt (fun q => v k (q, x.val))
              (laplacian (LeviCivita m) m (fun z => v k (t, z.val)) x) t := by
  classical
  intro H hy hN X P σ hσ ι _ K A D F S
  let B (k : A) := K k.1
  let W (k : A) : Opens (B k).lim.Carrier := ⊤
  let : ∀ k, Nonempty (W k) := fun k => ⟨⟨k.2.nonempty.some, mem_univ _⟩⟩
  let : ∀ k, SigmaCompactSpace (W k) := fun k => isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 (B k).lim.dim) (W k).isOpen)
  let idx := X.seq ∘ σ
  have hi := (X.seq_strict.comp hσ).tendsto_atTop
  let f (i : ℕ) := y (idx i) 0
  have heat (k : A) : ∀ᶠ i in atTop,
      IsHeatOn (RealTimeInterval.closed k.2.outerLeft k.2.outerRight
        (k.2.left_mem.1.trans k.2.left_mem.2).le) (leviCivitaFamily (P.metric (σ i))) (f i) := by
    have H := closedStrongLine_eventually_contains_physical_band
      (k.2.left_mem.1.trans k.2.left_mem.2).le k.2.before_pole hlim
    filter_upwards [hi.eventually hy, hi.eventually H] with i hsplit hband
    exact strongSplitting_component_classical_on_subband (g (idx i)) (p (idx i)) hsplit 0
      (k.2.left_mem.1.trans k.2.left_mem.2).le hband
  choose C hC bound using fun k : A =>
    closedStrongLine_square_mass_on_physical_band hh g hg p hlim y hy k.2.left k.2.right
      k.2.ordered.le (k.2.right_mem.2.trans k.2.before_pole)
  obtain ⟨τ, v, hτ, hlocal, _⟩ := P.original_strict_past_common_caloric_field X.allTimes
    (X.bounds _ Subset.rfl).concentrated σ hσ B W
    (fun k => k.2.outerLeft) (fun k => k.2.outerRight) (fun k => k.2.left)
    (fun k => k.2.right) (fun k => k.2.left_mem) (fun k => k.2.right_mem) (fun k => k.2.ordered)
    (fun k => k.2.in_chart) f heat C hC (fun k => hi.eventually (bound k))
  obtain ⟨u, hu, agrees, _⟩ := closedLine_signed_coordinate_on_chart_images B D
    (fun _ => isOpen_Ioo.prod isOpen_univ) (fun n z => y (idx n) 0 z.time z.point.val) hτ v
    (fun k => (hlocal k).1.continuousOn) (fun k => (hlocal k).2.1)
  exact ⟨τ, u, v, hτ, hu, fun k => ⟨(hlocal k).1, (hlocal k).2.1,
    (hlocal k).2.2.1, agrees k, (hlocal k).2.2.2⟩⟩

end RicciFlow.VolumeDichotomy
