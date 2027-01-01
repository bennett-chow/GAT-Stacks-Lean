/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineAncientCaloricField
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientRigidEnergyLimit
import RicciFlow.VolumeDichotomy.ClosedStrongLineCommonEnergies
import RicciFlow.VolumeDichotomy.ClosedStrongLinePhysicalBands
import RicciFlow.VolumeDichotomy.ClosedStrongLineStageCoordinate
import RicciFlow.VolumeDichotomy.ClosedOriginalChartTimeWindows
import RicciFlow.VolumeDichotomy.ClosedSignedHeatAtlasCoordinate

/-! # A stationary unit parallel gradient field on the full strict-past atlas -/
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

set_option maxHeartbeats 1000000 in
-- The original physical energies and both subsequence maps occur in the same application.
/-- The same closed splitting coordinate has one smooth caloric limit over
all rational bands of the prescribed strict-past atlas. On every such band
the global closed energies give unit gradient, zero Hessian and stationarity. -/
theorem closedStrongLine_rigid_coordinate_on_original_ancient_atlas
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStronglySplit (g n) (H n) h (δ n) 1 (p n) 1) →
    ∃ y : ℕ → Fin 1 → ℝ → N → ℝ,
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) ∧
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
            let w (z : (⊤ : Opens (K k.1).lim.Carrier)) := v k (t, z.val)
            normGradSqFun m w x = 1 ∧ hessTensorAt m w x = 0 ∧
              HasDerivAt (fun q => v k (q, x.val)) 0 t := by
  classical
  intro H hsplit
  obtain ⟨y, hy, energy⟩ :=
    closedStrongLine_exists_common_coordinates_vanishing_energies hh g hg p hδ hlim hsplit
  refine ⟨y, hy, ?_⟩
  intro hN X P σ hσ ι _ K A D F S
  obtain ⟨τ, u, v, hτ, hu, reg⟩ := closedStrongLine_common_caloric_on_original_ancient_atlas
    hh g hg p hlim y hy hN X σ hσ ι K
  refine ⟨τ, u, v, hτ, hu, ?_⟩
  intro k
  obtain ⟨smooth, vals, jets, agrees, heq⟩ := reg k
  refine ⟨smooth, vals, jets, agrees, ?_⟩
  let W : Opens (K k.1).lim.Carrier := ⊤
  let : Nonempty W := ⟨⟨k.2.nonempty.some, mem_univ _⟩⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 (K k.1).lim.dim) W.isOpen)
  let idx := X.seq ∘ σ
  have hi := (X.seq_strict.comp hσ).tendsto_atTop
  let f (i : ℕ) := y (idx i) 0
  have hf : ∀ᶠ i in atTop,
      IsHeatOn (RealTimeInterval.closed k.2.outerLeft k.2.outerRight
        (k.2.left_mem.1.trans k.2.left_mem.2).le) (leviCivitaFamily (P.metric (σ i))) (f i) := by
    have whole := closedStrongLine_eventually_contains_physical_band
      (k.2.left_mem.1.trans k.2.left_mem.2).le k.2.before_pole hlim
    filter_upwards [hi.eventually hy, hi.eventually whole] with i hs hb
    exact strongSplitting_component_classical_on_subband (g (idx i)) (p (idx i)) hs 0
      (k.2.left_mem.1.trans k.2.left_mem.2).le hb
  let κ := idx ∘ τ
  have hκ : Tendsto κ atTop atTop := hi.comp hτ.tendsto_atTop
  obtain ⟨ε, hε, hband⟩ := closedStrongLine_exists_band k.2.ordered.le
    (k.2.right_mem.2.trans k.2.before_pole)
  have hrε := (splitting_time_order (T := h) hε.1 hε.2 zero_lt_one).2
  have gram := (energy ε hε).1.comp hκ
  simp only [splittingGramError, inv_one, one_pow, ENNReal.ofReal_one, one_mul, ite_true] at gram
  exact P.original_strict_past_signed_rigidity_of_closed_energies X.allTimes
    (X.bounds _ Subset.rfl).concentrated σ hσ (K k.1) W k.2.left_mem k.2.right_mem k.2.ordered
    k.2.in_chart f hf τ hτ (v k) smooth jets heq hrε (Ioo_subset_Icc_self.trans hband)
    (hκ.eventually (closedStrongLine_eventually_continuous_defects hh g hg p hlim y hε hy))
    gram ((energy ε hε).2.comp hκ)

end RicciFlow.VolumeDichotomy
