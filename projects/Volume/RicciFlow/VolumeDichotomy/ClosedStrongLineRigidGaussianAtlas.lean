/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineGaussianOnAncientAtlas
import RicciFlow.VolumeDichotomy.ClosedStrongLineAncientRigidCoordinate

/-! # One rigid signed height with Gaussian increments on a full-mass regular atlas -/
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
-- Elaborate one joint extraction through the reindexed original atlas and all its time windows.
/-- Choose one stable original atlas and one signed coordinate. On every chart
the coordinate is stationary with unit parallel gradient. Its transition law
from each regular later pole to every earlier time is exactly the line heat kernel. -/
theorem closedStrongLine_exists_rigid_gaussian_height_on_full_atlas
    (dim : Module.finrank ℝ E = 4) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStronglySplit (g n) (H n) h (δ n) 1 (p n) 1) →
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    let P := X.closedNoncollapsedPresentation hh g hg p L hN
    let Q := P.originalOpenPairs none
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (Option.map σ o))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅) (u : Q.flow.SpaceTime → ℝ),
      (∀ s : Q.times, ∀ (t : Q.times) (hst : s < t) (x : Q.flow.Slice t),
        Q.flow.kernel s t hst.le x (⋃ j : {i // s.val ∈ interior (K i).lim.times},
          range ((K j.val).lim.slice ⟨s.val,interior_subset j.property⟩)) = 1) ∧
      (∀ b : ι, ∀ (t : (K b).lim.times), t.val ∈ interior (K b).lim.times →
        ∀ (q : (K b).lim.Carrier) (s : Q.times) (hst : s.val < t.val),
        let z := (K b).lim.toSpaceTime (q,t)
        (Q.flow.kernel s z.time hst.le z.point).map (fun a => u ⟨s,a⟩) =
          ProbabilityTheory.gaussianReal (u z) (2 * Real.toNNReal (t.val-s.val))) ∧
      ∀ (b : ι) (t : ℝ) (ht : t ∈ interior (K b).lim.times),
        let m := ((K b).lim.metric t).restrictOpen ⊤
        let w (z : (⊤ : Opens (K b).lim.Carrier)) :=
          u ((K b).lim.toSpaceTime (z.val,⟨t,interior_subset ht⟩))
        ∀ x, normGradSqFun m w x = 1 ∧ hessTensorAt m w x = 0 := by
  classical
  intro H split hN X P Q
  have conc := (X.bounds _ Subset.rfl).concentrated
  obtain ⟨σ,hσ,ι,hι,K,_,_,_,_,_,mass⟩ := P.exists_original_stable_covering_atlas_of_full_mass
    dim X.allTimes X.pole (dim ▸ conc) h17 hthree
  let : Countable ι := hι
  obtain ⟨y,hy,rigid⟩ := closedStrongLine_rigid_coordinate_on_original_ancient_atlas
    (L := L) hh g hg p hδ hlim split
  obtain ⟨τ,u,v,hτ,_,bands⟩ := rigid hN X σ hσ ι K
  have law := closedStrongLine_gaussian_for_convergent_signed_height hh g hg p hlim y hy hN
    X σ hσ ι K τ hτ u v (fun k => ⟨(bands k).1.continuousOn,(bands k).2.1,(bands k).2.2.2.1⟩)
  have full (s t : Q.times) (hst : s < t) (x : Q.flow.Slice t) :=
    (mass ⟨s.val,s.property.1⟩).2 ⟨t.val,t.property.2⟩ hst x
  refine ⟨σ,hσ,ι,hι,K,u,full,fun b t ht q s hst => law b t ht q s hst (full _ _ hst _),?_⟩
  intro b t ht m w x
  obtain ⟨band,inside⟩ := exists_originalChartTimeWindow (K b).lim x.val ht
    ((K b).lim.times_subset (interior_subset ht)).1
  let k : (l : ι) × OriginalChartTimeWindow (K l).lim h := ⟨b,band⟩
  have eqn : w = fun z => v k (t,z.val) := funext fun z =>
    (bands k).2.2.2.1 (z.val,⟨t,interior_subset ht⟩) ⟨inside,mem_univ _⟩
  rw [eqn]
  have data := (bands k).2.2.2.2 t inside x
  exact ⟨data.1,data.2.1⟩

end RicciFlow.VolumeDichotomy
