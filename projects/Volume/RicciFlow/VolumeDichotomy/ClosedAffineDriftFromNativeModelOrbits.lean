/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSinglePhysicalLiftOnComparisonWindow
import RicciFlow.VolumeDichotomy.ClosedPhysicalAffineDriftFromSurvivingTrajectories

/-! # Affine first moments from native trajectories on the prescribed window -/
noncomputable section
open Set Filter Metric MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- The dense-orbit estimate can be tested entirely in the original native charts.
Only epochs of the same model orbit occur, and its chart representatives may
change at every time of the open strip. -/
theorem original_global_affine_drift_of_covered_native_model_orbits
    (dim : Module.finrank ℝ E = 4) (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (pole : Q.HasSingletonSlice 0) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t)) (full : Q.times = Iic 0)
    {I : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel I (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (U : Set X) (dense : Dense U) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ m, (restrictFamily P.poleRows (Ioo a b) m).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun m => restrictFamily P.poleRows (Ioo a b) (m.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (pairs : ∀ i j, HeatKernelPairTendsto (K i) (K j)) (timewise : ∀ i, TimewiseTendsto (K i)) :
    let O := P.originalOpenPairs none
    let T := Q.times ∩ Iio (0 : ℝ)
    let J := Ioo (-4 : ℝ) (-(1 / 4))
    let ord : O.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    (∀ x ∈ U, ∃ z : ℝ → O.flow.SpaceTime,
      (∀ (t : T), (t : ℝ) ∈ J → z t = ⟨⟨t,t.2.2,t.2.1⟩,A.phiInv t x⟩) ∧
      (∀ q ∈ J, ∃ i, ∃ y : (K i).lim.Carrier, ∃ hq : q ∈ interior (K i).lim.times,
        (closedWindowRegularChartLift hb (htimes none) (K i).lim).toSpaceTime
          (y,⟨q,interior_subset hq⟩) = z q) ∧
      (∀ q ∈ J, ∃ (φ : O.flow.RegularChart) (U : Opens φ.Carrier) (γ : ℝ → U)
        (_ : q ∈ interior φ.times),
        let f (s : ℝ) (y : U) := -Real.log
          (pullFun φ id (nonterminalDensity ord O.conjugate) (s,y.val)) -
          (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-s)) - W
        (∀ᶠ s in 𝓝 q, HasMFDerivAt 𝓘(ℝ) (𝓡 φ.dim) γ s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun ((φ.metric s).restrictOpen U) (f s) (γ s)))) ∧
        (∀ᶠ s in 𝓝 q, ∃ hs : s ∈ interior φ.times,
          z s = φ.toSpaceTime ((γ s).val,⟨s,interior_subset hs⟩)))) →
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (st : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
        (∫⁻ z, edist (A.phiInv s x) z ∂Q.flow.kernel ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ st (A.phiInv t x)) ≤
          ENNReal.ofReal ((a + 16 * dist o x) * Real.sqrt ((t : ℝ) - s)) := by
  intro O T J ord orbits
  apply P.original_global_affine_drift_of_covered_physical_lifts dim conc pole future h17 hthree
    hε good W anchor complete sep full A o U dense hb htimes σ hσ K pairs timewise
  intro x hx
  obtain ⟨z,orbit,cover,native⟩ := orbits x hx
  have inner : Icc (-3 : ℝ) (-(1 / 2)) ⊆ J :=
    Icc_subset_Ioo (by norm_num) (by norm_num)
  obtain ⟨c,path⟩ := P.original_single_physical_lift_across_window_charts conc full hb
    htimes σ W K isOpen_Ioo (nonempty_Ioo.mpr (by norm_num : (-4 : ℝ) < -(1 / 4))) z cover native
  refine ⟨c,fun q hq => (path q (inner hq)).2.1,?_⟩
  intro t ht
  obtain ⟨eq,_,i,y,live,atPoint⟩ := path t (inner ht)
  refine ⟨i,y,live,atPoint,?_⟩
  rw [atPoint,orbit t (inner ht)] at eq
  exact eq_of_heq (SpaceTime.mk.inj eq).2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
