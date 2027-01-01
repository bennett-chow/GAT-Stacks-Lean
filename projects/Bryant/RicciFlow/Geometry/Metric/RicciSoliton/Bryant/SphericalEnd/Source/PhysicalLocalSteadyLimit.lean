/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownEmbeddings
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartInteriorOverlap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashRegularRadius
import DifferentialGeometry.Topology.Manifold.LocallyPathConnected

/-! # Physical smooth chart convergence near each regular four-dimensional tangent point -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩




open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace AnchoredBlowdownStage
variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l x₀ b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  (htan : P.IsTangentFlowAlong b q (ofConjugateHeatFlowSupport μ) d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))

local notation "R" => physicalSequence A htan hT hε hzero

open Bamler.MetricFlow.SmoothConvergence
variable (B : PhysicalSourceSlabs (physicalSequence A htan hT hε hzero))
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) {D J : Set ℝ}
    {H : ℝ≥0} {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) D}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)

variable [T2Space M] (ho : Tendsto order atTop atTop)


include hρ hS ho in
/-- A marked point of a genuine convergence chart has an open neighborhood
with actual embeddings into the rescaled physical steady soliton. -/
theorem exists_steady_embeddings_near_chart_point (ht : u ∈ interior K.lim.times)
    (x : K.lim.Carrier) :
    ∃ U : TopologicalSpace.Opens K.lim.Carrier, x ∈ U ∧ ∃ N : ℕ, ∃ Ψ : ℕ → U → M,
      ∃ hΨ : ∀ n, IsLocalDiffeomorph (𝓡 K.lim.dim) I₄ ∞ (Ψ n),
        (∀ n, Function.Injective (Ψ n)) ∧
        MetricCInfConvergenceOnCompacts (fun n => localPullMetric
          (scaleMetric ((d (B.index (ρ (n + N))) : ℝ) ^ 2) (sq_pos_of_pos (hd _)) g)
          (Ψ n) (hΨ n)) ((K.lim.metric u).restrictOpen U) ((K.lim.metric u).restrictOpen U) := by
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (Euc K.lim.dim) K.lim.Carrier
  let : LocallyPathConnectedSpace K.lim.Carrier :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners
      (𝓡 K.lim.dim)
  let : SecondCountableTopology K.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (Euc K.lim.dim) K.lim.Carrier
  obtain ⟨L,hL,hx,_⟩ := exists_compact_between (isCompact_singleton (x := x))
    isOpen_univ (subset_univ _)
  let V : TopologicalSpace.Opens K.lim.Carrier :=
    ⟨pathComponentIn (interior L) x,isOpen_interior.pathComponentIn x⟩
  have hi := hx (mem_singleton x)
  have : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_pathComponentIn hi)
  have hxV : x ∈ V := mem_pathComponentIn_self hi
  obtain ⟨Z,hZ,hxZ,hZV⟩ := exists_compact_between (isCompact_singleton (x := x)) V.isOpen
    (singleton_subset_iff.mpr hxV)
  let U : TopologicalSpace.Opens K.lim.Carrier := ⟨interior Z,isOpen_interior⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) U.isOpen)
  have hxU : x ∈ U := hxZ (mem_singleton _)
  have hUC : closure (U : Set _) ⊆ Z := closure_minimal interior_subset hZ.isClosed
  have hVC : closure (V : Set _) ⊆ L :=
    closure_minimal (pathComponentIn_subset.trans interior_subset) hL.isClosed
  obtain ⟨N,hl,hinj,hconv⟩ := exists_steady_embeddings_of_chart_core A htan hT hε hzero B
    hρ hS K ho ht U V ⟨x,hxU⟩ (hZ.of_isClosed_subset isClosed_closure hUC) (hUC.trans hZV)
      (hL.of_isClosed_subset isClosed_closure hVC)
  exact ⟨U,hxU,N,_,hl,hinj,hconv⟩

include ho in
/-- Every regular four-dimensional point of the tangent admits genuine smooth
local spatial approximations by the actual second dilations of the steady
soliton. The spatial chart still represents the specified tangent point. -/
theorem exists_steady_embeddings_at_regular_four
    {p₀ : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    (D : B.RadiusAtlas p₀) (hD : D.HasFullKernelMeasure) (hu : u < 0)
    (x : (ofConjugateHeatFlowSupport μ).flow.Slice (⟨u, hu.le⟩ : Iic (0 : ℝ)))
    (hx : (ofConjugateHeatFlowSupport μ).flow.HasLocalDimension ⟨⟨u, hu.le⟩, x⟩ 4) :
    ∃ i : D.chartIndex, ∃ h : u ∈ interior (D.chart i).lim.times, ∃ y : (D.chart i).lim.Carrier,
      (D.chart i).lim.slice ⟨u,interior_subset h⟩ y = x ∧
      ∃ U : TopologicalSpace.Opens (D.chart i).lim.Carrier, y ∈ U ∧
        ∃ N : ℕ, ∃ Ψ : ℕ → U → M,
          ∃ hΨ : ∀ n, IsLocalDiffeomorph (𝓡 (D.chart i).lim.dim) I₄ ∞ (Ψ n),
          (∀ n, Function.Injective (Ψ n)) ∧
          MetricCInfConvergenceOnCompacts (fun n => localPullMetric
            (scaleMetric ((d (B.index (D.index (n + N))) : ℝ) ^ 2) (sq_pos_of_pos (hd _)) g)
            (Ψ n) (hΨ n)) (((D.chart i).lim.metric u).restrictOpen U)
              (((D.chart i).lim.metric u).restrictOpen U) := by
  let Q := ofConjugateHeatFlowSupport μ
  let z : Q.flow.SpaceTime := ⟨⟨u, hu.le⟩, x⟩
  obtain ⟨_,i,⟨⟨y,s⟩,hys⟩⟩ := D.positive_radius_at_regular_four hD z hu hx
  obtain ⟨ψ,hψ,w,hw⟩ := Q.exists_regularChart_interior_time (by
    simpa only [interior_Iic,mem_Iio] using hu) (isRegularPoint_iff_exists_hasLocalDimension.mpr
      ⟨4,hx⟩)
  have he : ψ.toSpaceTime (w,⟨u,interior_subset hψ⟩) = z := by
    change (⟨_,_⟩ : Q.flow.SpaceTime) = ⟨_,_⟩
    exact congrArg (fun a : Q.flow.Slice ⟨u, hu.le⟩ => (⟨⟨u, hu.le⟩,a⟩ : Q.flow.SpaceTime)) hw
  have ht : u ∈ interior (D.chart i).lim.times :=
    (D.chart i).lim.mem_interior_times_of_overlap ψ hψ w (he ▸ ⟨(y,s),hys⟩)
  have hsu : (s : ℝ) = u := congrArg (fun z : Q.flow.SpaceTime => (z.time : ℝ)) hys
  have hs : s = ⟨u,interior_subset ht⟩ := Subtype.ext hsu
  rw [hs] at hys
  refine ⟨i,ht,y,?_,exists_steady_embeddings_near_chart_point A htan hT hε hzero B D.strictMono
    D.setting (D.chart i) ho ht y⟩
  exact eq_of_heq (SpaceTime.mk.inj hys).2

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
