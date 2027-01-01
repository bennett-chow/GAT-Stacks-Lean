/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedTubeRecognition
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedAnchorMajority
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredFlatTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalCoveredRadiusAtlas

/-! # Round recognition for the same entropy-flat anchored original stages -/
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
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ
variable (htan : P.IsTangentFlowAlong b q (ofConjugateHeatFlowSupport μ) d)
  (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0)) (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))
local notation "R" => physicalSequence A htan hT hε hzero
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- Use the marked heat-center source itself for the simultaneous entropy,
curvature and probability tests. No radius atlas, actual heat probabilities at
sampling times or retained time schedule is included in the geometric inputs. -/
theorem round_slice_of_original_heat_center_tube (L : ℝ)
    (hflat : ∀ n, S.HasMarkedFlatWindow ((A n).slab.terminal (A n).stage)
      ((A n).slab.physicalPole (A n).stage) (l (A n).index) (d n) n L)
    (hc : (V).flow.IsHConcentrated (bamlerHn 4)) (hf : (V).flow.IsFutureContinuous)
    (hu : u < 0) (B : PhysicalSourceSlabs (R)) (h : SmoothRiemannianMetric (𝓡 3) N) (a : N)
    (z : ℕ → RiemannianSlice ((euclideanMetric (E := ℝ)).prod h) → S.Space)
    {r η : ℝ} (hm : ∀ᶠ n in atTop, (A n).HasMajority hdom r) (hη : 0 < η)
    (hgeom : B.OriginalTubeTests ((RiemannianSlice.homeomorph _) (0, a)) u η z (fun j =>
      riemannianClosedBallOf (M := S.Space) ((R).physicalMetricFamily (B.index j)
        (sliceTime A (B.index j))) (A (B.index j)).mark r)) :
    ∃ θ : (V).flow.Slice ⟨u,mem_Iic.mpr hu.le⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist ⟨u,hu⟩ (θ x) (θ y) :=
  let E := entropyFlatPhysicalSequence A htan hT hε hzero L hflat
  let B' : PhysicalSourceSlabs E.toPhysicalTangentSequence := B
  let p₀ : (V).flow.Slice ⟨0,mem_Iic.mpr le_rfl⟩ :=
    Classical.choice ((V).conjugate.probability ⟨0,mem_Iic.mpr le_rfl⟩).nonempty
  let D : B'.RadiusAtlas p₀ := Classical.choice (B'.nonempty_radiusAtlas hc hf p₀)
  D.round_slice_of_original_tube h a ⟨u,hu⟩ hf z
    (fun j => riemannianClosedBallOf (M := S.Space) ((R).physicalMetricFamily (B.index j)
      (sliceTime A (B.index j))) (A (B.index j)).mark r) (fun j => sliceTime A (B.index j))
    ((tendsto_sliceTime A hε).comp B.strictMono.tendsto_atTop)
    (eventually_original_anchor_majority A htan hT hε hzero B hu hm) hη hgeom

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
