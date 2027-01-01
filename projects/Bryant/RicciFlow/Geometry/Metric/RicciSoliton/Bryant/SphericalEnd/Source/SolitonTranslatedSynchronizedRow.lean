/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedSynchronizedCharts
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalProductTubeTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedMarkedSlice

/-! # The original synchronized row has a round slice at the reference time -/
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
  [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯} (H : SmoothCylindricalModel g f)

include htan hT hε hzero in
/-- On a single synchronized row, the compact physical sections, genuine
curvature tracking and original H-center majority give a marking at the
*exact* reference time. This includes times discarded by the correspondences.
The entropy-flat original kernels use the very same stages. -/
theorem roundSliceMarking_of_synchronized_row (L : ℝ)
    (hflat : ∀ n, S.HasMarkedFlatWindow ((A n).slab.terminal (A n).stage)
      ((A n).slab.physicalPole (A n).stage) (l (A n).index) (d n) n L)
    (hc : (V).flow.IsHConcentrated (bamlerHn 4)) (hf : (V).flow.IsFutureContinuous)
    (hu : u < 0) {r : ℝ} (hmajor : ∀ᶠ n in atTop, (A n).HasMajority hdom r)
    (ho : Tendsto order atTop atTop) (K : ℕ → Set M)
    (htrack : ∀ n, (A n).TracksPhysicalCurvature H hdom (K n))
    (α : RoundLink) (Lk : BufferedCompactLevelLimit H x₀ (fun n => (d n : ℝ)) hd α)
    (hidx : Lk.index = id) : Nonempty (RoundSliceMarking (V) u) := by
  let : SimplyConnectedSpace RoundLink :=
    Geometry.RoundSphereQuotient.simplyConnectedSpace_sphere_of_one_lt (n := 3) (by norm_num)
  let R := physicalSequence A htan hT hε hzero
  obtain ⟨B⟩ := R.nonempty_physicalSourceSlabs
  obtain ⟨W'⟩ := original_product_charts_of_synchronized_row A htan hT hε hzero H hu ho K
    htrack α Lk hidx
  let E := W'.reindex B.index B.strictMono
  obtain ⟨η,hη,hgeom⟩ := B.exists_original_tube_tests_of_charts E hu
    ((tendsto_sliceTime A hε).comp B.strictMono.tendsto_atTop) r
  obtain ⟨θ,hθ⟩ := round_slice_of_original_heat_center_tube A htan hT hε hzero L hflat hc hf hu B
    Lk.limitMetric α _ hmajor hη hgeom
  exact ⟨⟨mem_Iic.mpr hu.le,hu,θ,hθ⟩⟩

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
