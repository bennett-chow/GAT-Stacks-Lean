/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCoreMassBuffer
import RicciFlow.Geometry.Metric.Convergence.CompactImageDiameter

/-! # Capture of regular chart cores in the physical comparisons -/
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
  (htan : P.IsTangentFlowAlong b q (ofConjugateHeatFlowSupport μ) d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))

local notation "R" => physicalSequence A htan hT hε hzero

open Bamler.MetricFlow.SmoothConvergence
variable (B : PhysicalSourceSlabs (physicalSequence A htan hT hε hzero))
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) {D J : Set ℝ}
    {H : ℝ≥0} {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) D}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)

attribute [local irreducible] physicalSequence

set_option maxHeartbeats 600000 in
-- The supported slice and its physical isometry use both levels of measured rescaling.
include hρ hS in
/-- Each compact core of a regular second-limit chart, in a relatively compact
connected region and with nonempty interior, is eventually inside the full
controlled ball of the actual closed-to-steady comparison. -/
theorem eventually_closed_chart_in_anchored_ball (ht : u ∈ interior K.lim.times)
    (V : TopologicalSpace.Opens K.lim.Carrier) [PathConnectedSpace V]
    (hV : IsCompact (closure (V : Set K.lim.Carrier))) {L : Set V} (hL : IsCompact L)
    (hne : (interior (Subtype.val '' L : Set K.lim.Carrier)).Nonempty) :
    ∀ᶠ (n : ℕ) in atTop, ∀ x : V, x ∈ L →
      B.chartPointAt K n (sliceTime A (B.index (ρ n))) (x : V) ∈
        riemannianClosedBallOf (M := S.Space)
          ((R).physicalMetricFamily (B.index (ρ n)) (sliceTime A (B.index (ρ n))))
          (A (B.index (ρ n))).mark ((A (B.index (ρ n))).radius + T (B.index (ρ n))) := by
  let k : ℕ → ℕ := B.index ∘ ρ
  let r (n : ℕ) : ℝ := sliceTime A (k n)
  have hk := (B.strictMono.comp hρ).tendsto_atTop
  have hr : Tendsto r atTop (𝓝 u) := (tendsto_sliceTime A hε).comp hk
  have hu : u < 0 := by
    have hs := interior_mono K.lim.times_subset ht
    change u ∈ interior (Iic (0 : ℝ)) at hs
    simpa only [interior_Iic,mem_Iio] using hs
  exact eventually_chart_core_in_mass_buffer (Seq := R) (μ := μ) (ρ := ρ) B hS K ht hr
    (fun n => (A (k n)).mark)
    (fun n => (A (k n)).radius) (T ∘ k) (ε ∘ k) (fun n => (A (k n)).radius_pos.le)
    (hT.comp hk) (hε.comp hk)
    (fun n hs => retainedTime_slab_concentration A htan hT hε hzero B hu (ρ n) hs) V hV hL hne

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
