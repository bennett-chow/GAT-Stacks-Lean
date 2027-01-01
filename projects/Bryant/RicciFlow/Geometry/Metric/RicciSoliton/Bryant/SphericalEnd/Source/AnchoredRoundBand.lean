/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalAnchoredBandLift

/-! # Marked whole spherical bands in the actual smooth steady soliton -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v w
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
    (hS : Setting (B.subsequencePairs ρ) C J H)

variable [T2Space M] (ho : Tendsto order atTop atTop)

attribute [local irreducible] physicalSequence

set_option maxHeartbeats 850000 in
-- The comparison is composed across the anchored and the supported moving-time stages.
include hρ hS ho in
/-- A smoothly covered round tangent slice supplies embeddings into the original
steady manifold of every whole bounded spherical band. The prescribed original
dilations pull back to the shrinking round metric with all intrinsic derivatives. -/
theorem exists_steady_round_band
    (hu : u < 0) (huQ : u ∈ (ofConjugateHeatFlowSupport μ).times)
    {ι : Type w} (K : ι → ConvergenceChart (B.subsequencePairs ρ) C J)
    [∀ i, Nonempty (K i).lim.Carrier] (hK : ∀ i, u ∈ interior (K i).lim.times)
    (e : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨u, huQ⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨u, hu⟩ (e x) (e y))
    (hcov : ∀ y, ∃ i p, e ((K i).lim.slice ⟨u, interior_subset (hK i)⟩ p) = y)
    {a c : ℝ} (hac : a < c) :
    let k := B.index ∘ ρ
    let W := roundBandOpen a c
    ∃ (N : ℕ) (Φ : ℕ → W → M) (hf : ∀ n, IsLocalDiffeomorph I₄ I₄ ∞ (Φ n)),
      (∀ n, Function.Injective (Φ n)) ∧
      MetricCInfConvergenceOnCompacts
        (fun n => localPullMetric (scaleMetric ((d (k (n+N)) : ℝ)^2)
          (sq_pos_of_pos (hd (k (n+N)))) g) (Φ n) (hf n))
        (roundBandMetric ⟨u, hu⟩ a c) (roundBandMetric ⟨u, hu⟩ a c) := by
  intro k W
  let r (n : ℕ) := sliceTime A (k n)
  have hk := (B.strictMono.comp hρ).tendsto_atTop
  have hr : Tendsto r atTop (𝓝 u) := (tendsto_sliceTime A hε).comp hk
  obtain ⟨s, m, i, L, hL, hs, hclosed⟩ := B.exists_round_physical_band hS hr huQ hu K hK e he
    hcov hac
  obtain ⟨N, Φ, hf, hi, hm, _⟩ := lift_captured_polar_sheet A htan hT hε hzero B hρ hS ho hu
    K hK s i L hL hs hclosed
  exact ⟨N, Φ, hf, hi, hm⟩

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
