/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EntropyFlatHeatCenterStages

/-! # The marked heat-center sequence with its own original entropy-flat structure -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u
namespace BryantBlueprint.SmoothCylindricalModel.AnchoredBlowdownStage
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
  {P : MetricFlowPair.{u} (Iio (0 : ℝ))} {hdom : Iio (0 : ℝ) ⊆ P.times}
  {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n)) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (htan : P.IsTangentFlowAlong b q Q d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0)) (hz : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))

/-- The regularity and soliton equations in the radius atlas may be applied to
the identical original physical sequence used for the metric and heat marks. -/
def entropyFlatPhysicalSequence (L : ℝ)
    (hflat : ∀ n, S.HasMarkedFlatWindow ((A n).slab.terminal (A n).stage)
      ((A n).slab.physicalPole (A n).stage) (l (A n).index) (d n) n L) :
    EntropyFlatTangent S Q := by
  let R := physicalSequence A htan hT hε hz
  choose hl K hK hk using hflat
  refine ⟨R,L,K,hK,?_⟩
  intro n
  have hpoint : S.coords (R.physicalPoleTime n) ((A n).slab.physicalPole (A n).stage) =
      R.physicalPole n := Homeomorph.apply_symm_apply ..
  exact hpoint ▸ hk n

@[simp] theorem entropyFlatPhysicalSequence_toPhysical (L : ℝ)
    (hflat : ∀ n, S.HasMarkedFlatWindow ((A n).slab.terminal (A n).stage)
      ((A n).slab.physicalPole (A n).stage) (l (A n).index) (d n) n L) :
    (entropyFlatPhysicalSequence A htan hT hε hz L hflat).toPhysicalTangentSequence =
      physicalSequence A htan hT hε hz := rfl

end BryantBlueprint.SmoothCylindricalModel.AnchoredBlowdownStage
