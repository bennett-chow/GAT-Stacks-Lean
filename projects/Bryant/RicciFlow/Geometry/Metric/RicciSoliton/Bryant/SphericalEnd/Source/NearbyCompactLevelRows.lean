/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenteredRoundLevels
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRowTransfer
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BufferedCenteredCompactLink
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.UniformBallRadiusRows

/-! # Compact transverse spherical sections on sufficiently close actual tangent rows -/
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

open BryantLaw
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
local notation "J" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)

variable [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯} (H : SmoothCylindricalModel g f)

include H in
/-- Every sufficiently late nearby tangent row carries an exact compact spherical
section on a subsequence of its own physical dilations. Its single global marking
has a smooth metric limit and a fixed two-sided buffer of original physical
curvature bounds. The input uses only finite-window measured convergence to
the shrinking round tangent and the actual tracked anchored stages. -/
theorem eventually_buffered_compact_level_rows
    {t : ℕ → Ico 0 S.endTime} {z : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {b : P.times} {q : P.flow.Slice b} {F : MetricFlow.{u} (Iic (0 : ℝ))}
    {μ : F.ConjugateHeatFlow} (V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (d : ℕ → ℕ → ℝ≥0) [hne : ∀ i n, NeZero (d i n)] (hd : ∀ i n, 0 < (d i n : ℝ))
    (hz : ∀ i, Tendsto (fun n => (d i n : ℝ)) atTop (𝓝 0))
    (hv : ∀ i, P.IsTangentFlowAlong b q (V i) (d i))
    (hlim : ∀ T : ℝ, 0 < T → Tendsto
      (fun i => modelWindowDistance (V i) (ofConjugateHeatFlowSupport μ) T) atTop (𝓝 0))
    (x : ℕ → ℕ → M) {T ε : ℕ → ℝ} {order : ℕ → ℕ} {u : ℝ}
    (A : ∀ i n, AnchoredBlowdownStage (g := g) hdom t z l (x i n) b q (d i n)
      (hd i n) u (T (i+n)) (ε (i+n)) (order (i+n)))
    (hT : Tendsto T atTop atTop) (hε : Tendsto ε atTop (𝓝 0)) (ho : Tendsto order atTop atTop)
    (hu : u < 0) (hQ : (ofConjugateHeatFlowSupport μ).HasSingletonSlice 0)
    (hfut : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous)
    (hH : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hr : IsRoundShrinkingCylinder (ofConjugateHeatFlowSupport μ)) (α : RoundLink)
    {C₀ : ℝ} (hC : 0 ≤ C₀) (hm : ∀ i n, (A i n).HasMajority hdom C₀)
    (K : ℕ → ℕ → Set M) (htrack : ∀ i n, (A i n).TracksPhysicalCurvature H hdom (K i n)) :
    ∀ᶠ i in atTop, Nonempty (AnchoredBlowdownStage.BufferedCompactLevelLimit H (x i)
      (fun n => (d i n : ℝ)) (hd i) α) := by
  let L := scaleMetric (-4*u) (by linarith) roundLinkMetric
  let D := centeredCompactLinkRadius g f L α
  have hD : 0 < D := centeredCompactLinkRadius_pos L α
  obtain ⟨a, ha, hrads⟩ := exists_uniform_ball_radius_rows hdom V d hd hz hv hlim x A hT hε
    hu hQ hfut hH hr α hC hm (2*((D+1)+1)) (by positivity)
  have hlevels := eventually_centered_level_rows hdom H V d hd hz hv hlim x A hT hε ho hu
    hQ hfut hH hr α hC hm 0 (by norm_num : 0 < (1 : ℝ))
  filter_upwards [hrads, hlevels] with i hi hlev
  let := hne i
  have hi₀ : Tendsto (fun n : ℕ => i+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id
  exact AnchoredBlowdownStage.buffered_compact_level_of_ball_radius (A i) (hv i)
    (hT.comp hi₀) (hε.comp hi₀) (hz i) H L α ha hu (ho.comp hi₀) (K i)
    (htrack i) hi 0 1 hlev

end BryantBlueprint.SmoothCylindricalModel
