/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundDiagonalBallRadius
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRowTransfer

/-! # Uniform two-sided curvature radii on the marked balls of nearby tangent rows -/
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

/-- For each prescribed physical ball radius, a single smaller parabolic radius
works on all sufficiently deep stages of every sufficiently late tangent row.
This is a uniform two-sided bound in original closed-flow coordinates. -/
theorem exists_uniform_ball_radius_rows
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
    (hT : Tendsto T atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hu : u < 0) (hQ : (ofConjugateHeatFlowSupport μ).HasSingletonSlice 0)
    (hfut : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous)
    (hH : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hr : IsRoundShrinkingCylinder (ofConjugateHeatFlowSupport μ)) (α : RoundLink)
    {C₀ : ℝ} (hC : 0 ≤ C₀) (hm : ∀ i n, (A i n).HasMajority hdom C₀)
    (D₀ : ℝ) (hD₀ : 0 ≤ D₀) :
    ∃ a > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ n in atTop, (A i n).HasBallCurvatureRadius hdom D₀ a := by
  classical
  by_contra hbad
  let δ (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := Nat.one_div_pos_of_nat
  have hsmall : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h' (m l : ℕ) : ∃ i > l, ∃ᶠ n in atTop, ¬(A i n).HasBallCurvatureRadius hdom D₀ (δ m) := by
    have hb : ¬ ∀ᶠ i in atTop, ∀ᶠ n in atTop,
        (A i n).HasBallCurvatureRadius hdom D₀ (δ m) := fun h => hbad ⟨δ m,hδ m,h⟩
    obtain ⟨i,hi,hl⟩ := ((not_eventually.mp hb).and_eventually (eventually_gt_atTop l)).exists
    exact ⟨i,hl,not_eventually.mp hi⟩
  choose row hnext hfail using h'
  let σ : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (row 0 0) (fun n i => row (n+1) i)
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun n => hnext (n+1) (σ n)
  have hf (i : ℕ) : ∃ᶠ n in atTop, ¬(A (σ i) n).HasBallCurvatureRadius hdom D₀ (δ i) := by
    cases i with
    | zero => exact hfail 0 0
    | succ m => exact hfail (m+1) (σ m)
  obtain ⟨K,hK⟩ := exists_tail_diagonal_tangent_scales P.flow b q
    (fun _ hy => hdom ((mem_Iic.mp hy).trans_lt (P.subset b.2))) (V ∘ σ) _ hQ
    (fun i => d (σ i)) (fun i => hz _) (fun i => isTangentFlowAlong_iff.mp (hv (σ i)))
    (fun T hT => (hlim T hT).comp hσ.tendsto_atTop)
  choose k hfail' hk using fun i => ((hf i).and_eventually (eventually_ge_atTop (K i))).exists
  let := fun i => hne (σ i) (k i)
  have hsum : Tendsto (fun i => σ i+k i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right (σ i) (k i)) hσ.tendsto_atTop
  obtain ⟨hz',ht⟩ := hK k hk
  obtain ⟨κ,hκ,a,ha,he⟩ := AnchoredBlowdownStage.exists_ball_radius_of_round_diagonal
    (fun i => A (σ i) (k i)) (isTangentFlowAlong_iff.mpr ht) (hT.comp hsum)
    (hε.comp hsum) hz' hu hfut hH hr α hC (fun i => hm (σ i) (k i)) D₀ hD₀
  obtain ⟨i,hi,hs⟩ := (he.and ((hsmall.comp hκ.tendsto_atTop).eventually_lt_const ha)).exists
  exact hfail' (κ i) (hi.mono _ _ (hδ _) hs.le)

end BryantBlueprint.SmoothCylindricalModel
