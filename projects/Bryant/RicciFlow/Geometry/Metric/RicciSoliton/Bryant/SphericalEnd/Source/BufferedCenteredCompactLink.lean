/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicHeatCenterStage
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedParabolic
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalPhysicalFlows

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageClosedBallJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageSteadyBallCapture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicStageComparison

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CenteredCompactLink
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageSteadyBallJets
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingComposition
import DifferentialGeometry.Topology.Embedding.Diffeomorph

/-! # Exact compact spherical sections and parabolic bounds on a full nearby tangent row -/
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
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (htan : P.IsTangentFlowAlong b q Q d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))


variable [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯} (H : SmoothCylindricalModel g f)

open BryantLaw
local notation "I₃" => 𝓡 3
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- A fixed nearby tangent row has actual smooth exact sections of the unscaled
potential in one global marking. Their length-dilated metrics converge smoothly on
all of the compact three-sphere. A fixed positive spatial and time neighborhood of
every marked section has uniform ambient curvature bounds at every derivative order. -/
structure BufferedCompactLevelLimit (H : SmoothCylindricalModel g f)
    (x : ℕ → M) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (α : RoundLink) where
  index : ℕ → ℕ
  increasing : StrictMono index
  map : ℕ → RoundLink → M
  embedding n : IsSmoothEmbedding I₃ I₄ ∞ (map n)
  marked n : map n α = x (index n)
  level n β : f (map n β) = f (x (index n))
  regular n β : gradFun g f (map n β) ≠ 0
  limitMetric : SmoothRiemannianMetric I₃ RoundLink
  convergence : MetricCInfConvergenceOnCompacts
    (fun n => (scaleMetric ((d (index n))^2) (sq_pos_of_pos (hd _)) g).pullbackOfImmersion (map n)
      (embedding n).isImmersion.contMDiff ((embedding n).isImmersion.mfderiv_injective (by simp)))
    limitMetric limitMetric
  curvature :
    letI := H.connected
    let G := canonicalMetricFamily g (-f) 0 H.complete H.steady
    ∃ δ > (0 : ℝ), ∃ C : ℕ → ℝ, ∀ j, ∀ᶠ n in atTop,
      let k := index n
      ∀ β, ∀ y ∈ riemannianClosedBallOf (scaleMetric (d k^2) (sq_pos_of_pos (hd k)) g) (map n β) 1,
      ∀ t : ℝ, |t| ≤ δ → curvDerivNorm j (scaleMetric (d k^2) (sq_pos_of_pos (hd k))
        (G (t/d k^2))) y ≤ C j

include htan hT hε hzero in
/-- A radius depending only on the fixed compact reference suffices in the
closed-stage test. The construction preserves both the physical curvature clocks
and the marks, with the original length scale at every index. -/
theorem buffered_compact_level_of_ball_radius (L : SmoothRiemannianMetric I₃ RoundLink)
    (α : RoundLink) {a : ℝ} (ha : 0 < a) (hu : u < 0) (ho : Tendsto order atTop atTop)
    (K : ℕ → Set M) (htr : ∀ n, (A n).TracksPhysicalCurvature H hdom (K n))
    (hr : ∀ᶠ n in atTop, (A n).HasBallCurvatureRadius hdom
      (2 * ((centeredCompactLinkRadius g f L α + 1) + 1)) a)
    (p : ℕ) (δ : ℝ) (hlevels : ∀ᶠ n in atTop, HasCenteredLevelAtScale
      (g := g) (f := f) (x₀ n) α (d n) (hd n) L p δ) :
    Nonempty (BufferedCompactLevelLimit H x₀ (fun n => (d n : ℝ)) hd α) := by
  let := H.connected
  let D := centeredCompactLinkRadius g f L α
  have hD : 0 < D := centeredCompactLinkRadius_pos L α
  have hh := (exists_centered_compact_link_radius (g := g) (f := f) L α).choose_spec.2
  obtain ⟨δ₀, hδ₀, C, hC⟩ := steady_jets_of_ball_radius A htan hT hε hzero H ha
    (by positivity : 0 ≤ D+1) hu ho K htr hr
  let d₀ n := (d n : ℝ)
  let g₀ n := scaleMetric (d₀ n^2) (sq_pos_of_pos (hd n)) g
  have hcurv (j : ℕ) : ∃ B : ℝ, ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (g₀ n) (x₀ n) D, curvDerivNorm j (g₀ n) y ≤ B := by
    refine ⟨C j, (hC j).mono fun n hn y hy => ?_⟩
    have hz := hn y (hy.trans (ENNReal.ofReal_le_ofReal (by linarith : D ≤ D+1))) 0
      (by simpa using hδ₀.le)
    simpa only [zero_div,canonicalMetricFamily_zero] using hz
  obtain ⟨σ, hσ, Ψ, h, hreg, hfix, hball, Q, Φ, hbase, hconv⟩ :=
    hh H x₀ d₀ hd hzero p δ hlevels hcurv
  let raw n := fun β : RoundLink => Ψ n (β,h n β)
  let F n := raw n ∘ Φ n
  have hemb (n : ℕ) : IsSmoothEmbedding I₃ I₄ ∞ (F n) :=
    (hreg n).2.2.1.comp (Φ n).isSmoothEmbedding (by simp)
  refine ⟨⟨σ, hσ, F, hemb, fun n => ?_, fun n β => ?_, fun n β => ?_, Q, ?_, ?_⟩⟩
  · change Ψ n (Φ n α, h n (Φ n α)) = _
    rw [hbase, hfix]
  · exact (hreg n).2.2.2.1 (Φ n β)
  · exact (hreg n).2.2.2.2.1 (Φ n β)
  · convert hconv using 1
    funext n
    apply SmoothRiemannianMetric.ext_inner
    intro β X Y
    simp only [SmoothRiemannianMetric.pullbackOfImmersion_inner,
      Diffeomorph.pullbackMetricCross_inner, markedGraphMetric]
    have hs := (hreg n).2.2.1.isImmersion.contMDiff
    simp only [F,mfderiv_comp _ (hs.mdifferentiableAt (by simp))
      ((Φ n).contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,raw]
    rfl
  · dsimp only
    refine ⟨δ₀, hδ₀, C, fun j => (hσ.tendsto_atTop.eventually (hC j)).mono ?_⟩
    intro n hn β y hy
    apply hn
    have hc := hball n (Φ n β)
    change riemannianEDistOf (g₀ (σ n)) (x₀ (σ n)) (F n β) ≤ ENNReal.ofReal D at hc
    change riemannianEDistOf (g₀ (σ n)) (F n β) y ≤ ENNReal.ofReal 1 at hy
    apply (riemannianEDistOf_triangle (g₀ (σ n)) (x₀ (σ n)) (F n β) y).trans
    simpa only [ENNReal.ofReal_add hD.le zero_le_one] using add_le_add hc hy

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
