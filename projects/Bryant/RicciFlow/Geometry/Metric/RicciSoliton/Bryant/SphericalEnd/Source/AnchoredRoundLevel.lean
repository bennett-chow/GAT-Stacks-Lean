/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredRoundBand
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundCoveredSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalLevelSpheres
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticPositiveEnergy

/-! # A whole compact exact transverse sphere on the measured round physical diagonal -/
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
open BryantLaw
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯} (H : SmoothCylindricalModel g f)
attribute [local irreducible] physicalSequence

include A htan hT hε hzero H in
/-- The original dilations converging to the round measured cylinder admit a
single subsequence with compact embedded regular potential levels, diffeomorphic
to a sphere, in the original steady manifold. At the original scales the
induced metrics converge in a single global marking in every spatial order. -/
theorem exists_regular_level_spheres_of_round_diagonal (ho : Tendsto order atTop atTop)
    (hu : u < 0) (hfut : (ofConjugateHeatFlowSupport μ).flow.IsFutureContinuous)
    (hH : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hr : IsRoundShrinkingCylinder (ofConjugateHeatFlowSupport μ)) (α : RoundLink) :
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (ψ : ℕ → PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) I₄ RoundCylinder M ∞)
      (h : ℕ → RoundLink → ℝ)
      (hreg : ∀ n, IsRegularSphericalLevelGraph g f (ψ n) (f (ψ n (α, 0))) (h n)),
      let G := scaleMetric (-4*u) (by linarith) roundLinkMetric
      MetricCInfConvergenceOnCompacts
        (fun n => markedGraphMetric g f (ψ n) (hreg n) (d (σ n)) (hd _)) G G := by
  obtain ⟨E, hE, hen⟩ := H.exists_positive_hamiltonEnergy
  obtain ⟨Z, hZ, hlevels⟩ := exists_physical_level_spheres H.steady hE hen ⟨u,hu⟩ α
  obtain ⟨B⟩ := (R).nonempty_physicalSourceSlabs
  obtain ⟨v⟩ := (ofConjugateHeatFlowSupport μ).nonempty_slice ⟨0, mem_Iic.mpr le_rfl⟩
  obtain ⟨D⟩ := B.nonempty_radiusAtlas hH hfut v
  obtain ⟨htu, e, he, ι, i, hn, hK, hcover⟩ := D.exists_covered_round_slice hr hu
  let K := fun j : ι => D.chart (i j)
  let (j : ι) : Nonempty (K j).lim.Carrier := hn j
  obtain ⟨N, Φ, hf, hi, hm⟩ := exists_steady_round_band A htan hT hε hzero B D.strictMono
    D.setting ho hu htu K hK e he hcover (show -Z < Z by linarith)
  let κ (n : ℕ) := B.index (D.index (n+N))
  have hκ : StrictMono κ :=
    (B.strictMono.comp D.strictMono).comp fun _ _ hn => Nat.add_lt_add_right hn N
  obtain ⟨σ, ψ, h, hσ, hreg, _, hconv⟩ := hlevels (fun n => d (κ n)) (fun n => hd _)
    (hzero.comp hκ.tendsto_atTop) Φ hf hi hm
  exact ⟨κ ∘ σ, hκ.comp hσ, ψ, h, hreg, hconv⟩

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
