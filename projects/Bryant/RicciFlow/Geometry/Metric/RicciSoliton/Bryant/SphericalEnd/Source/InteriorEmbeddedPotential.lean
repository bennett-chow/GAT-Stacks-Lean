/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEuclideanDensityFloor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorFlatPotential
import RicciFlow.Analysis.Entropy.SlicePerelmanV

/-! # Normalized embedded Perelman potential and its true chart restriction -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal Manifold Topology ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν

/-- Euclidean-coordinate normalized logarithm of the distinguished heat density
at a negative time. Its use as a height is restricted to the regular chart union. -/
def embeddedPotential {s : (P).times} (j : (P).flow.Slice s → Euc 4) (y : Euc 4) : ℝ :=
  -Real.log (embeddedDensity j y) - 2 * Real.log (4 * Real.pi * (-(s:ℝ)))

/-- The Euclidean and chart definitions of the actual kernel potential agree exactly. -/
theorem ZoomAtlas.embeddedPotential_chart (i : A.chartIndex) {s : ℝ} (hs : s < 0)
    (ht : s ∈ interior (A.chart i).lim.times) (j : (P).flow.Slice ⟨s, hs.le⟩ → Euc 4)
    (hj : Isometry j) (x : (A.chart i).lim.Carrier) :
    embeddedPotential j (j ((A.chart i).lim.slice ⟨s, interior_subset ht⟩ x)) =
      A.potential i s x := by
  let φ := (A.chart i).lim
  let ρ := fun y : φ.Carrier => pullFun φ id
    (nonterminalDensity ordConnected_Iic (P).conjugate) (s, y)
  have hρ (y : φ.Carrier) : 0 < ρ y :=
    φ.pullFun_nonterminalDensity_pos (P) ordConnected_Iic ht
  have hval : ρ x = embeddedDensity j (j (φ.slice ⟨s, interior_subset ht⟩ x)) := by
    rw [embeddedDensity_apply hj.injective]
    simp only [ρ, SmoothConvergence.pullFun,
      dite_eq_left (show s ∈ φ.times from interior_subset ht)]
    rfl
  have h := congrFun (perelmanPotential_eq_neg_log (n := φ.dim) (neg_pos.mpr hs) hρ) x
  change embeddedPotential j _ = perelmanPotential φ.dim (-s) ρ x
  rw [h, hval, show φ.dim = 4 from A.chart_dim i ⟨s, interior_subset ht⟩ hs x]
  norm_num [embeddedPotential, φ]

/-- On the entire regular image the embedded potential is smooth at each point. -/
theorem ZoomAtlas.embeddedPotential_smoothAt {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) (y : Euc 4)
    (hy : y ∈ j '' A.interiorChartDomain s) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (embeddedPotential j) y := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hx
  let φ := (A.chart i.val).lim
  let st : φ.times := ⟨s, interior_subset i.2⟩
  let χ := j ∘ φ.slice st
  obtain ⟨hχ, _⟩ := A.chart_pullEuclidean i.val st hs z j hj
  have hf := (A.gradientRicciSoliton i.val i.2 hs).choose
  have h := (hf.contMDiffAt (x := (hχ z).localInverse (χ z))).comp (χ z)
    (hχ z).contMDiffAt_localInverse
  apply h.congr_of_eventuallyEq
  filter_upwards [(hχ z).localInverse_eventuallyEq_right] with w hw
  change χ ((hχ z).localInverse w) = w at hw
  exact (congrArg (embeddedPotential j) hw.symm).trans
    (A.embeddedPotential_chart i.val hs i.2 j hj _)

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
