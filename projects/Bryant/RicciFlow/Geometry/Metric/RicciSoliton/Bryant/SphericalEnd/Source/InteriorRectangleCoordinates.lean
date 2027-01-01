/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorPotentialGraph
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SelectablePhysicalCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorFiniteCoreMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CompactRectangleTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FiniteMarkedParity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorOmittedImages

/-! # Physical rectangle samples on the measured second-zoom chart cores -/
noncomputable section
open Set Filter Topology MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open Function
open scoped ContDiff Manifold Topology ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

variable (A : E.ZoomAtlas p) {s : ℝ} {hs : s ≤ 0} {q : ℝ≥0}

/-- Splitting the four Euclidean coordinates into transverse and longitudinal
coordinates on the actual second-zoom chart. -/
def ZoomAtlas.CompactCores.splitCoordinate (D : A.CompactCores ⟨s, hs⟩ q)
    (j : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs⟩ → Euc 4)
    (T : Euc 4 ≃L[ℝ] Euc 3 × ℝ) (k : ℕ) :
    (A.chart (D.chartIndex k)).lim.Carrier → Euc 3 × ℝ :=
  T ∘ j ∘ (A.chart (D.chartIndex k)).lim.slice ⟨s, interior_subset (D.interior_time k)⟩

/-- The actual marked union in the longitudinal product coordinates. -/
def ZoomAtlas.CompactCores.splitMarked (D : A.CompactCores ⟨s, hs⟩ q)
    (j : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs⟩ → Euc 4)
    (T : Euc 4 ≃L[ℝ] Euc 3 × ℝ) : Set (Euc 3 × ℝ) :=
  ⋃ k : D.finite, D.splitCoordinate A j T k.val '' D.core k.val

/-- On every compact family of failed limit queries, all three tests hold
for the stages' genuine pulled-back Perelman potentials on the selected cores. -/
theorem ZoomAtlas.CompactCores.eventually_stage_height_tests (D : A.CompactCores ⟨s, hs⟩ q)
    (hs₀ : s < 0) (j : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, hs⟩ → Euc 4)
    (hj : Isometry j) (T : Euc 4 ≃L[ℝ] Euc 3 × ℝ)
    {V : Set (Euc 3 × ℝ × ℝ × ℝ)} (hV : IsCompact V)
    (htest : ∀ k ∈ D.finite, ∀ v ∈ V, ∀ x ∈ D.core k,
      let y := D.splitCoordinate A j T k x
      let f := A.potential (D.chartIndex k) s x
      y.1 = v.1 → (y.2 = v.2.1 → f < v.2.2.2) ∧
        (y.2 = v.2.2.1 → v.2.2.2 < f) ∧ (y.2 ∈ Icc v.2.1 v.2.2.1 → f ≠ v.2.2.2)) :
    ∀ᶠ n in atTop, ∀ k ∈ D.finite, ∀ v ∈ V, ∀ x ∈ D.core k,
      let y := D.splitCoordinate A j T k x
      let f := A.physicalChartPotential (D.chartIndex k) n (s, x)
      y.1 = v.1 → (y.2 = v.2.1 → f ≤ v.2.2.2) ∧
        (y.2 = v.2.2.1 → v.2.2.2 < f) ∧ (y.2 ∈ Icc v.2.1 v.2.2.1 → f ≠ v.2.2.2) := by
  apply (eventually_all_finset D.finite).mpr
  intro k hk
  let K := A.chart (D.chartIndex k)
  let χ := D.splitCoordinate A j T k
  have hχ : Continuous χ := T.continuous.comp (hj.continuous.comp
    (K.lim.isOpenEmbedding_slice_of_leftAccumulation _ (isLeftAccumulationTime_Iic hs)).continuous)
  have hf := (A.gradientRicciSoliton (D.chartIndex k) (D.interior_time k) hs₀).choose
  have hg := A.tendstoUniformlyOn_compact_graph (D.chartIndex k) (D.interior_time k)
    (D.compact k) (fun x => (χ x).1)
  have hF : TendstoUniformlyOn
      (fun n x => A.physicalChartPotential (D.chartIndex k) n (s, x))
      (A.potential (D.chartIndex k) s) atTop (D.core k) := by
    rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
    intro ε hε
    filter_upwards [hg ε hε] with n hn x hx
    exact (le_max_right _ _).trans_lt (hn x hx)
  have h := SphericalEnd.eventually_compact_rectangle_height_tests (D.compact k) hV
    hχ.fst.continuousOn hχ.snd.continuousOn hf.continuous.continuousOn hF
    (fun v hv x hx he => (htest k hk v hv x hx he).1)
    (fun v hv x hx he => (htest k hk v hv x hx he).2.1)
    (fun v hv x hx he => (htest k hk v hv x hx he).2.2)
  filter_upwards [h] with n hn v hv x hx
  dsimp only
  intro he
  exact ⟨fun h => ((hn v hv x hx he).1 h).le, (hn v hv x hx he).2⟩

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
