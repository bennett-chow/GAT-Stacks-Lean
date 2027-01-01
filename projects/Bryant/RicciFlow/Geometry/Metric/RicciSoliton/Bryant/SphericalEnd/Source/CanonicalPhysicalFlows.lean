/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledPhysicalRows

/-! # Canonical smooth Ricci metric flows on the increasing physical windows

The closed metric and its positive fundamental kernel determine the actual
metric flow entering Bamler III. Its greatest-time conjugate flow is based
at the projected second pole of the nested tangent sequence.
-/

noncomputable section
open Set Filter MeasureTheory Bamler Bamler.SmoothFlow Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- Increasing open-left original-source windows, including their terminal time. -/
abbrev physicalWindow (j : ℕ) : Set ℝ := Ioc (-((j : ℝ)+1)) 0

/-- The analytic witnesses produced from the single measured tangent
sequence on the cofinal increasing windows. -/
structure PhysicalSourceSlabs (R : PhysicalTangentSequence S Q) where
  Y : ℝ
  index : ℕ → ℕ
  strictMono : StrictMono index
  ricci : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn (R.physicalMetricFamily (index j))
    (physicalWindow j)
  initial : ℕ → Ico 0 S.endTime
  initial_pos : ∀ j, 0 < (initial j : ℝ)
  initial_formula : ∀ j, (initial j : ℝ) = (R.physicalPoleTime (index j) : ℝ) -
    ((j : ℝ)+1) / R.metricDilation (index j)
  kernel : ℕ → KernelFunction S.Space
  fundamental : ∀ j, IsEvolvingHeatKernel S.solution.family.metric (initial j)
    (R.physicalPoleTime (index j)) (kernel j)
  rescaled : ∀ j, IsEvolvingHeatKernelOn (R.physicalMetricFamily (index j)) (physicalWindow j)
    (rescaledKernel (Module.finrank ℝ (Euc 4)) (kernel j) (R.metricDilation (index j))
      (R.physicalPoleTime (index j)))
  entropy : ∀ j : ℕ, ∀ τ ∈ Ioc (0 : ℝ) ((j : ℝ)+1),
    -Y ≤ pointedNashEntropy (R.physicalMetricFamily (index j))
      (rescaledKernel (Module.finrank ℝ (Euc 4)) (kernel j) (R.metricDilation (index j))
        (R.physicalPoleTime (index j))) (-τ) 0
      ((S.coords (R.physicalPoleTime (index j))).symm (R.physicalPole (index j)))

/-- Physical regularity, kernel positivity, and the uniform Nash estimate on
all source intervals are supplied by the original closed flow. -/
theorem PhysicalTangentSequence.nonempty_physicalSourceSlabs (R : PhysicalTangentSequence S Q) :
    Nonempty (PhysicalSourceSlabs R) := by
  obtain ⟨Y,k,hk,h⟩ := R.exists_growing_physical_kernel_slabs
  dsimp only at h
  choose hr a ha hform K hK hKr hN using h
  exact ⟨⟨Y,k,hk,hr,a,ha,hform,K,hK,hKr,hN⟩⟩

namespace PhysicalSourceSlabs
variable {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

abbrev normalizedKernel (j : ℕ) : KernelFunction S.Space :=
  rescaledKernel (Module.finrank ℝ (Euc 4)) (B.kernel j) (R.metricDilation (B.index j))
    (R.physicalPoleTime (B.index j))

/-- The canonical full metric flow of the rescaled smooth Ricci flow. -/
def flow (j : ℕ) : MetricFlow.{u} (physicalWindow j) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  exact metricFlowOfRicciFlowOn ordConnected_Ioc (B.ricci j) (B.rescaled j)

/-- Full distance of the normalized tensor in every original source slice. -/
theorem flow_edist (j : ℕ) (v : physicalWindow j) (x y : S.Space) :
    edist (α := (B.flow j).Slice v) x y = riemannianEDistOf (R.physicalMetricFamily (B.index j) v)
      x y := rfl

/-- Original normalized transition row at every pair of source times. -/
theorem flow_kernel (j : ℕ) {v w : physicalWindow j} (h : v ≤ w) (x : S.Space) :
    (B.flow j).kernel v w h x =
      conjugateKernelMeasure (R.physicalMetricFamily (B.index j)) (B.normalizedKernel j) w x v := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  exact metricFlowOfRicciFlowOn_kernel ordConnected_Ioc (B.ricci j) (B.rescaled j) h x

theorem greatest (j : ℕ) : IsGreatest (physicalWindow j) 0 :=
  ⟨⟨neg_lt_zero.mpr (by positivity), le_rfl⟩, fun _ ht => ht.2⟩

/-- The genuine second-pole heat flow, including its terminal Dirac measure. -/
def measures (j : ℕ) : (B.flow j).ConjugateHeatFlow :=
  (B.flow j).conjugateHeatKernelOfGreatest (greatest j)
    ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j)))

theorem initial_le_physicalSliceTime (j : ℕ) (t : (R.approximant (B.index j)).times)
    (ht : (t : ℝ) ∈ physicalWindow j) : B.initial j ≤ R.physicalSliceTime (B.index j) t := by
  change (B.initial j : ℝ) ≤ _
  rw [B.initial_formula, R.coe_physicalSliceTime, sub_eq_add_neg, ← neg_div]
  exact add_le_add_right (div_le_div_of_nonneg_right ht.1.le (R.metricDilation_pos _).le) _

/-- Actual canonical slice isometry on the retained shared times. -/
def sliceIsometry (j : ℕ) (v : (R.approximant (B.index j)).times)
    (hv : (v : ℝ) ∈ physicalWindow j) :
    (R.approximant (B.index j)).flow.Slice v ≃ᵢ (B.flow j).Slice ⟨v,hv⟩ := by
  let f : (R.approximant (B.index j)).flow.Slice v → (B.flow j).Slice ⟨v,hv⟩ :=
    R.physicalCoordinate (B.index j) v
  have hi : Isometry f := fun x y => (R.edist_eq_physicalMetricFamily (B.index j) v x y).symm
  exact ⟨Equiv.ofBijective f ⟨hi.injective,R.surjective_physicalCoordinate (B.index j) v⟩,hi⟩

/-- The same isometries intertwine all backward kernels. -/
theorem map_sliceIsometry_kernel (j : ℕ) {v w : (R.approximant (B.index j)).times}
    (hv : (v : ℝ) ∈ physicalWindow j) (hw : (w : ℝ) ∈ physicalWindow j) (h : v ≤ w)
    (x : (R.approximant (B.index j)).flow.Slice w) :
    ((R.approximant (B.index j)).flow.kernel v w h x).map (B.sliceIsometry j v hv) =
      (B.flow j).kernel ⟨v,hv⟩ ⟨w,hw⟩ h (B.sliceIsometry j w hw x) := by
  exact (R.map_kernel_rescaled_kernel (B.index j) h x (B.initial j) (B.fundamental j)
    (B.initial_le_physicalSliceTime j v hv)).trans
      (B.flow_kernel j (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) h (R.physicalCoordinate (B.index j) w x)).symm

/-- The isometries identify the distinguished measures with the genuine
greatest-time heat kernels of the full canonical source. -/
theorem map_sliceIsometry_probability (j : ℕ) (v : (R.approximant (B.index j)).times)
    (hv : (v : ℝ) ∈ physicalWindow j) :
    ((R.approximant (B.index j)).conjugate.probability v).toMeasure.map (B.sliceIsometry j v hv) =
      ((B.measures j).probability ⟨v,hv⟩).toMeasure := by
  let p : (B.flow j).Slice ⟨0,(greatest j).1⟩ :=
    (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  have h := (B.flow j).conjugateHeatKernelOfGreatest_probability (greatest j) p ⟨v,hv⟩
  exact (R.map_probability_rescaled_kernel (B.index j) v (B.initial j) (B.fundamental j)
    (B.initial_le_physicalSliceTime j v hv)).trans ((h.trans
      (B.flow_kernel j (v := ⟨v,hv⟩) (w := ⟨0,(greatest j).1⟩) hv.2 p)).symm)

end PhysicalSourceSlabs
end BryantBlueprint
