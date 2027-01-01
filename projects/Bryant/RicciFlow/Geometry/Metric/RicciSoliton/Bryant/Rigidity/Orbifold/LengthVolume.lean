/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Metric
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

/-! # The length distance and Riemannian volume in uniformizing charts

The orbifold distance is the infimum of lengths of finite chains of chart paths.
Using the infimum of smooth path lengths inside each ball gives the same chain
definition, with no path-lifting choices. Volume on the image of a chart is the
pushforward of its Riemannian volume divided by the order of its acting group. -/

set_option autoImplicit false
noncomputable section

open Bundle Set Filter Manifold BryantBlueprint MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The infimum of Riemannian path lengths in one uniformizing ball. -/
def RiemannianMetric.chartEDist (g : RiemannianMetric A) (p : X)
    (u v : (A.chart p).Domain) : ℝ≥0∞ :=
  let _ : RiemannianBundle (TangentSpace model : (A.chart p).Domain → Type _) :=
    ⟨(g.lift p).toContinuousRiemannianMetric.toRiemannianMetric⟩
  riemannianEDist model u v

/-- Costs of finite chains between underlying points. A lift is chosen independently
on each segment, and equality of the projected junctions is part of the indices. -/
inductive RiemannianMetric.ChainCost (g : RiemannianMetric A) : X → X → ℝ≥0∞ → Prop
  | refl (p : X) : ChainCost g p p 0
  | prepend (p : X) (u v : (A.chart p).Domain) {q : X} {L : ℝ≥0∞}
      (tail : ChainCost g ((A.chart p).project v) q L) :
      ChainCost g ((A.chart p).project u) q (g.chartEDist p u v + L)

def RiemannianMetric.lengthEDist (g : RiemannianMetric A) (x y : X) : ℝ≥0∞ :=
  sInf {L | g.ChainCost x y L}

theorem RiemannianMetric.lengthEDist_self (g : RiemannianMetric A) (x : X) :
    g.lengthEDist x x = 0 :=
  le_antisymm (sInf_le (RiemannianMetric.ChainCost.refl (g := g) x)) bot_le

theorem RiemannianMetric.lengthEDist_le_chartEDist (g : RiemannianMetric A) (p : X)
    (u v : (A.chart p).Domain) :
    g.lengthEDist ((A.chart p).project u) ((A.chart p).project v) ≤ g.chartEDist p u v := by
  apply sInf_le
  change g.ChainCost ((A.chart p).project u) ((A.chart p).project v) (g.chartEDist p u v)
  simpa only [add_zero] using RiemannianMetric.ChainCost.prepend (g := g) p u v
    (RiemannianMetric.ChainCost.refl ((A.chart p).project v))

instance Chart.domainSigmaCompact (c : Chart X) : SigmaCompactSpace c.Domain := by
  let _ : LocallyCompactSpace c.Domain := ChartedSpace.locallyCompactSpace V c.Domain
  infer_instance

/-- The measure used to integrate scalar curvature divides chart measures by the actual
order of the local group. The ambient space uses its Borel sigma-algebra. -/
def RiemannianMetric.HasVolume (g : RiemannianMetric A) (μ : @Measure X (borel X)) : Prop :=
  ∀ p (s : Set X), @MeasurableSet X (borel X) s → s ⊆ range (A.chart p).project →
    μ s = riemannianVolumeMeasure model (A.chart p).Domain (g.lift p)
      ((A.chart p).project ⁻¹' s) / Nat.card (A.chart p).group

/-- Finiteness of the isolated singularities follows from regularity outside a compact core. -/
theorem Atlas.finite_singular_of_compact_core (A : Atlas X) (K : Set X)
    (hK : IsCompact K) (hreg : ∀ x ∉ K, A.Regular x) : {x | ¬A.Regular x}.Finite := by
  let S := {x | ¬A.Regular x}
  have hclosed : IsClosed S := A.isOpen_regular.isClosed_compl
  have hcomp : IsCompact S := hK.of_isClosed_subset hclosed (fun x hx => by
    by_contra h
    exact hx (hreg x h))
  exact hcomp.finite A.isDiscrete_singular

end BryantOrbifold
