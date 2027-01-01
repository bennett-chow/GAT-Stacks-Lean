import IndexTheory.Index.IrreducibleQuotientLocus
import IndexTheory.Index.FixedQuotientAtlas
import IndexTheory.Index.PositivePhaseFixedModel
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.IrreducibleQuotientManifold
open Set Topology
open scoped ContDiff Manifold
open RegularFiberQuotientPatch RegularFiberQuotientCompatibility PositivePhaseChartData
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}

/-- The open physical-nonzero part of the original equation-fiber orbit quotient. -/
def openLocus (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _) :
    TopologicalSpace.Opens (UniversalCircleQuotient4.orbitQuotient act) :=
  ⟨IrreducibleQuotientLocus.locus u act,IrreducibleQuotientLocus.isOpen_locus act hc⟩

/-- The analytic input retained by the generic assembly theorem: an actual
phase chart at every original nonzero solution and its same-family index formula. -/
def PointData (f : P × E → F) (g : P × E → Z) (u : E) (η : Z) (k : ℤ) : Prop :=
  ∀ x : equationFiber f g η, u+x.val.2 ≠ 0 →
    Nonempty (Data f g u (u+x.val.2) x.val) ∧
    ((fderiv ℝ g x.val).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u (u+x.val.2)) x.val).ker.subtypeL).toLinearMap.index
        =2*k-1

/-- A chosen quotient chart retains its original center, derivative kernel,
index proof and exact quotient representative contract. -/
structure Witness (act : MulAction Circle (equationFiber f g η)) (k : ℤ)
    (q : IrreducibleQuotientLocus.locus u act) where
  center : equationFiber f g η
  data : Data f g u (u+center.val.2) center.val
  index_eq : ((fderiv ℝ g center.val).comp
    (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u (u+center.val.2)) center.val).ker.subtypeL).toLinearMap.index
      =2*k-1
  chart : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
    (derivative f g u (u+center.val.2) center.val).ker
  spec : Spec data η act chart
  covers : q.val ∈ chart.source

/-- The local analytic producer and exact quotient chart producer supply all
witnesses; no covering or quotient smoothness hypothesis is assumed. -/
theorem nonempty_witness
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (k : ℤ) (hData : PointData f g u η k)
    (q : IrreducibleQuotientLocus.locus u act) : Nonempty (Witness act k q) := by
  obtain ⟨x,hx,hq⟩ := q.property
  obtain ⟨⟨A⟩,hi⟩ := hData x hx
  obtain ⟨e,he⟩ := exists_spec A η x.property.2 hS act hc ha
  refine ⟨⟨x,A,hi,e,he,?_⟩⟩
  rw [he.1]
  exact ⟨x,⟨A.center_mem,A.center_phase.2⟩,hq⟩

namespace Witness
variable {act : MulAction Circle (equationFiber f g η)} {k : ℤ}
  {q : IrreducibleQuotientLocus.locus u act}

/-- The actual quotient chart postcomposed with bounded linear Euclidean coordinates. -/
def fixedChart (w : Witness act k q) :
    OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (EuclideanSpace ℝ (Fin (2*k-1).toNat)) :=
  FixedQuotientAtlas.chart w.chart (PositivePhaseFixedModel.coordinates w.data k w.index_eq)

theorem fixedChart_source (w : Witness act k q) :
    w.fixedChart.source=@Quotient.mk (equationFiber f g η) (@MulAction.orbitRel Circle _ _ act) ''
      {x : equationFiber f g η | x.val ∈ w.data.chart.source ∧
        u+x.val.2 ∈ CirclePhaseSlice.sliceSet (innerSL ℂ (u+w.center.val.2))} := by
  rw [fixedChart,FixedQuotientAtlas.chart_source,w.spec.1]

theorem fixedChart_target (w : Witness act k q) :
    w.fixedChart.target=PositivePhaseFixedModel.domain w.data k w.index_eq η := by
  rw [fixedChart,FixedQuotientAtlas.chart_target,w.spec.2.1]
  rfl

theorem fixedChart_covers (w : Witness act k q) : q.val ∈ w.fixedChart.source := by
  rw [fixedChart,FixedQuotientAtlas.chart_source]
  exact w.covers

theorem fixedChart_source_subset (w : Witness act k q) :
    w.fixedChart.source ⊆ IrreducibleQuotientLocus.locus u act := by
  rw [fixedChart,FixedQuotientAtlas.chart_source]
  exact IrreducibleQuotientLocus.source_subset_locus w.data act w.chart w.spec

variable [IsScalarTower ℝ ℂ E]

/-- Compatibility is proved on the whole actual quotient-chart overlap in the
common finite model, with the original phase transitions supplying smoothness. -/
theorem fixedChart_transition_smooth
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    {r : IrreducibleQuotientLocus.locus u act} (w : Witness act k q) (v : Witness act k r) :
    ContDiffOn ℝ ∞ (w.fixedChart.symm.trans v.fixedChart)
      (w.fixedChart.symm.trans v.fixedChart).source :=
  FixedQuotientAtlas.transition_smooth w.chart v.chart _ _
    (smooth_transition w.data v.data η hS act ha w.chart v.chart w.spec v.spec)
end Witness

/-- A family of original chart witnesses gives a concrete atlas on the inherited open locus. -/
@[instance_reducible] def chartedSpace (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _) (k : ℤ)
    (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q) :
    ChartedSpace (EuclideanSpace ℝ (Fin (2*k-1).toNat)) (openLocus (u := u) act hc) :=
  FixedQuotientAtlas.chartedSpace (U := openLocus (u := u) act hc)
    (fun q => (w q).fixedChart) (fun q => (w q).fixedChart_covers)

variable [IsScalarTower ℝ ℂ E]

/-- Global smoothness on the irreducible locus follows from the constructed
local charts; this is an output, not an assumed quotient manifold structure. -/
theorem isManifold
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (k : ℤ) (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q) :
    @IsManifold ℝ _ (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ _
      (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _
      (𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))) ∞ (openLocus (u := u) act hc) _
      (chartedSpace act hc k w) :=
  FixedQuotientAtlas.isManifold (U := openLocus (u := u) act hc)
    (fun q => (w q).fixedChart) (fun q => (w q).fixedChart_covers)
    (fun p q => Witness.fixedChart_transition_smooth hS ha (w p) (w q))

/-- The complete generic producer: pointwise regular phase Data with one genuine
index formula gives a covering atlas and smooth manifold structure on the entire
physical-nonzero part of the original equation-fiber quotient. -/
theorem exists_manifold
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (hc : @ContinuousSMul Circle (equationFiber f g η) act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (k : ℤ) (hData : PointData f g u η k) :
    ∃ w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q,
      @IsManifold ℝ _ (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ _
        (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _
        (𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))) ∞ (openLocus (u := u) act hc) _
        (chartedSpace act hc k w) := by
  let w := fun q => Classical.choice (nonempty_witness hS act hc ha k hData q)
  exact ⟨w,isManifold hS act hc ha k w⟩
end IndexTheory.Index.IrreducibleQuotientManifold
#lint- only unusedArguments simpNF synTaut
