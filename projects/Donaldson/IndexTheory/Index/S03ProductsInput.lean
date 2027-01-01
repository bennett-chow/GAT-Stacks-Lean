import IndexTheory.Index.S03ProductsWorld
import IndexTheory.Index.SpinorVariationH3JointRealization4
import IndexTheory.Index.SpinorQuadraticCompletedRange4
import Mathlib.Tactic.Linter

/-!
# S03 input N2 (A2e): the dimension-4 Sobolev product estimates Π1–Π3

The named input `TameProductInput`, **not proved here** (frozen target, see
`the project notes`; each of Π1, Π2, Π3 is a separate per-geometry
`Prop`, so each can be proved independently). It states three standard product
estimates on a closed Riemannian 4-manifold, for smooth sections, with Codex's literal Sobolev
norms (`smoothEmbeddingH1/H2/H3` of the defining partition data of each bundle) and the sup
functional `⨆ x, ‖s x‖`. Specialized to the two Codex maps that S03 uses:

* `CliffordH1Bound` (Π1) and `CliffordH2Bound` (Π2): Clifford multiplication by a real 1-form,
  in Codex's
  normalization `VariationCompact4.positiveVariationSmooth g q hm hq β s = (i/2) β · s`
  (`positiveVariationSmooth_apply`). This is the smooth map behind the literal `V(a)ψ`.
  The 1-form carries the cotangent partition data `σ a₀ b₀` (norms of
  `MetricCotangentH1Real.realSmoothH1`, `MetricCotangentH3Real.realSmoothH3`); the spinors carry
  `ρ a b`.
  - Π1: `‖β·s‖_{H1} ≤ c ‖β‖_{H1} (sup|s| + √(sup|s| · ‖s‖_{H2}))`;
  - Π2: `‖β·s‖_{H2} ≤ c ‖β‖_{H3} ‖s‖_{H2}`.
* `PolarizedH3TameBound` (Π3, tame): the SW quadratic polarization
  `QuadraticSmoothSection4.polarized C g q hm hq s t` (positive spinors × positive spinors → C6),
  with the spinor/C6 partition data `ρ a b`:
  `‖q(s,t)‖_{H3} ≤ c ((sup|s| + ‖s‖_{H2}) ‖t‖_{H3} + ‖s‖_{H3} (sup|t| + ‖t‖_{H2}))`.

Instances: the shared S03 product world (`S03ProductsWorld`: scoped `C6`/fibre instances, Borel
measurable structure, everything else by global synthesis).

In each bundle `c` is uniform over all smooth sections; it depends only on the geometry and on
the partition data. `TameProductInput M` quantifies over every geometry exactly as
`FiveInputsHeadline.S03ZeroInput` does; `AllTameProductInput` quantifies over every closed smooth
4-manifold (simple connectivity is not needed).

Mathematical status: all three are standard on a closed 4-manifold (Leibniz rule, Hölder,
`H1 ⊂ L4`, `H2 ⊂ W^{1,4}`, Gagliardo–Nirenberg `‖∇ψ‖²_{L4} ≤ C sup|ψ| ‖ψ‖_{H2}`, and the Moser
tame estimate in `H3`).
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.S03Products
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.VariationWeitzenbock4
open HermitianSectionL2 MetricComplexTwoForm4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)

section Geometry
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
attribute [local instance] worldMeasurableSpace worldBorelSpace

local notation "μg" => riemannianVolumeMeasure I M g

/-- **Π1** for Clifford multiplication by a real 1-form `β` (Codex's
`positiveVariationSmooth g q hm hq β s = (i/2) β · s`), on smooth sections: one constant `c ≥ 0`
with, for every smooth real 1-form `β` and smooth positive spinor `s`,
`‖β·s‖_{H1} ≤ c ‖β‖_{H1} (sup|s| + √(sup|s| · ‖s‖_{H2}))`.
The 1-form norm uses the cotangent partition data `σ a₀ b₀`, the spinor norms use `ρ a b`. -/
def CliffordH1Bound : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
    ‖HermitianSectionH1.smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb (VariationCompact4.positiveVariationSmooth g q hm hq β s)‖ ≤
      c * ‖MetricCotangentH1Real.realSmoothH1 Q σ a₀ b₀ ha₀ hb₀ β‖ *
        ((⨆ x, ‖toSection I μg s x‖) +
          √((⨆ x, ‖toSection I μg s x‖) *
            ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors)
              (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖))

/-- **Π2** for Clifford multiplication by a real 1-form `β`, on smooth sections: one constant
`c ≥ 0` with `‖β·s‖_{H2} ≤ c ‖β‖_{H3} ‖s‖_{H2}` for every smooth real 1-form `β` and smooth
positive spinor `s` (1-form norm with `σ a₀ b₀`, spinor norms with `ρ a b`). -/
def CliffordH2Bound : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
    ‖HermitianSectionH2.smoothEmbeddingH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb (VariationCompact4.positiveVariationSmooth g q hm hq β s)‖ ≤
      c * ‖MetricCotangentH3Real.realSmoothH3 Q σ a₀ b₀ ha₀ hb₀ β‖ *
        ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors)
          (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖

/-- **Π3 (tame)** for the SW quadratic polarization `q(s,t) = polarized C g q hm hq s t`, on
smooth sections: one constant `c ≥ 0` with, for all smooth positive spinors `s`, `t`,
`‖q(s,t)‖_{H3} ≤ c ((sup|s| + ‖s‖_{H2}) ‖t‖_{H3} + ‖s‖_{H3} (sup|t| + ‖t‖_{H2}))`,
all norms with the partition data `ρ a b` (the target is Codex's C6 H3). -/
def PolarizedH3TameBound : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ s t : PositiveSmoothL2 C g,
    ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
        (QuadraticSmoothSection4.polarized C g q hm hq s t)‖ ≤
      c * (((⨆ x, ‖toSection I μg s x‖) +
            ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors)
              (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖) *
          ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors)
              (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖ +
        ‖HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors)
              (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖ *
          ((⨆ x, ‖toSection I μg t x‖) +
            ‖HermitianSectionH2.smoothEmbeddingH2 (F := positiveSpinors)
              (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖))

end Geometry

section Manifold
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]
private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I₄ M := inferInstance

/-- **N2 / A2e, the named input.** On the closed smooth 4-manifold `M`, for every geometry (metric,
spin-c cocycle, matching coframes, spinor partition data `ρ a b`, cotangent coframe cover `Qc`
with its partition data `σ a₀ b₀`, quantified exactly as in `FiveInputsHeadline.S03ZeroInput`),
Π1 and Π2 hold for Clifford multiplication by a real 1-form, and Π3 holds for the SW quadratic
polarization. -/
def TameProductInput : Prop :=
  ∀ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
      (q : ι → ∀ x : M, MetricTangentCoframe g x)
      (hm : MatchesMetricCoframes (C := C) g q)
      (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
        (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
        (C.baseSet i))
      (J : Type) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
      (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt (EuclideanSpace ℝ (Fin 4)) (a j)).source)
      (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
      (κ : Type) (Qc : MetricComplexCotangent.MetricCoframeCover g κ)
      (J₀ : Type) (_ : Fintype J₀) (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
      (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt (EuclideanSpace ℝ (Fin 4)) (a₀ j)).source)
      (hb₀ : ∀ j, tsupport (σ j) ⊆
        (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber (b₀ j)).baseSet),
    CliffordH1Bound C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀ ∧
      CliffordH2Bound C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀ ∧
      PolarizedH3TameBound C g q hm hq ρ a b ha hb

end Manifold

/-- **N2 / A2e on every closed smooth 4-manifold.** -/
def AllTameProductInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ X],
    TameProductInput X

end IndexTheory.Index.S03Products
#lint- only unusedArguments simpNF checkType synTaut
