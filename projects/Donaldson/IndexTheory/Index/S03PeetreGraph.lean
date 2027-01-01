import IndexTheory.Index.S03ProductsClifford
import IndexTheory.Index.S03PeetreAbstract
import IndexTheory.Index.RoughH1TransposeGraph4
import IndexTheory.Index.SpinorReferenceH2Domain4
import IndexTheory.Index.SpinorReferenceH3Domain4
import IndexTheory.Index.RoughH4PositiveFacade4
import Mathlib.Tactic.Linter

/-!
# S03 Peetre steps: the literal Dirac operator, its weak graph, and the Peetre lifts

This file transports into the shared S03 world (kernel-checked by `kexact`):
* **operators and graphs:**
  - `diracFamily p s`: Codex's named H4 Dirac family `RoughH4CompletedOperator4.positiveH4Dirac p s`.
    The map `G` of the literal S03 statement is its restriction to the Coulomb slice, and
    `S03C0.namedDirac (p, s)` is definitionally `diracFamily p s`.
  - `refGraph`: the reference weak graph `plusTransposeGraph` of the unperturbed Dirac operator.
  - `twistedGraph β`: the perturbed weak graph of a completed H3 coefficient `β`.
  - `twistVar β`: its L² variation.
  - `twistedH1Dirac β`: its H1 Dirac operator.
* **facts:**
  - `dirac_reference_graph`: `(ψ, D(p)ψ - V(p)(toH3 ψ))` lies in the reference weak graph, for
    every real H4 coefficient `p` and positive H4 spinor `ψ`. This uses
    `RoughH4CompletedOperator4.positiveH4Dirac_inclusion`,
    `RoughH1TransposeGraph4.mem_positiveTransposeGraph_iff_H1`,
    `RoughH1TransposeGraph4.mem_positiveTransposeGraph_reference` and the L² diagram of the
    literal family `V`.
  - `exists_peetre_H2_lift`, `exists_peetre_H3_lift`: the first-chirality Peetre lifts of
    `Spin4.ReferenceH2Domain4.exists_reference_H2_Peetre_lifts` and
    `Spin4.ReferenceH3Domain4.exists_reference_H3_Peetre_lifts`.
-/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace IndexTheory.Index.S03Products
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.VariationWeitzenbock4
open HermitianSectionL2 MetricComplexTwoForm4 IndexTheory.Index.S03Peetre
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
set_option hygiene false
local notation "X4" => ↥(MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
local notation "X3" => ↥(MetricCotangentH3Real.realH3Subspace Q σ a₀ b₀ ha₀ hb₀)
local notation "Lp" => PositiveL2Space C g
local notation "Ln" => NegativeL2Space C g
local notation "P1" => HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "P2" => HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "P3" => HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "P4" => HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "N1" => HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "N2" => HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "N3" => HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "i1p" => HermitianSectionH1.inclusion (F := positiveSpinors)
  (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "i1n" => HermitianSectionH1.inclusion (F := negativeSpinors)
  (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "i2p" => HermitianSectionH2.inclusion (F := positiveSpinors)
  (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "i2n" => HermitianSectionH2.inclusion (F := negativeSpinors)
  (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "i3p" => HermitianSectionH3.inclusion (F := positiveSpinors)
  (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "i3n" => HermitianSectionH3.inclusion (F := negativeSpinors)
  (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "i4p" => HermitianSectionH4.inclusion (F := positiveSpinors)
  (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "t1p4" => HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "t3p" => HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "rT3" => MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀
set_option hygiene true

section Defs
variable {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
  [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
  [iSC : SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [iJ : Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [iJ₀ : Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
attribute [local instance] worldMeasurableSpace worldBorelSpace

/-- **Codex's named H4 Dirac family** `(p, ψ) ↦ D(p)ψ = D₀ψ + V(p)(toH3 ψ)`
(`RoughH4CompletedOperator4.positiveH4Dirac`), transported. `S03C0.namedDirac (p, ψ)` and the
literal `G x` (at `p = 0 + e⁻¹ x.1`, `ψ = 0 + x.2`) are definitionally this map. -/
def diracFamily : X4 → P4 → N3 := by
  kexact fun p s => RoughH4CompletedOperator4.positiveH4Dirac Q σ a₀ b₀ ha₀ hb₀ q hm hq
    ρ a b ha hb p s

/-- The reference weak graph of the unperturbed Dirac operator (Codex's `plusTransposeGraph` at
`geometricForms`), as a relation. -/
def refGraph : Lp → Ln → Prop := by
  kexact fun u f => (u, f) ∈ WeakDirac4.plusTransposeGraph (BundleDiracComposition4.geometricForms
    g q hm hq) g q hm (BundleDiracComposition4.geometricForms_regularity g q hm hq)

/-- The perturbed weak graph of a completed real H3 coefficient (Codex's
`RoughH1TransposeGraph4.positiveTransposeGraph`), as a relation. -/
def twistedGraph : X3 → Lp → Ln → Prop := by
  kexact fun β u f => (u, f) ∈ RoughH1TransposeGraph4.positiveTransposeGraph Q σ a₀ b₀ ha₀ hb₀
    q hm hq β

/-- The L² variation of a completed real H3 coefficient (`SpinorVariationH3Bound4.positiveVariationH3`). -/
def twistVar : X3 → Lp → Ln := by
  kexact fun β u => SpinorVariationH3Bound4.positiveVariationH3 Q σ a₀ b₀ ha₀ hb₀ q hm hq β u

/-- The H1 Dirac operator of a completed real H3 coefficient (`RoughH1DiracFamily4.positiveH1Dirac`). -/
def twistedH1Dirac : X3 → P1 → Ln := by
  kexact fun β v => RoughH1DiracFamily4.positiveH1Dirac Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β v

end Defs

section Facts
attribute [local instance] worldMeasurableSpace worldBorelSpace

/-- The L² image of `D(p)ψ` is the H1 Dirac operator of `toH3 p` at `toH1 ψ`. -/
theorem diracFamily_inclusion {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [iJ : Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
    {J₀ : Type*} [iJ₀ : Fintype J₀]
    (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet) : ∀ (p : X4) (s : P4),
    i3n (diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s) = twistedH1Dirac C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ (rT3 p) (t1p4 s) := by
  kclose fun p s => RoughH4CompletedOperator4.positiveH4Dirac_inclusion Q σ a₀ b₀ ha₀ hb₀ q hm hq
    ρ a b ha hb p s

/-- The perturbed weak graph is the graph of the H1 Dirac operator. -/
theorem twistedGraph_iff_H1 {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [iJ : Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
    {J₀ : Type*} [iJ₀ : Fintype J₀]
    (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet) : ∀ (β : X3) (u : Lp) (f : Ln),
    twistedGraph C g q hm hq Q σ a₀ b₀ ha₀ hb₀ β u f ↔ ∃ v : P1, i1p v = u ∧ twistedH1Dirac C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β v = f := by
  kclose fun β u f => RoughH1TransposeGraph4.mem_positiveTransposeGraph_iff_H1 Q σ a₀ b₀ ha₀ hb₀
    q hm hq ρ a b ha hb β u f

/-- The perturbed weak graph is the reference graph shifted by the L² variation. -/
theorem twistedGraph_iff_reference {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
    {J₀ : Type*} [iJ₀ : Fintype J₀]
    (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet) : ∀ (β : X3) (u : Lp) (f : Ln),
    twistedGraph C g q hm hq Q σ a₀ b₀ ha₀ hb₀ β u f ↔ refGraph C g q hm hq u (f - twistVar C g q hm hq Q σ a₀ b₀ ha₀ hb₀ β u) := by
  kclose fun β u f => RoughH1TransposeGraph4.mem_positiveTransposeGraph_reference Q σ a₀ b₀ ha₀ hb₀
    q hm hq β u f

/-- The L² diagram of the literal family `V`: `V(x)y` in L² is the L² variation of `toH3 x` at `y`. -/
theorem cliffordFamily_inclusion {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [iJ : Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
    {J₀ : Type*} [iJ₀ : Fintype J₀]
    (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet) : ∀ (x : X4) (y : P3),
    i3n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ x y) = twistVar C g q hm hq Q σ a₀ b₀ ha₀ hb₀ (rT3 x) (i3p y) := by
  kclose fun x y => (chooseFamily_spec
    (VariationJointCompletion4.exists_positiveH3_family Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb)).2.2
      x y

/-- **The reference weak graph contains `(ψ, D(p)ψ - V(p)(toH3 ψ))`** for every completed real H4
coefficient `p` and positive H4 spinor `ψ`. -/
theorem dirac_reference_graph {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [iJ : Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
    {J₀ : Type*} [iJ₀ : Fintype J₀]
    (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet) : ∀ (p : X4) (s : P4),
    refGraph C g q hm hq (i4p s) (i3n (diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s) - i3n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s))) := by
  intro p s
  have hu : i1p (t1p4 s) = i4p s := by kclose Eq.refl (i4p s)
  have hw : twistVar C g q hm hq Q σ a₀ b₀ ha₀ hb₀ (rT3 p) (i4p s) = i3n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s)) := by
    kclose (cliffordFamily_inclusion C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s)).symm
  exact graph_combine (twistedGraph C g q hm hq Q σ a₀ b₀ ha₀ hb₀) (refGraph C g q hm hq) (twistVar C g q hm hq Q σ a₀ b₀ ha₀ hb₀) (twistedH1Dirac C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀) (⇑i1p)
    (twistedGraph_iff_reference C g q hm hq Q σ a₀ b₀ ha₀ hb₀) (twistedGraph_iff_H1 C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀) (rT3 p) (t1p4 s) (i4p s) _ _ hu
    (diracFamily_inclusion C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s) hw

/-- **The H2 Peetre lift** (first chirality of
`Spin4.ReferenceH2Domain4.exists_reference_H2_Peetre_lifts`): one `K ≥ 0` such that every
`(u, f)` in the reference weak graph with `f` the L² image of an H1 section lifts to an H2 section
`v` with `‖v‖_{H2} ≤ K (‖f‖_{H1} + ‖u‖_{L2})`. -/
theorem exists_peetre_H2_lift {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [iJ : Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Lp) (f : N1),
    refGraph C g q hm hq u (i1n f) → ∃ v : P2, i2p v = u ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  have h := ReferenceH2Domain4.exists_reference_H2_Peetre_lifts g q hm hq ρ a b ha hb
  obtain ⟨K, hK, hp, -⟩ := h
  refine ⟨K, hK, ?_⟩
  kclose fun u f hf => (hp u f hf).exists.imp fun v hv => And.intro hv.1 hv.2.2

/-- **The H3 Peetre lift** (first chirality of
`Spin4.ReferenceH3Domain4.exists_reference_H3_Peetre_lifts`). -/
theorem exists_peetre_H3_lift {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [iM : TopologicalSpace M] [iCM : ChartedSpace H M] [iMf : IsManifold I ∞ M]
    [iB : I.Boundaryless] [iBM : BoundarylessManifold I M] [iT2 : T2Space M] [iCp : CompactSpace M]
    [iSC : SigmaCompactSpace M]
    {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    {J : Type*} [iJ : Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Lp) (f : N2),
    refGraph C g q hm hq u (i2n f) → ∃ v : P3, i3p v = u ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  have h := ReferenceH3Domain4.exists_reference_H3_Peetre_lifts g q hm hq ρ a b ha hb
  obtain ⟨K, hK, hp, -⟩ := h
  refine ⟨K, hK, ?_⟩
  kclose fun u f hf => (hp u f hf).exists.imp fun v hv => And.intro hv.1 hv.2.2

end Facts
end IndexTheory.Index.S03Products
#lint- only unusedArguments simpNF checkType synTaut
