import IndexTheory.Index.S03ProductsInput
import IndexTheory.Index.S03ProductsAbstract
import IndexTheory.Index.S03ProductsKernel
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linter

/-!
# S03 products: Π1 and Π2 on Codex's completed objects (Clifford multiplication)

The literal S03 Dirac operator is `D(a)ψ = D₀ψ + V(a)(toH3 ψ)`
(`RoughH4CompletedOperator4.positiveH4Dirac`), where `V` is the unique bounded family
`realH4 →L[ℝ] (H3⁺ →L[ℂ] H3⁻)` of `VariationJointCompletion4.exists_positiveH3_family`.
On smooth data `V` is Clifford multiplication `(i/2) β · s`. This file
* **transports `V` into the shared S03 world** as `cliffordFamily` (kernel-checked, `kexact`);
* **identifies it on smooth data:**
  - `cliffordFamily_smooth`: `V(β)s = (i/2) β · s` on smooth `β`, `s`;
  - `continuous_cliffordFamily`: joint continuity;
* **transfers Π1 and Π2 by density** (the `ResidualBoundDenseExtension` pattern) to every
  completed coefficient `x : realH4` and every completed spinor `y : H3⁺`:
  - `exists_completed_H1_product_bound`:
    `‖V(x)y‖_{H1} ≤ c ‖x‖_{H1} (sup y + √(sup y · ‖y‖_{H2}))`, from `CliffordH1Bound`;
  - `exists_completed_H2_product_bound`: `‖V(x)y‖_{H2} ≤ c ‖x‖_{H3} ‖y‖_{H2}`, from
    `CliffordH2Bound`.

Conventions:
- `‖x‖_{Hk} = ‖MetricCotangentH4Real.realToHk x‖` (Codex's literal projections);
- `sup y = S03Sup.supH3 y`.

For an H4 spinor `ψ`, apply both bounds at `y = toH3 ψ`; there `supH3 (toH3 ψ) = supH4 ψ` by
definition (`S03Sup.supH4_def`).

**Implementation.**
- Theorems carry their geometry as explicit binders rather than section variables. Lean's
  unused-section-variable scan of the kernel-built proof terms is otherwise very slow.
- Proofs that combine differently elaborated Codex carriers are closed by `kclose`
  (`S03ProductsKernel`); the kernel checks them.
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
open HermitianSectionL2 MetricComplexTwoForm4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
set_option hygiene false
local notation "X4" => ↥(MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
local notation "X1" => ↥(MetricCotangentH1Real.realH1Subspace Q σ a₀ b₀ ha₀ hb₀)
local notation "X3" => ↥(MetricCotangentH3Real.realH3Subspace Q σ a₀ b₀ ha₀ hb₀)
local notation "P2" => HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "P3" => HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "N1" => HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "N2" => HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "N3" => HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "e3p" => HermitianSectionH3.smoothEmbeddingH3 (F := positiveSpinors)
  (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "e3n" => HermitianSectionH3.smoothEmbeddingH3 (F := negativeSpinors)
  (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "t1n" => HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "t2n" => HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "t2p" => HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "rS4" => MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀
local notation "fam" => chooseFamily
  (VariationJointCompletion4.exists_positiveH3_family Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb)
set_option hygiene true

section Family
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

/-- **The literal coefficient family `V` of S03** (`V(a)ψ` in `D(a)ψ = D₀ψ + V(a)(toH3 ψ)`),
transported into the shared S03 world. -/
def cliffordFamily : X4 → P3 → N3 := by
  kexact fun x y => fam x y

end Family

section Bounds
attribute [local instance] worldMeasurableSpace worldBorelSpace

/-- **Identification on smooth data:** `V(β)s = (i/2) β · s` (Codex's
`positiveVariationSmooth`), for every smooth real 1-form `β` and smooth positive spinor `s`. -/
theorem cliffordFamily_smooth {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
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
    (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :
    cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ (rS4 β) (e3p s) =
      e3n (VariationCompact4.positiveVariationSmooth g q hm hq β s) := by
  kclose kapp% Eq.trans [(chooseFamily_spec
    (VariationJointCompletion4.exists_positiveH3_family Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb)).1
      β s,
    VariationSmoothBilinear4.positiveH3SmoothProduct_apply g q hm hq ρ a b ha hb β s]

/-- Joint continuity of the literal family. -/
theorem continuous_cliffordFamily {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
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
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet) :
    Continuous fun p : X4 × P3 => cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p.1 p.2 := by
  kclose kapp% Continuous.clm_apply [kapp% Continuous.comp [kapp% ContinuousLinearMap.continuous
    [fam], @continuous_fst X4 P3 _ _], @continuous_snd X4 P3 _ _]

/-- **Π1 on completed objects.** For every completed coefficient `x` and completed H3 spinor `y`,
`‖V(x)y‖_{H1} ≤ c ‖x‖_{H1} (sup y + √(sup y · ‖y‖_{H2}))`. -/
theorem exists_completed_H1_product_bound {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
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
    (hP : CliffordH1Bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : X4) (y : P3),
      ‖t1n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ x y)‖ ≤
        c * ‖MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀ x‖ *
          (S03Sup.supH3 I g ρ a b ha hb y +
            √(S03Sup.supH3 I g ρ a b ha hb y * ‖t2p y‖)) := by
  obtain ⟨c, hc, hs⟩ := hP
  have hsm : ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      ‖t1n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ (rS4 β) (e3p s))‖ ≤
        c * ‖MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀ (rS4 β)‖ *
          (S03Sup.supH3 I g ρ a b ha hb (e3p s) +
            √(S03Sup.supH3 I g ρ a b ha hb (e3p s) * ‖t2p (e3p s)‖)) := by
    intro β s
    kclose kapp% le_of_eqs [kapp% congrArg [fun z : N3 => ‖t1n z‖,
        cliffordFamily_smooth C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β s],
      kapp% congrArg [fun S : ℝ => c * ‖MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀ (rS4 β)‖ *
          (S + √(S * ‖t2p (e3p s)‖)), S03Sup.supH3_smoothEmbedding I g ρ a b ha hb s],
      hs β s]
  have he : DenseRange (rS4) := by
    kclose MetricCotangentH4Real.denseRange_realSmoothH4 Q σ a₀ b₀ ha₀ hb₀
  have hn : Continuous fun x : X4 => ‖MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀ x‖ := by
    kclose kapp% Continuous.comp [@continuous_norm X1 _,
      kapp% ContinuousLinearMap.continuous [MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀]]
  have hL : Continuous fun p : X4 × P3 => ‖t1n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p.1 p.2)‖ := by
    kclose kapp% Continuous.comp [@continuous_norm N1 _, kapp% Continuous.comp
      [kapp% ContinuousLinearMap.continuous [t1n], continuous_cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀]]
  have hsup : Continuous fun p : X4 × P3 => S03Sup.supH3 I g ρ a b ha hb p.2 := by
    kclose kapp% Continuous.comp [S03Sup.continuous_supH3 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb, @continuous_snd X4 P3 _ _]
  have h2 : Continuous fun p : X4 × P3 => ‖t2p p.2‖ := by
    kclose kapp% Continuous.comp [@continuous_norm P2 _, kapp% Continuous.comp
      [kapp% ContinuousLinearMap.continuous [t2p], @continuous_snd X4 P3 _ _]]
  have hR : Continuous fun p : X4 × P3 =>
      c * ‖MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀ p.1‖ *
        (S03Sup.supH3 I g ρ a b ha hb p.2 + √(S03Sup.supH3 I g ρ a b ha hb p.2 * ‖t2p p.2‖)) :=
    (continuous_const.mul (hn.comp continuous_fst)).mul (hsup.add (hsup.mul h2).sqrt)
  refine ⟨c, hc, ?_⟩
  kclose kapp% le_of_denseRange'
    [fun (x : X4) (y : P3) => ‖t1n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ x y)‖,
    fun (x : X4) (y : P3) => c * ‖MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀ x‖ *
      (S03Sup.supH3 I g ρ a b ha hb y + √(S03Sup.supH3 I g ρ a b ha hb y * ‖t2p y‖)),
    he, HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb, hL, hR, hsm]

/-- **Π2 on completed objects.** For every completed coefficient `x` and completed H3 spinor `y`,
`‖V(x)y‖_{H2} ≤ c ‖x‖_{H3} ‖y‖_{H2}`. -/
theorem exists_completed_H2_product_bound {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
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
    (hP : CliffordH2Bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : X4) (y : P3),
      ‖t2n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ x y)‖ ≤
        c * ‖MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀ x‖ * ‖t2p y‖ := by
  obtain ⟨c, hc, hs⟩ := hP
  have hsm : ∀ (β : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g),
      ‖t2n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ (rS4 β) (e3p s))‖ ≤
        c * ‖MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀ (rS4 β)‖ * ‖t2p (e3p s)‖ := by
    intro β s
    kclose kapp% le_of_eqs [kapp% congrArg [fun z : N3 => ‖t2n z‖,
        cliffordFamily_smooth C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β s],
      @rfl ℝ (c * ‖MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀ (rS4 β)‖ * ‖t2p (e3p s)‖),
      hs β s]
  have he : DenseRange (rS4) := by
    kclose MetricCotangentH4Real.denseRange_realSmoothH4 Q σ a₀ b₀ ha₀ hb₀
  have hn : Continuous fun x : X4 => ‖MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀ x‖ := by
    kclose kapp% Continuous.comp [@continuous_norm X3 _,
      kapp% ContinuousLinearMap.continuous [MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀]]
  have hL : Continuous fun p : X4 × P3 => ‖t2n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p.1 p.2)‖ := by
    kclose kapp% Continuous.comp [@continuous_norm N2 _, kapp% Continuous.comp
      [kapp% ContinuousLinearMap.continuous [t2n], continuous_cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀]]
  have h2 : Continuous fun p : X4 × P3 => ‖t2p p.2‖ := by
    kclose kapp% Continuous.comp [@continuous_norm P2 _, kapp% Continuous.comp
      [kapp% ContinuousLinearMap.continuous [t2p], @continuous_snd X4 P3 _ _]]
  have hR : Continuous fun p : X4 × P3 =>
      c * ‖MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀ p.1‖ * ‖t2p p.2‖ :=
    (continuous_const.mul (hn.comp continuous_fst)).mul h2
  refine ⟨c, hc, ?_⟩
  kclose kapp% le_of_denseRange'
    [fun (x : X4) (y : P3) => ‖t2n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ x y)‖,
    fun (x : X4) (y : P3) => c * ‖MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀ x‖ * ‖t2p y‖,
    he, HermitianSectionH3.denseRange_smoothEmbeddingH3 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb, hL, hR, hsm]

end Bounds
end IndexTheory.Index.S03Products
#lint- only unusedArguments simpNF checkType synTaut
