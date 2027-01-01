import IndexTheory.Index.S03PeetreGraph
import IndexTheory.Index.S03Pi1Global
import IndexTheory.Index.S03Pi2Global
import Mathlib.Tactic.Linter

/-!
# S03 Peetre steps: the H2 and H3 spinor bounds at solutions of the literal Dirac equation

For every geometry, every completed real H4 coefficient `p` and every positive H4 spinor `ψ` with
`D(p)ψ = 0` (`diracFamily p ψ = 0`; this is `S03C0.namedDirac (p, ψ) = 0`, and the literal
`G x = 0` at `p = 0 + e⁻¹ x.1`, `ψ = 0 + x.2`):

* **(b) H2:** `exists_spinor_H2_bound` (from `CliffordH1Bound`) and
  `exists_spinor_H2_bound_of_holds` (no hypothesis, via `S03Pi1Global.cliffordH1Bound_holds`):
  `‖ψ‖₂ ≤ A (‖p‖_{H1} sup ψ + ‖ψ‖_{L2}) + A² ‖p‖_{H1}² sup ψ`.
  - Proof: the Peetre H2 lift (`exists_peetre_H2_lift`) applied to `(ψ, D₀ψ)` with
    `D₀ψ = D(p)ψ - V(p)ψ` (`dirac_reference_graph`), the completed Π1
    (`exists_completed_H1_product_bound`) and Young absorption (`young_chain`).
  - The constant is `A = 2 K₂ (c₁ + 1)`.
* **(c) H3:** `exists_spinor_H3_bound` (from `CliffordH2Bound`) and
  `exists_spinor_H3_bound_of_holds` (no hypothesis, via `S03Pi2Global.cliffordH2Bound_holds`):
  `‖ψ‖₃ ≤ A (‖p‖_{H3} ‖ψ‖₂ + ‖ψ‖_{L2})`.
  - Proof: the Peetre H3 lift and the completed Π2 (`h3_chain`).
  - The constant is `A = K₃ (c₂ + 1)`.

Conventions:
- `‖ψ‖₂ = ‖toH2 (toH3 ψ)‖`, `‖ψ‖₃ = ‖HermitianSectionH4.toH3 ψ‖`;
- `‖ψ‖_{L2} = ‖HermitianSectionH4.inclusion ψ‖` (the L² norm of Codex's K0);
- `sup ψ = S03Sup.supH4 ψ`;
- `‖p‖_{Hk} = ‖MetricCotangentH4Real.realToHk p‖`.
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
local notation "P4" => HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "i1n" => HermitianSectionH1.inclusion (F := negativeSpinors)
  (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "i2n" => HermitianSectionH2.inclusion (F := negativeSpinors)
  (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "i2p" => HermitianSectionH2.inclusion (F := positiveSpinors)
  (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "i3n" => HermitianSectionH3.inclusion (F := negativeSpinors)
  (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "i3p" => HermitianSectionH3.inclusion (F := positiveSpinors)
  (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "i4p" => HermitianSectionH4.inclusion (F := positiveSpinors)
  (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "t1n" => HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "t2n" => HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
  I g ρ a b ha hb
local notation "t2p" => HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "t3p" => HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "supP" => S03Sup.supH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
  I g ρ a b ha hb
local notation "rT1" => MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀
local notation "rT3" => MetricCotangentH4Real.realToH3 Q σ a₀ b₀ ha₀ hb₀
set_option hygiene true

section Bounds
attribute [local instance] worldMeasurableSpace worldBorelSpace

/-- **(b) The H2 spinor bound** at solutions of the literal Dirac equation, from Π1: one `A ≥ 0`
with `‖ψ‖₂ ≤ A (‖p‖_{H1} sup ψ + ‖ψ‖_{L2}) + A² ‖p‖_{H1}² sup ψ` whenever `D(p)ψ = 0`. -/
theorem exists_spinor_H2_bound {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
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
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet) (hP : CliffordH1Bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : X4) (s : P4), diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s = 0 →
      ‖t2p (t3p s)‖ ≤ A * (‖rT1 p‖ * supP s + ‖i4p s‖) + A ^ 2 * ‖rT1 p‖ ^ 2 * supP s := by
  have h0 := exists_completed_H1_product_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ hP
  obtain ⟨c, hc, hPi⟩ := h0
  have h1 := exists_peetre_H2_lift C g q hm hq ρ a b ha hb
  obtain ⟨K, hK, hpe⟩ := h1
  have hp : ∀ w, i1n (t1n w) = i3n w := by kclose fun w => Eq.refl (i3n w)
  refine ⟨2 * K * (c + 1), by positivity, fun p s hD => ?_⟩
  have hg : refGraph C g q hm hq (i2p (t2p (t3p s)))
      (i3n (diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s) - i3n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s))) := by
    kclose dirac_reference_graph C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s
  have hb0 := peetre_bound_of_eq_zero (refGraph C g q hm hq) i1n i3n t1n hp (⇑i2p)
    (HermitianSectionH2.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb) K hK hpe (t2p (t3p s)) (diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s)
    (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s)) hg hD
  have hbd : ‖t2p (t3p s)‖ ≤ K * (‖t1n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s))‖ + ‖i4p s‖) := by
    kclose hb0
  have hpi : ‖t1n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s))‖ ≤
      c * ‖rT1 p‖ * (supP s + √(supP s * ‖t2p (t3p s)‖)) := by
    kclose hPi p (t3p s)
  exact young_chain hK hc (norm_nonneg (rT1 p))
    (S03Sup.supH4_nonneg (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s)
    (norm_nonneg (i4p s)) (norm_nonneg (t2p (t3p s))) hbd hpi

/-- **(c) The H3 spinor bound** at solutions of the literal Dirac equation, from Π2: one `A ≥ 0`
with `‖ψ‖₃ ≤ A (‖p‖_{H3} ‖ψ‖₂ + ‖ψ‖_{L2})` whenever `D(p)ψ = 0`. -/
theorem exists_spinor_H3_bound {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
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
      (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet) (hP : CliffordH2Bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : X4) (s : P4), diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s = 0 →
      ‖t3p s‖ ≤ A * (‖rT3 p‖ * ‖t2p (t3p s)‖ + ‖i4p s‖) := by
  have h0 := exists_completed_H2_product_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ hP
  obtain ⟨c, hc, hPi⟩ := h0
  have h1 := exists_peetre_H3_lift C g q hm hq ρ a b ha hb
  obtain ⟨K, hK, hpe⟩ := h1
  have hp : ∀ w, i2n (t2n w) = i3n w := by kclose fun w => Eq.refl (i3n w)
  refine ⟨K * (c + 1), by positivity, fun p s hD => ?_⟩
  have hg : refGraph C g q hm hq (i3p (t3p s))
      (i3n (diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s) - i3n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s))) := by
    kclose dirac_reference_graph C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s
  have hb0 := peetre_bound_of_eq_zero (refGraph C g q hm hq) i2n i3n t2n hp (⇑i3p)
    (HermitianSectionH3.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb) K hK hpe (t3p s) (diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s)
    (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s)) hg hD
  have hbd : ‖t3p s‖ ≤ K * (‖t2n (cliffordFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p (t3p s))‖ + ‖i4p s‖) := by
    kclose hb0
  exact h3_chain hK hc hbd (hPi p (t3p s)) (norm_nonneg (rT3 p)) (norm_nonneg (t2p (t3p s)))
    (norm_nonneg (i4p s))

/-- **(b) without hypothesis**: Π1 is `S03Pi1Global.cliffordH1Bound_holds`. -/
theorem exists_spinor_H2_bound_of_holds {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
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
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : X4) (s : P4), diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s = 0 →
      ‖t2p (t3p s)‖ ≤ A * (‖rT1 p‖ * supP s + ‖i4p s‖) + A ^ 2 * ‖rT1 p‖ ^ 2 * supP s :=
  exists_spinor_H2_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ (S03Pi1Global.cliffordH1Bound_holds C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)

/-- **(c) without hypothesis**: Π2 is `S03Pi2Global.cliffordH2Bound_holds`. -/
theorem exists_spinor_H3_bound_of_holds {H : Type*} [iH : TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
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
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : X4) (s : P4), diracFamily C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ p s = 0 →
      ‖t3p s‖ ≤ A * (‖rT3 p‖ * ‖t2p (t3p s)‖ + ‖i4p s‖) :=
  exists_spinor_H3_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ (S03Pi2Global.cliffordH2Bound_holds C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)

end Bounds
end IndexTheory.Index.S03Products
#lint- only unusedArguments simpNF checkType synTaut
