import IndexTheory.Index.RoughH1DiracFamily4
import Mathlib.Tactic.Abel
import IndexTheory.Index.SpinorReferenceGraphApproximation4
import IndexTheory.Index.CompactPerturbationFredholm
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
private theorem additive_increment {B X Y Z : Type*}
    [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (D : X → Y) (J : X → Z) (V : B → Z → Y)
    (hD : ∀ u v, D (u+v) = D u + D v)
    (hJ : ∀ u v, J (u+v) = J u + J v)
    (hVB : ∀ b c z, V (b+c) z = V b z + V c z)
    (hVZ : ∀ b z w, V b (z+w) = V b z + V b w)
    (b c : B) (u v : X) :
    (D (u+v) + V (b+c) (J (u+v))) - (D u + V b (J u)) -
      (D v + V b (J v)) - V c (J u) = V c (J v) := by
  rw [hD,hJ,hVB,hVZ,hVZ]
  abel

namespace IndexTheory.Index.RoughH1Linearization4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
open IndexTheory.Index.SpinorVariationH3Bound4
open HermitianSectionH1 Spin4.H1Dirac4 Spin4.BundleDiracComposition4
variable {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance positiveH1Complete : CompleteSpace
    (H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
private local instance negativeH1Complete : CompleteSpace
    (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :=
  HermitianSectionH1.h1Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
/-- Exact joint coefficient/spinor increment for the actual original H1
Dirac family. The remaining term is the actual normalized bilinear variation. -/
theorem positive_increment_identity (β γ : realH3Subspace Q ρ a b ha hb)
    (u v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) :
    RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (β+γ) (u+v) -
      RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u -
      RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v -
      positiveVariationH3 Q ρ a b ha hb q hm hq γ (inclusion I g η c d hc hd u) =
      positiveVariationH3 Q ρ a b ha hb q hm hq γ (inclusion I g η c d hc hd v) := by
  exact additive_increment
    (Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd)
    (inclusion I g η c d hc hd)
    (fun b₀ z => positiveVariationH3 Q ρ a b ha hb q hm hq b₀ z)
    (fun a₀ b₀ => map_add _ a₀ b₀) (fun a₀ b₀ => map_add _ a₀ b₀)
    (fun b₀ c₀ z => congrArg (fun T => T z)
      ((positiveVariationH3 Q ρ a b ha hb q hm hq).map_add b₀ c₀))
    (fun b₀ z w => (positiveVariationH3 Q ρ a b ha hb q hm hq b₀).map_add z w) β γ u v

/-- Exact joint coefficient/spinor increment for the actual original H1
Dirac family. The remaining term is the actual normalized bilinear variation. -/
theorem negative_increment_identity (β γ : realH3Subspace Q ρ a b ha hb)
    (u v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) :
    RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd (β+γ) (u+v) -
      RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u -
      RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β v -
      negativeVariationH3 Q ρ a b ha hb q hm hq γ (inclusion I g η c d hc hd u) =
      negativeVariationH3 Q ρ a b ha hb q hm hq γ (inclusion I g η c d hc hd v) := by
  exact additive_increment
    (Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) η c d hc hd)
    (inclusion I g η c d hc hd)
    (fun b₀ z => negativeVariationH3 Q ρ a b ha hb q hm hq b₀ z)
    (fun a₀ b₀ => map_add _ a₀ b₀) (fun a₀ b₀ => map_add _ a₀ b₀)
    (fun b₀ c₀ z => congrArg (fun T => T z)
      ((negativeVariationH3 Q ρ a b ha hb q hm hq).map_add b₀ c₀))
    (fun b₀ z w => (negativeVariationH3 Q ρ a b ha hb q hm hq b₀).map_add z w) β γ u v

/-- One geometry constant bounds both actual bilinear increment remainders
by original coefficient H3 norm times original spinor H1 norm. -/
theorem exists_uniform_increment_remainder_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ γ : realH3Subspace Q ρ a b ha hb,
        ∀ v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd,
          ‖positiveVariationH3 Q ρ a b ha hb q hm hq γ (inclusion I g η c d hc hd v)‖ ≤
            K * ‖γ‖ * ‖v‖) ∧
      (∀ γ : realH3Subspace Q ρ a b ha hb,
        ∀ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd,
          ‖negativeVariationH3 Q ρ a b ha hb q hm hq γ (inclusion I g η c d hc hd v)‖ ≤
            K * ‖γ‖ * ‖v‖) := by
  have h := exists_uniform_completed_variation_H3_bound Q ρ a b ha hb q hm hq
  refine ⟨h.choose,h.choose_spec.1,?_,?_⟩
  · intro γ v
    exact ((positiveVariationH3 Q ρ a b ha hb q hm hq γ).le_opNorm
      (inclusion I g η c d hc hd v)).trans
        (mul_le_mul (h.choose_spec.2 γ).1
          (inclusion_norm_le I g η c d hc hd v) (norm_nonneg _) (mul_nonneg h.choose_spec.1 (norm_nonneg γ)))
  · intro γ v
    exact ((negativeVariationH3 Q ρ a b ha hb q hm hq γ).le_opNorm
      (inclusion I g η c d hc hd v)).trans
        (mul_le_mul (h.choose_spec.2 γ).2
          (inclusion_norm_le I g η c d hc hd v) (norm_nonneg _) (mul_nonneg h.choose_spec.1 (norm_nonneg γ)))
end IndexTheory.Index.RoughH1Linearization4
