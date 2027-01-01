import IndexTheory.Index.RoughH1DiracFamily4
import IndexTheory.Index.SpinorDiracPeetre4
import IndexTheory.Index.SpinorReferenceGraphApproximation4
import IndexTheory.Index.CompactPerturbationFredholm
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
private theorem bounded_perturbation_lower
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (J : X →L[ℂ] Y) (D : X →L[ℂ] Z) (V : Y →L[ℂ] Z)
    (B t : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t) (hV : ‖V‖ ≤ t)
    (h : ∀ u, ‖u‖ ≤ B * (‖D u‖ + ‖J u‖)) (u : X) :
    ‖u‖ ≤ B * (1+t) * (‖(D + V.comp J) u‖ + ‖J u‖) := by
  have hd : ‖D u‖ ≤ ‖(D + V.comp J) u‖ + t * ‖J u‖ := by
    calc
      ‖D u‖ = ‖(D + V.comp J) u - V (J u)‖ := by simp
      _ ≤ ‖(D + V.comp J) u‖ + ‖V (J u)‖ := norm_sub_le _ _
      _ ≤ ‖(D + V.comp J) u‖ + t * ‖J u‖ :=
        add_le_add_right ((V.le_opNorm (J u)).trans
          (mul_le_mul_of_nonneg_right hV (norm_nonneg _))) _
  have hn : ‖D u‖ + ‖J u‖ ≤ (1+t) * (‖(D + V.comp J) u‖ + ‖J u‖) := by
    nlinarith [mul_nonneg ht (norm_nonneg ((D + V.comp J) u))]
  exact (h u).trans ((mul_le_mul_of_nonneg_left hn hB).trans_eq (mul_assoc B (1+t) _).symm)

namespace IndexTheory.Index.RoughH1Peetre4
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
/-- Uniform in every coefficient in a prescribed ORIGINAL real-H3 norm ball,
both genuine original H1 operators have an inhomogeneous Peetre bound. The
constant is chosen before all coefficients and spinors. No higher gain is used. -/
theorem exists_uniform_H1_Peetre_on_coefficient_ball (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ β : realH3Subspace Q ρ a b ha hb, ‖β‖ ≤ R →
        ∀ u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd,
          ‖u‖ ≤ K *
            (‖RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u‖ +
              ‖inclusion I g η c d hc hd u‖)) ∧
      (∀ β : realH3Subspace Q ρ a b ha hb, ‖β‖ ≤ R →
        ∀ u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd,
          ‖u‖ ≤ K *
            (‖RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β u‖ +
              ‖inclusion I g η c d hc hd u‖)) := by
  have hp := Spin4.DiracPeetre4.exists_reference_H1_Peetre g q hm hq η c d hc hd
  have hv := exists_uniform_completed_variation_H3_bound Q ρ a b ha hb q hm hq
  let B : ℝ := hp.choose
  let A : ℝ := hv.choose
  have hB : 0 ≤ B := hp.choose.coe_nonneg
  have hA : 0 ≤ A := hv.choose_spec.1
  refine ⟨B * (1 + A*R),mul_nonneg hB (add_nonneg zero_le_one (mul_nonneg hA hR)),?_,?_⟩
  · intro β hβ u
    exact bounded_perturbation_lower (inclusion I g η c d hc hd)
      (Spin4.H1Dirac4.positiveH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) η c d hc hd)
      (positiveVariationH3 Q ρ a b ha hb q hm hq β) B (A*R) hB (mul_nonneg hA hR)
      (((hv.choose_spec.2 β).1).trans (mul_le_mul_of_nonneg_left hβ hA))
      hp.choose_spec.1 u
  · intro β hβ u
    exact bounded_perturbation_lower (inclusion I g η c d hc hd)
      (Spin4.H1Dirac4.negativeH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) η c d hc hd)
      (negativeVariationH3 Q ρ a b ha hb q hm hq β) B (A*R) hB (mul_nonneg hA hR)
      (((hv.choose_spec.2 β).2).trans (mul_le_mul_of_nonneg_left hβ hA))
      hp.choose_spec.2 u
end IndexTheory.Index.RoughH1Peetre4
