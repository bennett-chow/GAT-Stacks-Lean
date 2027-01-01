import IndexTheory.Index.RoughH1TransposeGraph4
import IndexTheory.Index.RoughH1Peetre4
import IndexTheory.Index.SpinorReferenceH4Domain4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RoughH4UniformAssembly4

private theorem second_transport {X Y : Type*} (G : Set (X × Y))
    (x : X) {y z : Y} (h : y = z) (hz : (x,z) ∈ G) : (x,y) ∈ G :=
  (congrArg (fun w => (x,w) ∈ G) h).mpr hz

private theorem same_lower_equation {X Y Z : Type*} (J : X → Y) (D : X → Z)
    (hJ : Function.Injective J) {x y : X} {z : Z}
    (hxy : J x = J y) (hD : D y = z) : D x = z :=
  (congrArg D (hJ hxy)).trans hD

private theorem shifted_image {X Y U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (J : Y →L[ℂ] V) (T : X →L[ℂ] Y) (E : X →L[ℂ] U)
    (A : U →L[ℂ] V) (hT : ∀ x, J (T x) = A (E x))
    (p : Y) (x : X) (u : U) (f : V) (hp : J p = f) (hx : E x = u) :
    J (p - T x) = f - A u :=
  (map_sub J p (T x)).trans
    (congrArg₂ (· - ·) hp ((hT x).trans (congrArg A hx)))

private theorem recursive_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) (x : X) (p : Y)
    (f u B C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hT : ‖T‖ ≤ A)
    (hp : ‖p‖ ≤ f) (hx : ‖x‖ ≤ B*(f+u)) :
    C * (‖p - T x‖ + u) ≤ C * (1 + A * B) * (f+u) := by
  have ht : ‖T x‖ ≤ A * ‖x‖ :=
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x))
  have hn : ‖p - T x‖ ≤ f + A * (B*(f+u)) :=
    (norm_sub_le p (T x)).trans (add_le_add hp
      (ht.trans (mul_le_mul_of_nonneg_left hx hA)))
  have he : f + A*(B*(f+u)) + u = (1+A*B)*(f+u) := by ring
  have hnu : ‖p - T x‖ + u ≤ f + A*(B*(f+u)) + u := add_le_add hn le_rfl
  exact (mul_le_mul_of_nonneg_left hnu hC).trans_eq
    ((congrArg (C * ·) he).trans (mul_assoc C (1+A*B) (f+u)).symm)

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

/-- Uniform conditional weak-H4 gain on the literal original carriers.
The coefficient radius and three operator-norm bounds are fixed BEFORE the
constant. It works for every coefficient and all actual multiplication maps
with those bounds and the exact original-L2 diagrams. -/
theorem exists_uniform_positive_H4_lifts_of_products
    (R A1 A2 A3 : ℝ) (hR : 0 ≤ R) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀
    (β : realH3Subspace Q ρ a b ha hb) (_ : ‖β‖ ≤ R)
    (M1 : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (M2 : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (M3 : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (_ : ∀ v, HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M1 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (_ : ∀ v, HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M2 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (_ : ∀ v, HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd (M3 v) =
      positiveVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v))
    (_ : ‖M1‖ ≤ A1) (_ : ‖M2‖ ≤ A2) (_ : ‖M3‖ ≤ A3),
      ∀ (u : PositiveL2Space C g) (f : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd),
        (u,HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) ∈ RoughH1TransposeGraph4.positiveTransposeGraph Q ρ a b ha hb q hm hq β →
        ∃! v : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd,
          HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v = u ∧
          RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd v) = HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f ∧
          ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  have h0 := RoughH1Peetre4.exists_uniform_H1_Peetre_on_coefficient_ball
    Q ρ a b ha hb q hm hq η c d hc hd R hR
  have h2 := Spin4.ReferenceH2Domain4.exists_reference_H2_Peetre_lifts (C := C) g q hm hq η c d hc hd
  have h3 := Spin4.ReferenceH3Domain4.exists_reference_H3_Peetre_lifts (C := C) g q hm hq η c d hc hd
  have h4 := Spin4.ReferenceH4Domain4.exists_reference_H4_Peetre_lifts (C := C) g q hm hq η c d hc hd
  let B := h0.choose
  let C2 := h2.choose
  let C3 := h3.choose
  let C4 := h4.choose
  let B2 := C2 * (1 + A1 * B)
  let B3 := C3 * (1 + A2 * B2)
  let B4 := C4 * (1 + A3 * B3)
  have hB : 0 ≤ B := h0.choose_spec.1
  have hC2 : 0 ≤ C2 := h2.choose_spec.1
  have hC3 : 0 ≤ C3 := h3.choose_spec.1
  have hC4 : 0 ≤ C4 := h4.choose_spec.1
  have hB2 : 0 ≤ B2 := mul_nonneg hC2 (add_nonneg zero_le_one (mul_nonneg hA1 hB))
  have hB3 : 0 ≤ B3 := mul_nonneg hC3 (add_nonneg zero_le_one (mul_nonneg hA2 hB2))
  have hB4 : 0 ≤ B4 := mul_nonneg hC4 (add_nonneg zero_le_one (mul_nonneg hA3 hB3))
  refine ⟨B4,hB4,?_⟩
  intro β hβ M1 M2 M3 hM1 hM2 hM3 hN1 hN2 hN3 u f huf
  have hfirst := (RoughH1TransposeGraph4.mem_positiveTransposeGraph_iff_H1
    Q ρ a b ha hb q hm hq η c d hc hd β u (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f)).mp huf
  obtain ⟨u1,hu1,hD1⟩ := hfirst
  have hu1bound := h0.choose_spec.2.1 β hβ u1
  have hb1 : ‖u1‖ ≤ B * (‖f‖ + ‖u‖) := by
    have he := congrArg₂ (fun x y => B * (‖x‖ + ‖y‖)) hD1 hu1
    exact (hu1bound.trans_eq he).trans (mul_le_mul_of_nonneg_left
      (add_le_add (HermitianSectionH3.inclusion_norm_le I g η c d hc hd f) (le_refl ‖u‖)) hB)
  have hshift := (RoughH1TransposeGraph4.mem_positiveTransposeGraph_reference
    Q ρ a b ha hb q hm hq β u (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f)).mp huf
  let f1 := (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) - M1 u1
  have hf1 : HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f1 =
      HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f - positiveVariationH3 Q ρ a b ha hb q hm hq β u :=
    shifted_image (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) M1 (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
      (positiveVariationH3 Q ρ a b ha hb q hm hq β) hM1 (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) u1 u (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) rfl hu1
  have hg1 := second_transport _ u hf1 hshift
  have hl2 := h2.choose_spec.2.1 u f1 hg1
  obtain ⟨u2,⟨hu2,_,hu2b⟩,_⟩ := hl2
  have hb2 : ‖u2‖ ≤ B2 * (‖f‖ + ‖u‖) :=
    hu2b.trans (recursive_bound M1 u1 (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) ‖f‖ ‖u‖ B C2 A1 hC2 hA1 hN1
      (HermitianSectionH3.toH1_norm_le I g η c d hc hd f) hb1)
  let f2 := (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) - M2 u2
  have hf2 : HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f2 =
      HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f - positiveVariationH3 Q ρ a b ha hb q hm hq β u :=
    shifted_image (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) M2 (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
      (positiveVariationH3 Q ρ a b ha hb q hm hq β) hM2 (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) u2 u (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) rfl hu2
  have hg2 := second_transport _ u hf2 hshift
  have hl3 := h3.choose_spec.2.1 u f2 hg2
  obtain ⟨u3,⟨hu3,_,hu3b⟩,_⟩ := hl3
  have hb3 : ‖u3‖ ≤ B3 * (‖f‖ + ‖u‖) :=
    hu3b.trans (recursive_bound M2 u2 (HermitianSectionH3.toH2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) ‖f‖ ‖u‖ B2 C3 A2 hC3 hA2 hN2
      (HermitianSectionH3.toH2_norm_le I g η c d hc hd f) hb2)
  let f3 := f - M3 u3
  have hf3 : HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f3 =
      HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f - positiveVariationH3 Q ρ a b ha hb q hm hq β u :=
    shifted_image (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd) M3 (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
      (positiveVariationH3 Q ρ a b ha hb q hm hq β) hM3 f u3 u (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f) rfl hu3
  have hg3 := second_transport _ u hf3 hshift
  have hl4 := h4.choose_spec.2.1 u f3 hg3
  obtain ⟨u4,⟨hu4,_,hu4b⟩,_⟩ := hl4
  have hb4 : ‖u4‖ ≤ B4 * (‖f‖ + ‖u‖) :=
    hu4b.trans (recursive_bound M3 u3 f ‖f‖ ‖u‖ B3 C4 A3 hC4 hA3 hN3
      (le_refl ‖f‖) hb3)
  have hD4 : RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u4) = HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd f :=
    same_lower_equation (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
      (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β)
      (HermitianSectionH1.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
      (hu4.trans hu1.symm) hD1
  exact ⟨u4,⟨hu4,hD4,hb4⟩,fun v hv =>
    HermitianSectionH4.inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
      (hv.1.trans hu4.symm)⟩

/-- Uniform conditional weak-H4 gain on the literal original carriers.
The coefficient radius and three operator-norm bounds are fixed BEFORE the
constant. It works for every coefficient and all actual multiplication maps
with those bounds and the exact original-L2 diagrams. -/
theorem exists_uniform_negative_H4_lifts_of_products
    (R A1 A2 A3 : ℝ) (hR : 0 ≤ R) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀
    (β : realH3Subspace Q ρ a b ha hb) (_ : ‖β‖ ≤ R)
    (M1 : HermitianSectionH1.H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (M2 : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (M3 : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd →L[ℂ] HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (_ : ∀ v, HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (M1 v) =
      negativeVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))
    (_ : ∀ v, HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (M2 v) =
      negativeVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))
    (_ : ∀ v, HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd (M3 v) =
      negativeVariationH3 Q ρ a b ha hb q hm hq β (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v))
    (_ : ‖M1‖ ≤ A1) (_ : ‖M2‖ ≤ A2) (_ : ‖M3‖ ≤ A3),
      ∀ (u : NegativeL2Space C g) (f : HermitianSectionH3.H3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd),
        (u,HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) ∈ RoughH1TransposeGraph4.negativeTransposeGraph Q ρ a b ha hb q hm hq β →
        ∃! v : HermitianSectionH4.H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd,
          HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v = u ∧
          RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v) = HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f ∧
          ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  have h0 := RoughH1Peetre4.exists_uniform_H1_Peetre_on_coefficient_ball
    Q ρ a b ha hb q hm hq η c d hc hd R hR
  have h2 := Spin4.ReferenceH2Domain4.exists_reference_H2_Peetre_lifts (C := C) g q hm hq η c d hc hd
  have h3 := Spin4.ReferenceH3Domain4.exists_reference_H3_Peetre_lifts (C := C) g q hm hq η c d hc hd
  have h4 := Spin4.ReferenceH4Domain4.exists_reference_H4_Peetre_lifts (C := C) g q hm hq η c d hc hd
  let B := h0.choose
  let C2 := h2.choose
  let C3 := h3.choose
  let C4 := h4.choose
  let B2 := C2 * (1 + A1 * B)
  let B3 := C3 * (1 + A2 * B2)
  let B4 := C4 * (1 + A3 * B3)
  have hB : 0 ≤ B := h0.choose_spec.1
  have hC2 : 0 ≤ C2 := h2.choose_spec.1
  have hC3 : 0 ≤ C3 := h3.choose_spec.1
  have hC4 : 0 ≤ C4 := h4.choose_spec.1
  have hB2 : 0 ≤ B2 := mul_nonneg hC2 (add_nonneg zero_le_one (mul_nonneg hA1 hB))
  have hB3 : 0 ≤ B3 := mul_nonneg hC3 (add_nonneg zero_le_one (mul_nonneg hA2 hB2))
  have hB4 : 0 ≤ B4 := mul_nonneg hC4 (add_nonneg zero_le_one (mul_nonneg hA3 hB3))
  refine ⟨B4,hB4,?_⟩
  intro β hβ M1 M2 M3 hM1 hM2 hM3 hN1 hN2 hN3 u f huf
  have hfirst := (RoughH1TransposeGraph4.mem_negativeTransposeGraph_iff_H1
    Q ρ a b ha hb q hm hq η c d hc hd β u (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f)).mp huf
  obtain ⟨u1,hu1,hD1⟩ := hfirst
  have hu1bound := h0.choose_spec.2.2 β hβ u1
  have hb1 : ‖u1‖ ≤ B * (‖f‖ + ‖u‖) := by
    have he := congrArg₂ (fun x y => B * (‖x‖ + ‖y‖)) hD1 hu1
    exact (hu1bound.trans_eq he).trans (mul_le_mul_of_nonneg_left
      (add_le_add (HermitianSectionH3.inclusion_norm_le I g η c d hc hd f) (le_refl ‖u‖)) hB)
  have hshift := (RoughH1TransposeGraph4.mem_negativeTransposeGraph_reference
    Q ρ a b ha hb q hm hq β u (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f)).mp huf
  let f1 := (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) - M1 u1
  have hf1 : HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f1 =
      HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f - negativeVariationH3 Q ρ a b ha hb q hm hq β u :=
    shifted_image (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) M1 (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
      (negativeVariationH3 Q ρ a b ha hb q hm hq β) hM1 (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) u1 u (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) rfl hu1
  have hg1 := second_transport _ u hf1 hshift
  have hl2 := h2.choose_spec.2.2 u f1 hg1
  obtain ⟨u2,⟨hu2,_,hu2b⟩,_⟩ := hl2
  have hb2 : ‖u2‖ ≤ B2 * (‖f‖ + ‖u‖) :=
    hu2b.trans (recursive_bound M1 u1 (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) ‖f‖ ‖u‖ B C2 A1 hC2 hA1 hN1
      (HermitianSectionH3.toH1_norm_le I g η c d hc hd f) hb1)
  let f2 := (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) - M2 u2
  have hf2 : HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f2 =
      HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f - negativeVariationH3 Q ρ a b ha hb q hm hq β u :=
    shifted_image (HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) M2 (HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
      (negativeVariationH3 Q ρ a b ha hb q hm hq β) hM2 (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) u2 u (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) rfl hu2
  have hg2 := second_transport _ u hf2 hshift
  have hl3 := h3.choose_spec.2.2 u f2 hg2
  obtain ⟨u3,⟨hu3,_,hu3b⟩,_⟩ := hl3
  have hb3 : ‖u3‖ ≤ B3 * (‖f‖ + ‖u‖) :=
    hu3b.trans (recursive_bound M2 u2 (HermitianSectionH3.toH2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) ‖f‖ ‖u‖ B2 C3 A2 hC3 hA2 hN2
      (HermitianSectionH3.toH2_norm_le I g η c d hc hd f) hb2)
  let f3 := f - M3 u3
  have hf3 : HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f3 =
      HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f - negativeVariationH3 Q ρ a b ha hb q hm hq β u :=
    shifted_image (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd) M3 (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
      (negativeVariationH3 Q ρ a b ha hb q hm hq β) hM3 f u3 u (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f) rfl hu3
  have hg3 := second_transport _ u hf3 hshift
  have hl4 := h4.choose_spec.2.2 u f3 hg3
  obtain ⟨u4,⟨hu4,_,hu4b⟩,_⟩ := hl4
  have hb4 : ‖u4‖ ≤ B4 * (‖f‖ + ‖u‖) :=
    hu4b.trans (recursive_bound M3 u3 f ‖f‖ ‖u‖ B3 C4 A3 hC4 hA3 hN3
      (le_refl ‖f‖) hb3)
  have hD4 : RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β (HermitianSectionH4.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd u4) = HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd f :=
    same_lower_equation (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
      (RoughH1DiracFamily4.negativeH1Dirac Q ρ a b ha hb q hm hq η c d hc hd β)
      (HermitianSectionH1.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
      (hu4.trans hu1.symm) hD1
  exact ⟨u4,⟨hu4,hD4,hb4⟩,fun v hv =>
    HermitianSectionH4.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd
      (hv.1.trans hu4.symm)⟩

end IndexTheory.Index.RoughH4UniformAssembly4
