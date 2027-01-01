import IndexTheory.Index.MetricCotangentCoulombH4
import IndexTheory.Index.RoughH4StrongAnnihilator4
import IndexTheory.Index.SmoothDivFreeCurrent4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.StrongCoulombCurrent4
private theorem selected_last {T : Type*} {P Q R : ℝ → T → Prop}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∃! V : T, P C V ∧ Q C V ∧ R C V) :
    R h.choose h.choose_spec.2.choose := h.choose_spec.2.choose_spec.1.2.2

private theorem smooth_lower_app {A S X X₀ Y Y₀ O : Type*}
    (B : A → X → Y) (c : Y → Y₀) (j : X → X₀)
    (W : A → O) (T : S → O) (eval : O → X₀ → Y₀) (e : S → A)
    (h : ∀ a x, c (B a x) = eval (W a) (j x))
    (hs : ∀ s, W (e s) = T s) :
    ∀ s x, c (B (e s) x) = eval (T s) (j x) := by
  intro s x
  exact (h (e s) x).trans (congrArg (fun t => eval t (j x)) (hs s))

private theorem zero_of_square {X X₁ Y Y₀ : Type*} [Zero Y] [Zero Y₀]
    (D : X → Y) (j : Y → Y₀) (d : X₁ → Y₀) (p : X → X₁)
    (h : ∀ x, j (D x) = d (p x)) (hj : j 0 = 0) :
    ∀ x, D x = 0 → d (p x) = 0 := by
  intro x hx
  exact (h x).symm.trans ((congrArg j hx).trans hj)

private theorem strip_representation {L W V : Type*}
    {H : L → Prop} {P : L → W → Prop} {Q : W → Prop}
    {N : V → Prop} {T : W → V → Prop} {F : L → V → Prop}
    (h : ∀ l, H l → ∃ w, P l w ∧ Q w ∧ ∃ v, N v ∧ T w v ∧ F l v) :
    ∀ l, H l → ∃ v, N v ∧ F l v := by
  intro l hl
  obtain ⟨w,_,_,v,hv,_,hf⟩ := h l hl
  exact ⟨v,hv,hf⟩

private theorem recover_coulomb_current {L X Y A K S V : Type*}
    [Zero Y] {D : X → Y} {N : V → Prop} {ell : L → Y → ℝ}
    {R : Y → V → ℝ}
    (hrep : ∀ l, (∀ x, ell l (D x) = 0) → ∃ v, N v ∧ ∀ y, ell l y = R y v)
    (B : A → X → Y) (e : S → A) (r : K → A) (P : S → Prop)
    (lift : ∀ s, P s → K) (hlift : ∀ s hs, r (lift s hs) = e s)
    (T : S → X → V → ℝ)
    (hcomp : ∀ s x v, R (B (e s) x) v = T s x v)
    (hfull : ∀ x v, D x = 0 → N v → (∀ s, P s → T s x v = 0) →
      ∀ s, T s x v = 0)
    (x : X) (hx : D x = 0) (l : L) (hD : ∀ w, ell l (D w) = 0)
    (hK : ∀ k, ell l (B (r k) x) = 0) :
    ∃ v, N v ∧ (∀ y, ell l y = R y v) ∧ ∀ s, T s x v = 0 := by
  obtain ⟨v,hv,hr⟩ := hrep l hD
  refine ⟨v,hv,hr,hfull x v hx hv ?_⟩
  intro s hs
  have ht : ell l (B (e s) x) = 0 :=
    (congrArg (fun a => ell l (B a x)) (hlift s hs)).symm.trans (hK (lift s hs))
  exact (hcomp s x v).symm.trans ((hr (B (e s) x)).symm.trans ht)

open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real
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




/-- The SAME chosen H3 family agrees on smooth coefficients in the original L2 target. -/
abbrev positive_smooth_direction_lower :=
  let h := Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd
  smooth_lower_app
    (fun a x => h.choose_spec.2.choose a x)
    (HermitianSectionH3.inclusion (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g η c d hc hd)
    (HermitianSectionH3.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (RoughH4CoefficientL2Family4.positiveVariationH4 Q ρ a b ha hb q hm hq)
    (fun γ => positiveVariationL2 g q hm hq γ) (fun T x => T x)
    (realSmoothH4 Q ρ a b ha hb) (selected_last h)
    (RoughH4CoefficientL2Family4.positiveVariationH4_smooth Q ρ a b ha hb q hm hq)

/-- A genuine named-H4 kernel spinor has the SAME original-H1 kernel projection. -/
abbrev positive_H1_kernel_of_H4_kernel (β : realH4Subspace Q ρ a b ha hb) :=
  zero_of_square
    (RoughH4CompletedOperator4.positiveH4Dirac Q ρ a b ha hb q hm hq η c d hc hd β)
    (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd)
    (RoughH1DiracFamily4.positiveH1Dirac Q ρ a b ha hb q hm hq η c d hc hd
      (realToH3 Q ρ a b ha hb β))
    (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    (RoughH4CompletedOperator4.positiveH4Dirac_inclusion Q ρ a b ha hb q hm hq η c d hc hd β)
    (map_zero (HermitianSectionH3.inclusion (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g η c d hc hd))

open MetricCotangentImaginaryH4
open DifferentialGeometry.Integral.DivergenceTheorem SmoothRealCovectorSharp4

/-- An actual Coulomb-direction annihilator of the SAME named H4 operator has
an opposite original-H1 kernel representative annihilating every smooth direction.
The K4 test uses the physical imaginary direction and its genuine inverse isometry;
no full-direction, representation, or Coulomb membership premise is supplied. -/
abbrev exists_opposite_kernel_and_all_smooth_pairings [ConnectedSpace M]
    (β : realH4Subspace Q ρ a b ha hb) :=
  let h := Spin4.VariationJointCompletion4.exists_positiveH3_family Q ρ a b ha hb q hm hq η c d hc hd
  recover_coulomb_current
    (strip_representation
      (RoughH4StrongAnnihilator4.exists_negativeH1_representation Q ρ a b ha hb q hm hq η c d hc hd β))
    (fun α u => h.choose_spec.2.choose α
      (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u))
    (realSmoothH4 Q ρ a b ha hb)
    (fun κ : ProCoulomb4.K4 Q ρ a b ha hb => (realToImaginaryH4 Q ρ a b ha hb).symm κ.1)
    (fun γ : SmoothRealOneForm (I := I) (M := M) => ∀ x, divergenceG g (sharpSection Q γ) x = 0)
    (fun γ hγ => (⟨imaginarySmoothH4 Q ρ a b ha hb γ,
      ProCoulomb4.divergence_free_mem_K4 Q ρ a b ha hb γ hγ⟩ : ProCoulomb4.K4 Q ρ a b ha hb))
    (fun γ _ => (realToImaginaryH4 Q ρ a b ha hb).symm_apply_apply (realSmoothH4 Q ρ a b ha hb γ))
    (fun γ u v => (inner ℂ
      (positiveVariationL2 g q hm hq γ
        (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd
          (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)))
      (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)).re)
    (fun γ u v => congrArg (fun z => (inner ℂ z
        (HermitianSectionH1.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd v)).re)
      (positive_smooth_direction_lower Q ρ a b ha hb q hm hq η c d hc hd γ
        (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u)))
    (fun u v hu hv hann => SmoothDivFreeCurrent4.positive_all_smooth_real_pairing_zero
      Q ρ a b ha hb q hm hq η c d hc hd (realToH3 Q ρ a b ha hb β)
      (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd u) v
      (positive_H1_kernel_of_H4_kernel Q ρ a b ha hb q hm hq η c d hc hd β u hu) hv hann)

end IndexTheory.Index.StrongCoulombCurrent4
