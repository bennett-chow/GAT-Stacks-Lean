/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.SNCCanonicalScalarHeat
import RicciFlow.Analysis.Sobolev.ScalarH1MarkovLocality
import RicciFlow.Analysis.Sobolev.ScalarH1NormalContraction
import RicciFlow.Analysis.Sobolev.ScalarVariationalResolvent
import RicciFlow.Analysis.Sobolev.ScalarRelativeL2Evolution
import RicciFlow.Analysis.Sobolev.ScalarRelativeSubMarkov
import Mathlib.Analysis.InnerProductSpace.Adjoint
import RicciFlow.Analysis.Sobolev.ComplexScalarMinimalForm

/-!
# Order laws for the canonical physical scalar operators

The canonical real heat and resolvent act on the original physical L².
Their complexifications preserve the underlying complex form realization.
-/

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarOrder

open DifferentialGeometry
open ComplexScalar
open DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat (heat h1Heat)
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

universe uE uH uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Use the Borel measure on the original manifold. -/
local instance manifoldBorelMeasure : MeasurableSpace M := borel M

/-- The measurable structure is the Borel structure of the original topology. -/
local instance manifoldBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The real physical carrier on the same metric and volume as the complex form. -/
abbrev RealL2 (g : SmoothRiemannianMetric I M) :=
  Lp ℝ 2 (physicalVolume g)

/-- The complex physical carrier is the original complex L². -/
abbrev ComplexL2 (g : SmoothRiemannianMetric I M) :=
  PhysicalL2 g

/-- The exact existing real resolvent, with normalization used for unit bounds. -/
def normalizedResolvent (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r) :
    RealL2 g →L[ℝ] RealL2 g :=
  r • scalarResolvent g r hr

/-- The genuine physical real L² class of the modulus, formed from the given L² input. -/
def modulusLp (g : SmoothRiemannianMetric I M) (f : ComplexL2 g) : RealL2 g :=
  (Lp.memLp f).norm.toLp (fun x => ‖f x‖)

/-- The native embedding of actual real scalar classes into the complex physical carrier. -/
def ofRealLp (g : SmoothRiemannianMetric I M) : RealL2 g →L[ℝ] ComplexL2 g :=
  Complex.ofRealCLM.compLpL 2 (physicalVolume g)

/-- Order and the unit bound use almost-everywhere values of the actual physical classes. -/
def RealMapOrder (g : SmoothRiemannianMetric I M) (A : RealL2 g →L[ℝ] RealL2 g) : Prop :=
  let μ := physicalVolume g
  (∀ f h : RealL2 g, (∀ᵐ x ∂μ, f x ≤ h x) → ∀ᵐ x ∂μ, A f x ≤ A h x) ∧
  (∀ f : RealL2 g, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ A f x)

/-- Unit and signed essential bounds refer to real numbers at points. -/
def RealMapBounds (g : SmoothRiemannianMetric I M) (A : RealL2 g →L[ℝ] RealL2 g) : Prop :=
  let μ := physicalVolume g
  (∀ f : RealL2 g, (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) →
    ∀ᵐ x ∂μ, 0 ≤ (A f) x ∧ (A f) x ≤ 1) ∧
  (∀ (c : NNReal) (f : RealL2 g), (∀ᵐ x ∂μ, |f x| ≤ (c : ℝ)) →
    ∀ᵐ x ∂μ, |(A f) x| ≤ (c : ℝ)) ∧
  (∀ f h : RealL2 g, eLpNorm (⇑(A f - A h)) ∞ μ ≤ eLpNorm (⇑(f - h)) ∞ μ)

/-- The actual named real operators supply the order and sub-Markov families. -/
def RealOrderLaws (g : SmoothRiemannianMetric I M) : Prop :=
  (∀ (r : ℝ) (hr : 0 < r), RealMapOrder g (scalarResolvent g r hr) ∧
    RealMapBounds g (normalizedResolvent g r hr)) ∧
  (∀ t : NNReal, RealMapOrder g (heat g t) ∧ RealMapBounds g (heat g t)) ∧
  (∀ f : RealL2 g, heat g 0 f = f) ∧
  (∀ (s t : NNReal) (f : RealL2 g), heat g (s + t) f = heat g s (heat g t f))

/-- This pins the complex extension to the same real operator and to the actual
paired real tensor equivalence from the complex minimal-form construction. -/
def ComplexExtensionLaws (g : SmoothRiemannianMetric I M) (d : FormData g)
    (A : RealL2 g →L[ℝ] RealL2 g) (B : ComplexL2 g →L[ℂ] ComplexL2 g) : Prop :=
  letI : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
  let S := tensor00ScalarL2Equiv g
  let μ := physicalVolume g
  (∀ f : ComplexL2 g,
    physicalRe g (B f) = A (physicalRe g f) ∧ physicalIm g (B f) = A (physicalIm g f)) ∧
  (∀ f : ComplexL2 g, (⇑(B f)) =ᵐ[μ]
    (fun x => Complex.mk (A (physicalRe g f) x) (A (physicalIm g f) x))) ∧
  (∀ f : RealL2 g, B (ofRealLp g f) = ofRealLp g (A f)) ∧
  (∀ a : ComplexTensorL2 g,
    B (d.l2Equiv a) = d.l2Equiv (WithLp.toLp 2
      (S.symm (A (S a.fst)), S.symm (A (S a.snd)))))

/-- The bounded complexification is an output. Its component identities fix it
on all data and its diagonal model is the original paired tensor carrier. -/
def CanonicalComplexificationLaws (g : SmoothRiemannianMetric I M) (d : FormData g)
    (extend : (RealL2 g →L[ℝ] RealL2 g) → (ComplexL2 g →L[ℂ] ComplexL2 g)) : Prop :=
  (∀ A : RealL2 g →L[ℝ] RealL2 g, ComplexExtensionLaws g d A (extend A) ∧
    ‖extend A‖ ≤ ‖A‖ ∧
    ∀ B : ComplexL2 g →L[ℂ] ComplexL2 g, ComplexExtensionLaws g d A B → B = extend A) ∧
  (extend (ContinuousLinearMap.id ℝ (RealL2 g)) =
    ContinuousLinearMap.id ℂ (ComplexL2 g)) ∧
  (∀ A B : RealL2 g →L[ℝ] RealL2 g, extend (A.comp B) = (extend A).comp (extend B)) ∧
  (∀ (r : ℝ) (A : RealL2 g →L[ℝ] RealL2 g), extend (r • A) = (r : ℂ) • extend A)

/-- Pointwise complex modulus on genuine physical L² representatives.
The real operator on the right acts on the actual modulus class. -/
def ComplexModulusLaws (g : SmoothRiemannianMetric I M)
    (extend : (RealL2 g →L[ℝ] RealL2 g) → (ComplexL2 g →L[ℂ] ComplexL2 g)) : Prop :=
  let μ := physicalVolume g
  (∀ f : ComplexL2 g, (⇑(modulusLp g f)) =ᵐ[μ] (fun x => ‖f x‖)) ∧
  (∀ (r : ℝ) (hr : 0 < r) (f : ComplexL2 g),
    ∀ᵐ x ∂μ, ‖extend (scalarResolvent g r hr) f x‖ ≤
      scalarResolvent g r hr (modulusLp g f) x) ∧
  (∀ (r : ℝ) (hr : 0 < r) (f : ComplexL2 g),
    ∀ᵐ x ∂μ, ‖extend (normalizedResolvent g r hr) f x‖ ≤
      normalizedResolvent g r hr (modulusLp g f) x) ∧
  (∀ (t : NNReal) (f : ComplexL2 g),
    ∀ᵐ x ∂μ, ‖extend (heat g t) f x‖ ≤ heat g t (modulusLp g f) x) ∧
  (∀ (r : ℝ) (hr : 0 < r) (c : NNReal) (f : ComplexL2 g),
    (∀ᵐ x ∂μ, ‖f x‖ ≤ (c : ℝ)) →
      ∀ᵐ x ∂μ, ‖extend (normalizedResolvent g r hr) f x‖ ≤ (c : ℝ)) ∧
  (∀ (t : NNReal) (c : NNReal) (f : ComplexL2 g),
    (∀ᵐ x ∂μ, ‖f x‖ ≤ (c : ℝ)) →
      ∀ᵐ x ∂μ, ‖extend (heat g t) f x‖ ≤ (c : ℝ)) ∧
  (∀ f : ComplexL2 g, extend (heat g 0) f = f) ∧
  (∀ (s t : NNReal) (f : ComplexL2 g),
    extend (heat g (s + t)) f = extend (heat g s) (extend (heat g t) f))

/-- Complex conjugation on the actual physical (L^2) class. -/
def conjLp (g : SmoothRiemannianMetric I M) : ComplexL2 g →L[ℝ] ComplexL2 g :=
  Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (physicalVolume g)

/-- The produced operator commutes with physical conjugation and sends the
real Hilbert adjoint to the complex Hilbert adjoint. -/
def ComplexAdjointLaws (g : SmoothRiemannianMetric I M)
    (extend : (RealL2 g →L[ℝ] RealL2 g) → (ComplexL2 g →L[ℂ] ComplexL2 g)) : Prop :=
  (∀ f : ComplexL2 g, ⇑(conjLp g f) =ᵐ[physicalVolume g] (fun x => star (f x))) ∧
  (∀ (A : RealL2 g →L[ℝ] RealL2 g) (f : ComplexL2 g),
    extend A (conjLp g f) = conjLp g (extend A f)) ∧
  (∀ A : RealL2 g →L[ℝ] RealL2 g, (extend A).adjoint = extend A.adjoint) ∧
  (∀ (r : ℝ) (hr : 0 < r),
    (extend (scalarResolvent g r hr)).adjoint = extend (scalarResolvent g r hr) ∧
    (extend (normalizedResolvent g r hr)).adjoint = extend (normalizedResolvent g r hr)) ∧
  (∀ t : NNReal, (extend (heat g t)).adjoint = extend (heat g t))

/-- Complex variational solutions valued in the same constructed form domain. -/
abbrev ComplexSolve (g : SmoothRiemannianMetric I M) (d : FormData g) :=
  letI : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  ∀ (r : ℝ), 0 < r → ComplexL2 g →L[ℂ] ComplexTensorH1 g

/-- The diagonal heat lift on the same constructed form domain. -/
abbrev ComplexFormHeat (g : SmoothRiemannianMetric I M) (d : FormData g) :=
  letI : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  NNReal → ComplexTensorH1 g →L[ℂ] ComplexTensorH1 g

/-- Native components and exact tying equations for the complex closed form. -/
def ComplexClosedFormOperatorSpec (g : SmoothRiemannianMetric I M) (d : FormData g)
    (extend : (RealL2 g →L[ℝ] RealL2 g) → (ComplexL2 g →L[ℂ] ComplexL2 g))
    (solve : ComplexSolve g d) (U : ComplexFormHeat g d) : Prop :=
  letI : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  (∀ (r : ℝ) (hr : 0 < r) (f : ComplexL2 g),
    solve r hr f = WithLp.toLp 2
      (scalarVariationalSolution g r hr (physicalRe g f),
        scalarVariationalSolution g r hr (physicalIm g f))) ∧
  (∀ (r : ℝ) (hr : 0 < r) (f : ComplexL2 g) (a : ComplexTensorH1 g),
    a = solve r hr f ↔ ∀ b : ComplexTensorH1 g,
      d.energy a b + (r : ℂ) * ⟪d.realize a, d.realize b⟫_ℂ = ⟪f, d.realize b⟫_ℂ) ∧
  (∀ (r : ℝ) (hr : 0 < r), d.realize.comp (solve r hr) = extend (scalarResolvent g r hr)) ∧
  (∀ (t : NNReal) (a : ComplexTensorH1 g),
    U t a = WithLp.toLp 2 (h1Heat g t a.fst, h1Heat g t a.snd)) ∧
  (∀ t : NNReal, d.realize.comp (U t) = (extend (heat g t)).comp d.realize) ∧
  (∀ a : ComplexTensorH1 g, U 0 a = a) ∧
  (∀ (s t : NNReal) (a : ComplexTensorH1 g), U (s + t) a = U s (U t a)) ∧
  (∀ (a : ComplexTensorH1 g) (s t : NNReal), s ≤ t →
    (d.energy (U t a) (U t a)).re ≤ (d.energy (U s a) (U s a)).re)

/-- Produce both tied form operators on the already specified complex domain. -/
def ComplexClosedFormOperatorLaws (g : SmoothRiemannianMetric I M) (d : FormData g)
    (extend : (RealL2 g →L[ℝ] RealL2 g) → (ComplexL2 g →L[ℂ] ComplexL2 g)) : Prop :=
  ∃ (solve : ComplexSolve g d) (U : ComplexFormHeat g d),
    ComplexClosedFormOperatorSpec g d extend solve U

/-- All assertions refer to the same original metric, paired form and operators. -/
def StaticScalarOrderAt (g : SmoothRiemannianMetric I M) (d : FormData g)
    (extend : (RealL2 g →L[ℝ] RealL2 g) → (ComplexL2 g →L[ℂ] ComplexL2 g)) : Prop :=
  FormLaws g d ∧ RealOrderLaws g ∧ CanonicalComplexificationLaws g d extend ∧
    ComplexModulusLaws g extend ∧ ComplexAdjointLaws g extend ∧
    ComplexClosedFormOperatorLaws g d extend

/-- The complete original static scalar order family. -/
def StaticScalarOrderFullProp : Prop :=
  ∀ g : SmoothRiemannianMetric I M,
    ∃ (d : FormData g)
      (extend : (RealL2 g →L[ℝ] RealL2 g) → (ComplexL2 g →L[ℂ] ComplexL2 g)),
      StaticScalarOrderAt g d extend

/-- The full native statement, with all three independent universe parameters
and the entire original manifold and boundaryless context exposed. -/
def NativeStaticScalarOrderFullProp : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M],
    StaticScalarOrderFullProp (I := I) (M := M)

private theorem pair_ext {V : Type*} {a b : TwoCopies V}
    (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

section Diagonal

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable (hV : InnerProductSpace ℂ (TwoCopies V)) (hW : InnerProductSpace ℂ (TwoCopies W))
variable (sV : HilbertComplexificationLaws hV) (sW : HilbertComplexificationLaws hW)

private theorem diagonal_bound (A : V →L[ℝ] W) (a : TwoCopies V) :
    ‖WithLp.toLp 2 (A a.fst, A a.snd)‖ ≤ ‖A‖ * ‖a‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  change ‖A a.fst‖ ^ 2 + ‖A a.snd‖ ^ 2 ≤
    ‖A‖ ^ 2 * (‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2)
  rw [mul_add]
  apply add_le_add
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm a.fst) _
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm a.snd) _

private def diagonal (A : V →L[ℝ] W) :
    letI : InnerProductSpace ℂ (TwoCopies V) := hV
    letI : InnerProductSpace ℂ (TwoCopies W) := hW
    TwoCopies V →L[ℂ] TwoCopies W := by
  letI : InnerProductSpace ℂ (TwoCopies V) := hV
  letI : InnerProductSpace ℂ (TwoCopies W) := hW
  let B : TwoCopies V →ₗ[ℂ] TwoCopies W :=
    { toFun := fun a => WithLp.toLp 2 (A a.fst, A a.snd)
      map_add' := by
        intro a b
        apply pair_ext <;>
          simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd, map_add]
      map_smul' := by
        intro z a
        have hv : z • a = complexAction z a := sV.1 z a
        have hw : z • WithLp.toLp 2 (A a.fst, A a.snd) =
            complexAction z (WithLp.toLp 2 (A a.fst, A a.snd)) :=
          sW.1 z (WithLp.toLp 2 (A a.fst, A a.snd))
        simp only [RingHom.id_apply, hv, hw]
        apply pair_ext <;>
          simp [complexAction, map_sub, map_add, map_smul] }
  exact B.mkContinuous ‖A‖ (diagonal_bound A)

private theorem diagonal_apply (A : V →L[ℝ] W) (a : TwoCopies V) :
    letI : InnerProductSpace ℂ (TwoCopies V) := hV
    letI : InnerProductSpace ℂ (TwoCopies W) := hW
    diagonal hV hW sV sW A a = WithLp.toLp 2 (A a.fst, A a.snd) := rfl

end Diagonal

local notation "μ[" g "]" => physicalVolume g

omit [I.Boundaryless] in
private theorem re_apply_ae (g : SmoothRiemannianMetric I M) (f : ComplexL2 g) :
    ⇑(physicalRe g f) =ᵐ[μ[g]] (fun x => (f x).re) :=
  Complex.reCLM.coeFn_compLpL f

omit [I.Boundaryless] in
private theorem im_apply_ae (g : SmoothRiemannianMetric I M) (f : ComplexL2 g) :
    ⇑(physicalIm g f) =ᵐ[μ[g]] (fun x => (f x).im) :=
  Complex.imCLM.coeFn_compLpL f

omit [I.Boundaryless] in
private theorem ofReal_ae (g : SmoothRiemannianMetric I M) (f : RealL2 g) :
    ⇑(ofRealLp g f) =ᵐ[μ[g]] (fun x => ((f x : ℝ) : ℂ)) :=
  Complex.ofRealCLM.coeFn_compLpL f

omit [I.Boundaryless] in
private theorem physical_ext (g : SmoothRiemannianMetric I M) {f h : ComplexL2 g}
    (hre : physicalRe g f = physicalRe g h) (him : physicalIm g f = physicalIm g h) :
    f = h := by
  apply Lp.ext
  filter_upwards [re_apply_ae g f, re_apply_ae g h, im_apply_ae g f, im_apply_ae g h]
    with x hfr hhr hfi hhi
  apply Complex.ext
  · rw [← hfr, ← hhr, hre]
  · rw [← hfi, ← hhi, him]

omit [I.Boundaryless] in
private theorem ofReal_components (g : SmoothRiemannianMetric I M) (f : RealL2 g) :
    physicalRe g (ofRealLp g f) = f ∧ physicalIm g (ofRealLp g f) = 0 := by
  constructor <;> apply Lp.ext
  · filter_upwards [re_apply_ae g (ofRealLp g f), ofReal_ae g f] with x hr h
    simp [hr,h]
  · filter_upwards [im_apply_ae g (ofRealLp g f), ofReal_ae g f, Lp.coeFn_zero ℝ 2 μ[g]]
      with x hi h hz
    change _ = (0 : RealL2 g) x
    rw [hi,h,hz,Complex.ofReal_im,Pi.zero_apply]

private def physicalExtend (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (A : RealL2 g →L[ℝ] RealL2 g) :
    ComplexL2 g →L[ℂ] ComplexL2 g := by
  letI : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
  let S := (tensor00ScalarL2Equiv g).toContinuousLinearEquiv
  let j := d.l2Equiv.toContinuousLinearEquiv
  exact j.toContinuousLinearMap.comp
    ((diagonal d.l2Hilbert d.l2Hilbert hd hd
      (S.symm.toContinuousLinearMap.comp (A.comp S.toContinuousLinearMap))).comp
      j.symm.toContinuousLinearMap)

private theorem physicalExtend_native (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (A : RealL2 g →L[ℝ] RealL2 g)
    (a : ComplexTensorL2 g) :
    letI : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
    let S := tensor00ScalarL2Equiv g
    physicalExtend g d hd A (d.l2Equiv a) =
      d.l2Equiv (WithLp.toLp 2 (S.symm (A (S a.fst)), S.symm (A (S a.snd)))) := by
  let : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
  let j := d.l2Equiv.toContinuousLinearEquiv
  let S := (tensor00ScalarL2Equiv g).toContinuousLinearEquiv
  change j (diagonal d.l2Hilbert d.l2Hilbert hd hd
    (S.symm.toContinuousLinearMap.comp (A.comp S.toContinuousLinearMap)) (j.symm (j a))) = _
  rw [j.symm_apply_apply, diagonal_apply]
  rfl

private theorem physicalExtend_ae (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (ha : AmbientLaws g d)
    (A : RealL2 g →L[ℝ] RealL2 g) (f : ComplexL2 g) :
    ⇑(physicalExtend g d hd A f) =ᵐ[μ[g]]
      (fun x => Complex.mk (A (physicalRe g f) x) (A (physicalIm g f) x)) := by
  let : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
  let e := d.l2Equiv
  let S := tensor00ScalarL2Equiv g
  have he : physicalExtend g d hd A f =
      e (WithLp.toLp 2 (S.symm (A (S (e.symm f).fst)), S.symm (A (S (e.symm f).snd)))) := by
    conv_lhs => rw [← e.apply_symm_apply f]
    exact physicalExtend_native g d hd A (e.symm f)
  rw [he]
  have hh := ha.1
    (WithLp.toLp 2 (S.symm (A (S (e.symm f).fst)), S.symm (A (S (e.symm f).snd))))
  change ⇑(e _) =ᵐ[μ[g]] (fun x =>
    Complex.mk (S (S.symm (A (S (e.symm f).fst))) x)
      (S (S.symm (A (S (e.symm f).snd))) x)) at hh
  have hSre : S (e.symm f).fst = physicalRe g f := by
    calc
      S (e.symm f).fst = S (S.symm (physicalRe g f)) := congrArg S (ha.2.2.1 f).1
      _ = _ := S.apply_symm_apply _
  have hSim : S (e.symm f).snd = physicalIm g f := by
    calc
      S (e.symm f).snd = S (S.symm (physicalIm g f)) := congrArg S (ha.2.2.1 f).2
      _ = _ := S.apply_symm_apply _
  exact hh.trans (Filter.Eventually.of_forall fun x => by
    rw [S.apply_symm_apply, S.apply_symm_apply,hSre,hSim])

private theorem physicalExtend_components (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (ha : AmbientLaws g d)
    (A : RealL2 g →L[ℝ] RealL2 g) (f : ComplexL2 g) :
    physicalRe g (physicalExtend g d hd A f) = A (physicalRe g f) ∧
      physicalIm g (physicalExtend g d hd A f) = A (physicalIm g f) := by
  constructor <;> apply Lp.ext
  · filter_upwards [re_apply_ae g (physicalExtend g d hd A f),
      physicalExtend_ae g d hd ha A f] with x hr h
    exact hr.trans (congrArg Complex.re h)
  · filter_upwards [im_apply_ae g (physicalExtend g d hd A f),
      physicalExtend_ae g d hd ha A f] with x hi h
    exact hi.trans (congrArg Complex.im h)

private theorem physicalExtend_bound (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (A : RealL2 g →L[ℝ] RealL2 g) :
    ‖physicalExtend g d hd A‖ ≤ ‖A‖ := by
  let : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  obtain ⟨a, rfl⟩ := d.l2Equiv.surjective f
  rw [physicalExtend_native, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.norm_map]
  apply add_le_add
  · rw [← mul_pow]
    simpa only [LinearIsometryEquiv.norm_map] using
      pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (tensor00ScalarL2Equiv g a.fst)) 2
  · rw [← mul_pow]
    simpa only [LinearIsometryEquiv.norm_map] using
      pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (tensor00ScalarL2Equiv g a.snd)) 2

private theorem physicalExtend_laws (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (ha : AmbientLaws g d) :
    CanonicalComplexificationLaws g d (physicalExtend g d hd) := by
  let B := physicalExtend g d hd
  let c := physicalExtend_components g d hd ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    refine ⟨⟨c A, physicalExtend_ae g d hd ha A, ?_, physicalExtend_native g d hd A⟩,
      physicalExtend_bound g d hd A, ?_⟩
    · intro f
      apply physical_ext g
      · rw [(c A _).1, (ofReal_components g f).1, (ofReal_components g (A f)).1]
      · rw [(c A _).2, (ofReal_components g f).2, (ofReal_components g (A f)).2, map_zero]
    · intro B' h
      ext f : 1
      exact physical_ext g ((h.1 f).1.trans (c A f).1.symm)
        ((h.1 f).2.trans (c A f).2.symm)
  · ext f : 1
    exact physical_ext g (c _ f).1 (c _ f).2
  · intro A A'
    ext f : 1
    apply physical_ext g
    · simp only [ContinuousLinearMap.comp_apply, (c _ _).1]
    · simp only [ContinuousLinearMap.comp_apply, (c _ _).2]
  · intro r A
    ext f : 1
    apply physical_ext g
    · rw [(c _ _).1]
      change r • A (physicalRe g f) = physicalRe g (r • B A f)
      rw [map_smul, (c A f).1]
    · rw [(c _ _).2]
      change r • A (physicalIm g f) = physicalIm g (r • B A f)
      rw [map_smul, (c A f).2]

open DifferentialGeometry.ComplexDifferential.SNCCanonicalScalarHeat
  (heat h1Heat heatApprox tendstoUniformlyOn_heatApprox scalar_h1Heat energy_h1Heat_le heatLaws)

private abbrev FullImage (g : SmoothRiemannianMetric I M) := scalarRelativeL2Domain g univ

private def fullImage (g : SmoothRiemannianMetric I M) (f : RealL2 g) : FullImage g :=
  ⟨f, by simp only [scalarRelativeL2Domain_univ, Submodule.mem_top]⟩

private theorem fullImage_projection (g : SmoothRiemannianMetric I M) (f : RealL2 g) :
    (scalarRelativeL2Domain g univ).orthogonalProjectionOnto f = fullImage g f :=
  (scalarRelativeL2Domain g univ).orthogonalProjectionOnto_mem_subspace_eq_self
    (fullImage g f)

private theorem heat_fullImage (g : SmoothRiemannianMetric I M) (t : NNReal) (f : RealL2 g) :
    heat g t f = (scalarRelativeL2Evolution g univ t (fullImage g f) : RealL2 g) := by
  simp only [heat, ContinuousLinearMap.comp_apply, fullImage_projection]
  rfl

private theorem normalized_fullImage (g : SmoothRiemannianMetric I M) (r : ℝ)
    (hr : 0 < r) (f : RealL2 g) :
    normalizedResolvent g r hr f =
      ((r • scalarRelativeImageResolvent g univ r hr) (fullImage g f) : RealL2 g) := by
  rw [normalizedResolvent, smul_apply, smul_apply,
    Submodule.coe_smul, scalarRelativeImageResolvent_coe, scalarRelativeResolvent_univ]
  rfl

private theorem transfer_real (g : SmoothRiemannianMetric I M)
    (A : FullImage g →L[ℝ] FullImage g) (B : RealL2 g →L[ℝ] RealL2 g)
    (hB : ∀ f : RealL2 g, B f = (A (fullImage g f) : RealL2 g))
    (hp : ∀ f : FullImage g, (∀ᵐ x ∂μ[g], 0 ≤ (f : RealL2 g) x) →
      ∀ᵐ x ∂μ[g], 0 ≤ (A f : RealL2 g) x)
    (hu : ∀ f : FullImage g, (∀ᵐ x ∂μ[g], 0 ≤ (f : RealL2 g) x ∧ (f : RealL2 g) x ≤ 1) →
      ∀ᵐ x ∂μ[g], 0 ≤ (A f : RealL2 g) x ∧ (A f : RealL2 g) x ≤ 1)
    (ho : ∀ f h : FullImage g, (∀ᵐ x ∂μ[g], (f : RealL2 g) x ≤ (h : RealL2 g) x) →
      ∀ᵐ x ∂μ[g], (A f : RealL2 g) x ≤ (A h : RealL2 g) x)
    (ha : ∀ (c : NNReal) (f : FullImage g), (∀ᵐ x ∂μ[g], |(f : RealL2 g) x| ≤ (c : ℝ)) →
      ∀ᵐ x ∂μ[g], |(A f : RealL2 g) x| ≤ (c : ℝ))
    (hi : ∀ f h : FullImage g,
      eLpNorm (fun x => (A f : RealL2 g) x - (A h : RealL2 g) x) ∞ μ[g] ≤
        eLpNorm (fun x => (f : RealL2 g) x - (h : RealL2 g) x) ∞ μ[g]) :
    RealMapOrder g B ∧ RealMapBounds g B := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro f h hf
    rw [hB f, hB h]
    exact ho (fullImage g f) (fullImage g h) hf
  · intro f hf
    rw [hB f]
    exact hp (fullImage g f) hf
  · intro f hf
    rw [hB f]
    exact hu (fullImage g f) hf
  · intro c f hf
    rw [hB f]
    exact ha c (fullImage g f) hf
  · intro f h
    rw [eLpNorm_congr_ae (Lp.coeFn_sub (B f) (B h)), eLpNorm_congr_ae (Lp.coeFn_sub f h)]
    simp only [hB f, hB h]
    exact hi (fullImage g f) (fullImage g h)

private theorem real_order (g : SmoothRiemannianMetric I M) : RealOrderLaws g := by
  have sm := scalarRelativeSubMarkov g (univ : Set M)
  have hheat := heatLaws g
  refine ⟨?_, ?_, hheat.2.2.1, ?_⟩
  · intro r hr
    have h := sm.2.2.1 r hr
    have h' := transfer_real g _ _ (normalized_fullImage g r hr)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    refine ⟨⟨?_, ?_⟩, h'.2⟩
    · intro f k hf
      have hA := h'.1.1 f k hf
      filter_upwards [hA, Lp.coeFn_smul r (scalarResolvent g r hr f),
        Lp.coeFn_smul r (scalarResolvent g r hr k)] with x hx hxf hxk
      change (r • scalarResolvent g r hr f) x ≤ (r • scalarResolvent g r hr k) x at hx
      rw [hxf, hxk] at hx
      exact le_of_mul_le_mul_left hx hr
    · intro f hf
      have hA := h'.1.2 f hf
      filter_upwards [hA, Lp.coeFn_smul r (scalarResolvent g r hr f)] with x hx hxf
      change 0 ≤ (r • scalarResolvent g r hr f) x at hx
      rw [hxf] at hx
      exact nonneg_of_mul_nonneg_right hx hr
  · intro t
    have h := sm.2.2.2.2.1 t
    exact transfer_real g _ _ (heat_fullImage g t)
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  · intro s t f
    rw [heat_fullImage, heat_fullImage, heat_fullImage]
    have h := congrArg (fun A : FullImage g →L[ℝ] FullImage g => A (fullImage g f))
      (scalarRelativeL2Evolution_add g (univ : Set M) s t)
    change _ = scalarRelativeL2Evolution g univ s
      (scalarRelativeL2Evolution g univ t (fullImage g f)) at h
    exact congrArg Subtype.val h

private theorem heatApprox_symmetric (g : SmoothRiemannianMetric I M)
    (r : ℝ) (hr : 0 < r) (t : NNReal) (f h : RealL2 g) :
    ⟪heatApprox g r hr t f, h⟫_ℝ = ⟪f, heatApprox g r hr t h⟫_ℝ := by
  let K := FullImage g
  let R := scalarRelativeImageResolvent g (univ : Set M) r hr
  have hR : IsSelfAdjoint R := ContinuousLinearMap.isSelfAdjoint_iff'.2
    (scalarRelativeImageResolvent_adjoint g univ r hr)
  have hId : IsSelfAdjoint (ContinuousLinearMap.id ℝ K) := by
    change IsSelfAdjoint (1 : K →L[ℝ] K)
    exact IsSelfAdjoint.one _
  have hE : IsSelfAdjoint (scalarRelativeL2BoundedEvolution g (univ : Set M) r hr t) :=
    (IsSelfAdjoint.smul
      (IsSelfAdjoint.all (-(t : ℝ)))
      ((IsSelfAdjoint.all r).smul (hId.sub ((IsSelfAdjoint.all r).smul hR)))).exp
  have hV := (ContinuousLinearMap.eq_adjoint_iff _ _).mp
    (ContinuousLinearMap.isSelfAdjoint_iff'.mp hE).symm
    (fullImage g f) (fullImage g h)
  simp only [heatApprox, ContinuousLinearMap.comp_apply, fullImage_projection]
  change ⟪(scalarRelativeL2BoundedEvolution g univ r hr t (fullImage g f) : RealL2 g), h⟫_ℝ =
    ⟪f, (scalarRelativeL2BoundedEvolution g univ r hr t (fullImage g h) : RealL2 g)⟫_ℝ
  exact hV

private theorem heat_adjoint (g : SmoothRiemannianMetric I M) (t : NNReal) :
    (heat g t).adjoint = heat g t := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f h
  have hf := (tendstoUniformlyOn_heatApprox g f t).tendsto_at (mem_Iic.mpr le_rfl)
  have hh := (tendstoUniformlyOn_heatApprox g h t).tendsto_at (mem_Iic.mpr le_rfl)
  have hf' := hf.inner (𝕜 := ℝ) (y := h) tendsto_const_nhds
  have hh' := (tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) hh
  exact tendsto_nhds_unique hf' (hh'.congr fun r =>
    (heatApprox_symmetric g r r.property t f h).symm)

private def componentPair (g : SmoothRiemannianMetric I M) (f : ComplexL2 g) :=
  WithLp.toLp 2 (physicalRe g f, physicalIm g f)

private theorem physical_inner (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (ha : AmbientLaws g d)
    (f h : ComplexL2 g) :
    ⟪f,h⟫_ℂ = extendPairing (fun a b : RealL2 g => ⟪a,b⟫_ℝ)
      (componentPair g f) (componentPair g h) := by
  let : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
  let j := d.l2Equiv
  let S := tensor00ScalarL2Equiv g
  have hs : ∀ f : ComplexL2 g,
      (j.symm f).fst = S.symm (physicalRe g f) ∧
        (j.symm f).snd = S.symm (physicalIm g f) := ha.2.2.1
  calc
    ⟪f,h⟫_ℂ = ⟪j.symm f,j.symm h⟫_ℂ := (j.symm.inner_map_map f h).symm
    _ = _ := by
      rw [hd.2.1]
      simp only [extendPairing, componentPair, WithLp.toLp_fst, WithLp.toLp_snd,
        (hs f).1, (hs f).2, (hs h).1, (hs h).2, LinearIsometryEquiv.inner_map_map]

private theorem physicalExtend_adjoint (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (ha : AmbientLaws g d)
    (A : RealL2 g →L[ℝ] RealL2 g) :
    (physicalExtend g d hd A).adjoint = physicalExtend g d hd A.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f h
  rw [physical_inner g d hd ha, physical_inner g d hd ha]
  simp only [extendPairing, componentPair, WithLp.toLp_fst, WithLp.toLp_snd,
    (physicalExtend_components g d hd ha _ _).1, (physicalExtend_components g d hd ha _ _).2,
    ContinuousLinearMap.adjoint_inner_left]

omit [I.Boundaryless] in
private theorem conj_apply_ae (g : SmoothRiemannianMetric I M) (f : ComplexL2 g) :
    ⇑(conjLp g f) =ᵐ[μ[g]] (fun x => star (f x)) :=
  (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap).coeFn_compLpL f

omit [I.Boundaryless] in
private theorem conj_components (g : SmoothRiemannianMetric I M) (f : ComplexL2 g) :
    physicalRe g (conjLp g f) = physicalRe g f ∧
      physicalIm g (conjLp g f) = -physicalIm g f := by
  constructor <;> apply Lp.ext
  · filter_upwards [conj_apply_ae g f, re_apply_ae g (conjLp g f),
      re_apply_ae g f] with x hz ha hf
    simp only [ha, hz, hf, Complex.star_def, Complex.conj_re]
  · filter_upwards [conj_apply_ae g f, im_apply_ae g (conjLp g f),
      im_apply_ae g f,Lp.coeFn_neg (physicalIm g f)] with x hz ha hf hn
    rw [ha,hz,hn]
    simp only [Complex.star_def, Complex.conj_im, Pi.neg_apply, hf]

private theorem complex_adjoint (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (ha : AmbientLaws g d) :
    ComplexAdjointLaws g (physicalExtend g d hd) := by
  let B := physicalExtend g d hd
  let c := physicalExtend_components g d hd ha
  refine ⟨conj_apply_ae g, ?_, physicalExtend_adjoint g d hd ha, ?_, ?_⟩
  · intro A f
    apply physical_ext g
    · rw [(c A _).1, (conj_components g f).1, (conj_components g (B A f)).1, (c A f).1]
    · rw [(c A _).2, (conj_components g f).2, (conj_components g (B A f)).2, (c A f).2, map_neg]
  · intro r hr
    have hR : IsSelfAdjoint (scalarResolvent g r hr) :=
      ContinuousLinearMap.isSelfAdjoint_iff'.2 (scalarResolvent_adjoint g r hr)
    have hN : IsSelfAdjoint (normalizedResolvent g r hr) := (IsSelfAdjoint.all r).smul hR
    exact ⟨(physicalExtend_adjoint g d hd ha _).trans (congrArg B hR.star_eq),
      (physicalExtend_adjoint g d hd ha _).trans (congrArg B hN.star_eq)⟩
  · intro t
    exact (physicalExtend_adjoint g d hd ha _).trans (congrArg B (heat_adjoint g t))

omit [I.Boundaryless] in
private theorem modulus_ae (g : SmoothRiemannianMetric I M) (f : ComplexL2 g) :
    ⇑(modulusLp g f) =ᵐ[μ[g]] (fun x => ‖f x‖) := MemLp.coeFn_toLp _

private theorem norm_le_of_unit_re {w : ℂ} {c : ℝ}
    (h : ∀ a : Metric.sphere (0 : ℂ) 1, (star (a : ℂ) * w).re ≤ c) : ‖w‖ ≤ c := by
  obtain ⟨a, ha, hw⟩ := Complex.exists_norm_mul_eq_self w
  let a' : Metric.sphere (0 : ℂ) 1 := ⟨a, by simpa only [Metric.mem_sphere, dist_zero_right]⟩
  have hnorm : star a * a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha]
    norm_num
  have hh := h a'
  change (star a * w).re ≤ c at hh
  rwa [← hw, ← mul_assoc, hnorm, one_mul, Complex.ofReal_re] at hh

private theorem physical_modulus (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (ha : AmbientLaws g d)
    (A : RealL2 g →L[ℝ] RealL2 g) (hA : RealMapOrder g A) (f : ComplexL2 g) :
    ∀ᵐ x ∂μ[g], ‖physicalExtend g d hd A f x‖ ≤ A (modulusLp g f) x := by
  let U := Metric.sphere (0 : ℂ) 1
  obtain ⟨s, hs, hdense⟩ := TopologicalSpace.exists_countable_dense U
  let : Countable s := hs.to_subtype
  let B := physicalExtend g d hd A
  have hdirection (a : U) :
      ∀ᵐ x ∂μ[g], (star (a : ℂ) * B f x).re ≤ A (modulusLp g f) x := by
    have hunit : ‖(a : ℂ)‖ = 1 := by
      simpa only [U, Metric.mem_sphere, dist_zero_right] using a.property
    let z := star (a : ℂ)
    have hz : ‖z‖ = 1 := by simpa only [z, Complex.star_def, Complex.norm_conj] using hunit
    have hinput : ∀ᵐ x ∂μ[g], physicalRe g (z • f) x ≤ modulusLp g f x := by
      filter_upwards [re_apply_ae g (z • f), Lp.coeFn_smul z f, modulus_ae g f]
        with x hre hsm hm
      rw [hre,hsm,hm]
      change (z * f x).re ≤ ‖f x‖
      calc
        _ ≤ ‖z * f x‖ := Complex.re_le_norm _
        _ = _ := by rw [Complex.norm_mul,hz,one_mul]
    have hpos := hA.1 _ _ hinput
    rw [← (physicalExtend_components g d hd ha A (z • f)).1, map_smul] at hpos
    filter_upwards [hpos, re_apply_ae g (z • B f), Lp.coeFn_smul z (B f)] with x hp hr hz'
    rw [hr,hz'] at hp
    exact hp
  have hs' : ∀ᵐ x ∂μ[g], ∀ a : s, (star ((a : U) : ℂ) * B f x).re ≤ A (modulusLp g f) x :=
    ae_all_iff.mpr (fun a => hdirection (a : U))
  filter_upwards [hs'] with x hx
  apply norm_le_of_unit_re
  intro a
  have hc : IsClosed {b : U | (star (b : ℂ) * B f x).re ≤ A (modulusLp g f) x} :=
    isClosed_le (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp continuous_subtype_val).mul_const _)) continuous_const
  exact hdense.induction (fun b hb => hx ⟨b,hb⟩) hc a

private theorem complex_signed_bound (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (ha : AmbientLaws g d)
    (A : RealL2 g →L[ℝ] RealL2 g) (hor : RealMapOrder g A) (hb : RealMapBounds g A)
    (c : NNReal) (f : ComplexL2 g) (hf : ∀ᵐ x ∂μ[g], ‖f x‖ ≤ (c : ℝ)) :
    ∀ᵐ x ∂μ[g], ‖physicalExtend g d hd A f x‖ ≤ (c : ℝ) := by
  have hm : ∀ᵐ x ∂μ[g], |modulusLp g f x| ≤ (c : ℝ) := by
    filter_upwards [modulus_ae g f,hf] with x h hm
    rw [h,abs_of_nonneg (norm_nonneg _)]
    exact hm
  filter_upwards [physical_modulus g d hd ha A hor f, hb.2.1 c _ hm] with x h₁ h₂
  exact h₁.trans ((le_abs_self _).trans h₂)

private theorem normalized_order (g : SmoothRiemannianMetric I M) (r : ℝ) (hr : 0 < r)
    (h : RealMapOrder g (scalarResolvent g r hr)) :
    RealMapOrder g (normalizedResolvent g r hr) := by
  constructor
  · intro f k hf
    filter_upwards [h.1 f k hf, Lp.coeFn_smul r (scalarResolvent g r hr f),
      Lp.coeFn_smul r (scalarResolvent g r hr k)] with x hx hf' hk'
    change (r • scalarResolvent g r hr f) x ≤ (r • scalarResolvent g r hr k) x
    rw [hf',hk']
    exact mul_le_mul_of_nonneg_left hx hr.le
  · intro f hf
    filter_upwards [h.2 f hf,Lp.coeFn_smul r (scalarResolvent g r hr f)] with x hx h'
    change 0 ≤ (r • scalarResolvent g r hr f) x
    rw [h']
    exact mul_nonneg hr.le hx

private theorem complex_modulus_laws (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hd : HilbertComplexificationLaws d.l2Hilbert) (ha : AmbientLaws g d) :
    ComplexModulusLaws g (physicalExtend g d hd) := by
  have h := real_order g
  have hh := physicalExtend_laws g d hd ha
  refine ⟨modulus_ae g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact physical_modulus g d hd ha _ (h.1 r hr).1
  · intro r hr
    exact physical_modulus g d hd ha _ (normalized_order g r hr (h.1 r hr).1)
  · intro t
    exact physical_modulus g d hd ha _ (h.2.1 t).1
  · intro r hr
    exact complex_signed_bound g d hd ha _ (normalized_order g r hr (h.1 r hr).1) (h.1 r hr).2
  · intro t
    exact complex_signed_bound g d hd ha _ (h.2.1 t).1 (h.2.1 t).2
  · intro f
    have hzero : heat g 0 = ContinuousLinearMap.id ℝ (RealL2 g) :=
      ContinuousLinearMap.ext (h.2.2.1)
    change physicalExtend g d hd (heat g 0) f = f
    rw [hzero,hh.2.1]
    rfl
  · intro s t f
    have hadd : heat g (s + t) = (heat g s).comp (heat g t) :=
      ContinuousLinearMap.ext (h.2.2.2 s t)
    change physicalExtend g d hd (heat g (s+t)) f =
      physicalExtend g d hd (heat g s) (physicalExtend g d hd (heat g t) f)
    rw [hadd,hh.2.2.1]
    rfl

private def complexSolve (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hl : HilbertComplexificationLaws d.l2Hilbert)
    (hh : HilbertComplexificationLaws d.h1Hilbert) : ComplexSolve g d := by
  letI : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
  letI : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  intro r hr
  exact (diagonal d.l2Hilbert d.h1Hilbert hl hh
    ((scalarVariationalSolution g r hr).comp
      (tensor00ScalarL2Equiv g).toContinuousLinearEquiv.toContinuousLinearMap)).comp
    d.l2Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem complexSolve_apply (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hl : HilbertComplexificationLaws d.l2Hilbert)
    (hh : HilbertComplexificationLaws d.h1Hilbert) (ha : AmbientLaws g d)
    (r : ℝ) (hr : 0 < r) (f : ComplexL2 g) :
    complexSolve g d hl hh r hr f = WithLp.toLp 2
      (scalarVariationalSolution g r hr (physicalRe g f),
        scalarVariationalSolution g r hr (physicalIm g f)) := by
  let : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
  let : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  let j := d.l2Equiv
  let S := tensor00ScalarL2Equiv g
  change WithLp.toLp 2
    (scalarVariationalSolution g r hr (S (j.symm f).fst),
      scalarVariationalSolution g r hr (S (j.symm f).snd)) = _
  rw [(ha.2.2.1 f).1, (ha.2.2.1 f).2]
  rw [show S = tensor00ScalarL2Equiv g from rfl]
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

private def complexH1Heat (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hh : HilbertComplexificationLaws d.h1Hilbert) : ComplexFormHeat g d := by
  letI : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  intro t
  exact diagonal d.h1Hilbert d.h1Hilbert hh hh (h1Heat g t)

private theorem realize_components (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hR : RealizationLaws g d) (a : ComplexTensorH1 g) :
    componentPair g (d.realize a) =
      WithLp.toLp 2 (scalarH1ToL2 g a.fst, scalarH1ToL2 g a.snd) := by
  have h := hR.2.2 a
  unfold componentPair
  rw [h.2.1, h.2.2]

private theorem shifted_equation (g : SmoothRiemannianMetric I M)
    (d : FormData g) (hl : HilbertComplexificationLaws d.l2Hilbert)
    (hh : HilbertComplexificationLaws d.h1Hilbert) (ha : AmbientLaws g d)
    (hR : RealizationLaws g d) (hE : EnergyLaws g d) (r : ℝ) (hr : 0 < r)
    (f : ComplexL2 g) (a : ComplexTensorH1 g) :
    a = complexSolve g d hl hh r hr f ↔ ∀ b : ComplexTensorH1 g,
      d.energy a b + (r : ℂ) * ⟪d.realize a, d.realize b⟫_ℂ = ⟪f, d.realize b⟫_ℂ := by
  let J := scalarH1ToL2 g
  have hcoeff (v w : TensorH1Compl g 0 0) :
      (d.energy a (WithLp.toLp 2 (v,w)) +
        (r : ℂ) * ⟪d.realize a, d.realize (WithLp.toLp 2 (v,w))⟫_ℂ =
        ⟪f, d.realize (WithLp.toLp 2 (v,w))⟫_ℂ) →
      scalarMinimalEnergy g a.fst v + scalarMinimalEnergy g a.snd w +
        r * (⟪J a.fst, J v⟫_ℝ + ⟪J a.snd, J w⟫_ℝ) =
        ⟪physicalRe g f, J v⟫_ℝ + ⟪physicalIm g f, J w⟫_ℝ := by
    intro he
    rw [hE.1, physical_inner g d hl ha, physical_inner g d hl ha,
      realize_components g d hR a, realize_components g d hR] at he
    have hb := congrArg Complex.re he
    simpa only [extendPairing, componentPair, WithLp.toLp_fst, WithLp.toLp_snd,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hb
  constructor
  · rintro rfl b
    rw [hE.1, physical_inner g d hl ha, physical_inner g d hl ha,
      realize_components g d hR, realize_components g d hR, complexSolve_apply g d hl hh ha]
    simp only [extendPairing, componentPair, WithLp.toLp_fst, WithLp.toLp_snd]
    have hrr := scalarVariationalSolution_spec g r hr (physicalRe g f) b.fst
    have hii := scalarVariationalSolution_spec g r hr (physicalIm g f) b.snd
    have hri := scalarVariationalSolution_spec g r hr (physicalRe g f) b.snd
    have hir := scalarVariationalSolution_spec g r hr (physicalIm g f) b.fst
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      linarith [hrr, hii]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      linarith [hri, hir]
  · intro h
    rw [complexSolve_apply g d hl hh ha]
    apply pair_ext
    · apply (scalarVariationalSolution_eq_iff g r hr (physicalRe g f) a.fst).mpr
      intro b
      have h' := hcoeff b 0 (h (WithLp.toLp 2 (b,0)))
      simpa only [map_zero, inner_zero_right, add_zero] using h'
    · apply (scalarVariationalSolution_eq_iff g r hr (physicalIm g f) a.snd).mpr
      intro b
      have h' := hcoeff 0 b (h (WithLp.toLp 2 (0,b)))
      simpa only [map_zero, inner_zero_right, zero_add] using h'

private theorem complex_form_laws (g : SmoothRiemannianMetric I M) (d : FormData g)
    (hl : HilbertComplexificationLaws d.l2Hilbert)
    (hh : HilbertComplexificationLaws d.h1Hilbert) (ha : AmbientLaws g d)
    (hR : RealizationLaws g d) (hE : EnergyLaws g d) :
    ComplexClosedFormOperatorLaws g d (physicalExtend g d hl) := by
  let : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  let V := complexSolve g d hl hh
  let U := complexH1Heat g d hh
  let B := physicalExtend g d hl
  have hc (A : RealL2 g →L[ℝ] RealL2 g) (f : ComplexL2 g) :=
    physicalExtend_components g d hl ha A f
  have hu (t : NNReal) (a : ComplexTensorH1 g) :
      U t a = WithLp.toLp 2 (h1Heat g t a.fst,h1Heat g t a.snd) := rfl
  have hUV (t : NNReal) (a : ComplexTensorH1 g) :
      d.realize (U t a) = B (heat g t) (d.realize a) := by
    have h := hR.2.2 a
    have h' := hR.2.2 (U t a)
    apply physical_ext g
    · rw [(hc _ _).1, h.2.1, h'.2.1, hu]
      exact scalar_h1Heat g a.fst t
    · rw [(hc _ _).2, h.2.2, h'.2.2, hu]
      exact scalar_h1Heat g a.snd t
  refine ⟨V, U, complexSolve_apply g d hl hh ha, shifted_equation g d hl hh ha hR hE,
    ?_, hu, ?_, ?_, ?_, ?_⟩
  · intro r hr
    ext f : 1
    change d.realize (V r hr f) = B (scalarResolvent g r hr) f
    have h := hR.2.2 (V r hr f)
    apply physical_ext g
    · rw [(hc _ _).1, h.2.1, complexSolve_apply g d hl hh ha]
      rfl
    · rw [(hc _ _).2, h.2.2, complexSolve_apply g d hl hh ha]
      rfl
  · intro t
    exact ContinuousLinearMap.ext (hUV t)
  · intro a
    apply hR.1
    rw [hUV]
    exact (complex_modulus_laws g d hl ha).2.2.2.2.2.2.1 _
  · intro s t a
    apply hR.1
    rw [hUV,hUV,hUV]
    exact (complex_modulus_laws g d hl ha).2.2.2.2.2.2.2 _ _ _
  · intro a s t hst
    rw [hE.1,hE.1]
    change scalarMinimalEnergy g (h1Heat g t a.fst) (h1Heat g t a.fst) +
      scalarMinimalEnergy g (h1Heat g t a.snd) (h1Heat g t a.snd) ≤
      scalarMinimalEnergy g (h1Heat g s a.fst) (h1Heat g s a.fst) +
      scalarMinimalEnergy g (h1Heat g s a.snd) (h1Heat g s a.snd)
    exact add_le_add (energy_h1Heat_le g a.fst s t hst) (energy_h1Heat_le g a.snd s t hst)

/-- The exact named real heat and variational resolvents, their unique physical
complexification, and their canonical lifts to the accepted complex closed form. -/
theorem staticScalarOrder : StaticScalarOrderFullProp (I := I) (M := M) := by
  intro g
  obtain ⟨d, hd⟩ := complexScalarPhysicalForm (I := I) (M := M) g
  obtain ⟨hl, hh, ha, hR, hE, hc⟩ := hd
  exact ⟨d, physicalExtend g d hl, ⟨hl,hh,ha,hR,hE,hc⟩, real_order g,
    physicalExtend_laws g d hl ha, complex_modulus_laws g d hl ha,
    complex_adjoint g d hl ha, complex_form_laws g d hl hh ha hR hE⟩

/-- The complete static scalar order result in the original native context. -/
theorem nativeStaticScalarOrder : NativeStaticScalarOrderFullProp.{uE,uH,uM} := by
  intro E' _ _ _ H' _ I' M' _ _ _ _ _ _
  exact staticScalarOrder (I := I') (M := M')


end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ScalarOrder
