/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.ScalarCompletionEquiv
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Module

/-!
# Native complex scalar minimal form

The complex scalar action and inner products are constructed witnesses on
the inherited ℓ² norms of two copies of each actual real completion.
-/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ComplexScalar

open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

universe uE uH uM uV

section Contract

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The physical manifold uses its native Borel measurable structure. -/
local instance manifoldBorelMeasure : MeasurableSpace M := borel M

/-- The local measurable structure is exactly the native Borel structure. -/
local instance manifoldBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The normed carrier used to construct the Hilbert complexification of a real space. -/
abbrev TwoCopies (V : Type uV) := WithLp 2 (V × V)

/-- Actual real and imaginary component mixing for the complex scalar action. -/
def complexAction {V : Type uV} [AddCommGroup V] [Module ℝ V]
    (z : ℂ) (a : TwoCopies V) : TwoCopies V :=
  WithLp.toLp 2 (z.re • a.fst - z.im • a.snd, z.im • a.fst + z.re • a.snd)

/-- Conjugate-first extension of a real bilinear pairing. -/
def extendPairing {V : Type uV} (B : V → V → ℝ) (a b : TwoCopies V) : ℂ :=
  Complex.mk (B a.fst b.fst + B a.snd b.snd)
    (B a.fst b.snd - B a.snd b.fst)

/-- This dictionary uses the fixed two-component normed group. The equations
pin its complex module action and its inner product on all pairs. -/
def HilbertComplexificationLaws {V : Type uV} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (h : InnerProductSpace ℂ (TwoCopies V)) : Prop :=
  letI : InnerProductSpace ℂ (TwoCopies V) := h
  (∀ (z : ℂ) (a : TwoCopies V), z • a = complexAction z a) ∧
    (∀ a b, ⟪a, b⟫_ℂ = extendPairing (fun v w : V => ⟪v, w⟫_ℝ) a b) ∧
    (∀ a : TwoCopies V, ‖a‖ ^ 2 = ‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2)

/-- A complete real Hilbert space has a complex Hilbert structure on its
fixed two-copy norm. Both the complex dictionary and its laws are outputs. -/
def HilbertComplexificationFullProp : Prop :=
  ∀ (V : Type uV) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
    ∃ h : InnerProductSpace ℂ (TwoCopies V),
      HilbertComplexificationLaws h ∧ CompleteSpace (TwoCopies V)

/-- The unchanged physical volume at the original real metric. -/
abbrev physicalVolume (g : SmoothRiemannianMetric I M) : Measure M :=
  riemannianVolumeMeasure I M g

/-- Physical complex scalar L² on the actual manifold measure. -/
abbrev PhysicalL2 (g : SmoothRiemannianMetric I M) :=
  Lp ℂ 2 (physicalVolume g)

/-- The ambient complexification uses the native rank-zero tensor completion. -/
abbrev ComplexTensorL2 (g : SmoothRiemannianMetric I M) :=
  TwoCopies (TensorL2 (I := I) (M := M) 0 0 g)

/-- The minimal form carrier uses the native real rank-zero H¹ completion. -/
abbrev ComplexTensorH1 (g : SmoothRiemannianMetric I M) :=
  TwoCopies (TensorH1Compl g 0 0)

/-- Actual compactly supported smooth complex functions on the original manifold. -/
abbrev SmoothComplexCore (I : ModelWithCorners ℝ E H) (M : Type uM)
    [TopologicalSpace M] [ChartedSpace H M] :=
  {f : M → ℂ // ContMDiff I 𝓘(ℝ, ℂ) ∞ f ∧ HasCompactSupport f}

/-- The native real compact core lift used in each component. -/
def realCoreLift (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    TensorH1Compl g 0 0 :=
  smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hc⟩

/-- The two coordinate functions of a complex core test. -/
def coreRe (f : SmoothComplexCore I M) : M → ℝ := fun x => (f.val x).re

/-- The imaginary coordinate of a complex core test. -/
def coreIm (f : SmoothComplexCore I M) : M → ℝ := fun x => (f.val x).im

/-- Pointwise real metric pairing of the two actual smooth gradients. -/
def coreGradientPair (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M) : ℝ :=
  g.inner x (gradFun g f x) (gradFun g h x)

/-- The physical conjugate-first complex gradient pairing on smooth tests. -/
def coreComplexGradientPair (g : SmoothRiemannianMetric I M)
    (f h : SmoothComplexCore I M) (x : M) : ℂ :=
  Complex.mk
    (coreGradientPair g (coreRe f) (coreRe h) x + coreGradientPair g (coreIm f) (coreIm h) x)
    (coreGradientPair g (coreRe f) (coreIm h) x - coreGradientPair g (coreIm f) (coreRe h) x)

/-- The actual physical real component on complex L². -/
def physicalRe (g : SmoothRiemannianMetric I M) :
    PhysicalL2 g →L[ℝ] Lp ℝ 2 (physicalVolume g) :=
  Complex.reCLM.compLpL 2 (physicalVolume g)

/-- The actual physical imaginary component on complex L². -/
def physicalIm (g : SmoothRiemannianMetric I M) :
    PhysicalL2 g →L[ℝ] Lp ℝ 2 (physicalVolume g) :=
  Complex.imCLM.compLpL 2 (physicalVolume g)

/-- The dictionaries, maps, form, and core realization that the producer
constructs for the original metric. No property of these witnesses is assumed. -/
structure FormData (g : SmoothRiemannianMetric I M) where
  /-- The complex Hilbert dictionary on the ambient paired real tensor carrier. -/
  l2Hilbert : InnerProductSpace ℂ (ComplexTensorL2 g)
  /-- The complex Hilbert dictionary on the paired real form domain. -/
  h1Hilbert : InnerProductSpace ℂ (ComplexTensorH1 g)
  /-- The whole ambient complex-linear isometric equivalence. -/
  l2Equiv :
    letI : InnerProductSpace ℂ (ComplexTensorL2 g) := l2Hilbert
    ComplexTensorL2 g ≃ₗᵢ[ℂ] PhysicalL2 g
  /-- The continuous complex-linear realization on physical scalar L². -/
  realize :
    letI : InnerProductSpace ℂ (ComplexTensorH1 g) := h1Hilbert
    ComplexTensorH1 g →L[ℂ] PhysicalL2 g
  /-- The continuous conjugate-first scalar energy on the form domain. -/
  energy :
    letI : InnerProductSpace ℂ (ComplexTensorH1 g) := h1Hilbert
    ComplexTensorH1 g →L⋆[ℂ] ComplexTensorH1 g →L[ℂ] ℂ
  /-- The realization of a genuine compact smooth complex test in the form domain. -/
  compactLift : SmoothComplexCore I M → ComplexTensorH1 g

/-- The ambient equivalence has the fixed real and imaginary realizations,
the physical inner product, and the physical norm on all vectors. -/
def AmbientLaws (g : SmoothRiemannianMetric I M) (d : FormData g) : Prop :=
  letI : InnerProductSpace ℂ (ComplexTensorL2 g) := d.l2Hilbert
  let S := tensor00ScalarL2Equiv g
  (∀ a : ComplexTensorL2 g,
    (⇑(d.l2Equiv a)) =ᵐ[physicalVolume g]
      (fun x => Complex.mk (S a.fst x) (S a.snd x))) ∧
  (∀ a b : SmoothCcTensor g 0 0,
    let z := WithLp.toLp 2 (SmoothCcTensor.toL2 a, SmoothCcTensor.toL2 b)
    (⇑(d.l2Equiv z)) =ᵐ[physicalVolume g]
      (fun x => Complex.mk (TensorRSField.scalar0 a.toSection x)
        (TensorRSField.scalar0 b.toSection x))) ∧
  (∀ v : PhysicalL2 g,
    (d.l2Equiv.symm v).fst = S.symm (physicalRe g v) ∧
    (d.l2Equiv.symm v).snd = S.symm (physicalIm g v)) ∧
  Function.Surjective d.l2Equiv ∧
  (∀ a : ComplexTensorL2 g,
    ‖d.l2Equiv a‖ ^ 2 = ‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2 ∧
    Integrable (fun x => ‖d.l2Equiv a x‖ ^ 2) (physicalVolume g) ∧
    ‖d.l2Equiv a‖ ^ 2 = (∫ x, ‖d.l2Equiv a x‖ ^ 2 ∂physicalVolume g)) ∧
  (∀ a b : ComplexTensorL2 g,
    Integrable (fun x => star (d.l2Equiv a x) * d.l2Equiv b x) (physicalVolume g) ∧
    ⟪a, b⟫_ℂ = (∫ x, star (d.l2Equiv a x) * d.l2Equiv b x ∂physicalVolume g))

/-- The H¹ realization is the physical complexification of the actual native
real scalar injection, on the complete domain. -/
def RealizationLaws (g : SmoothRiemannianMetric I M) (d : FormData g) : Prop :=
  letI : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  let j := scalarH1ToL2 g
  Function.Injective d.realize ∧ DenseRange d.realize ∧
  (∀ a : ComplexTensorH1 g,
    (⇑(d.realize a)) =ᵐ[physicalVolume g] (fun x => Complex.mk (j a.fst x) (j a.snd x)) ∧
    physicalRe g (d.realize a) = j a.fst ∧ physicalIm g (d.realize a) = j a.snd)

/-- The form extends the actual real energy conjugate-linearly in the first
argument. Its graph norm is the existing complete H¹ norm. -/
def EnergyLaws (g : SmoothRiemannianMetric I M) (d : FormData g) : Prop :=
  letI : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  (∀ a b : ComplexTensorH1 g, d.energy a b = extendPairing
    (fun v w => scalarMinimalEnergy g v w) a b) ∧
  (∀ a b : ComplexTensorH1 g, d.energy b a = star (d.energy a b)) ∧
  (∀ a : ComplexTensorH1 g, (d.energy a a).im = 0 ∧ 0 ≤ (d.energy a a).re ∧
    ‖a‖ ^ 2 = ‖d.realize a‖ ^ 2 + (d.energy a a).re) ∧
  (∀ (a : ℕ → ComplexTensorH1 g) (v : PhysicalL2 g),
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖d.realize (a m - a n)‖ ^ 2 + (d.energy (a m - a n) (a m - a n)).re < ε) →
    Tendsto (fun n => d.realize (a n)) atTop (𝓝 v) →
    ∃ b : ComplexTensorH1 g, d.realize b = v ∧ Tendsto a atTop (𝓝 b) ∧
      Tendsto (fun n => ‖d.realize (a n - b)‖ ^ 2 + (d.energy (a n - b) (a n - b)).re)
        atTop (𝓝 0))

/-- The actual compact core gives pointwise physical realization, the
physical gradient pairing, and dense image in the closed form norm. -/
def CompactCoreLaws (g : SmoothRiemannianMetric I M) (d : FormData g) : Prop :=
  letI : InnerProductSpace ℂ (ComplexTensorH1 g) := d.h1Hilbert
  (∀ f : SmoothComplexCore I M,
    ∃ (hr : ContMDiff I 𝓘(ℝ) ∞ (coreRe f)) (hrc : HasCompactSupport (coreRe f))
      (hi : ContMDiff I 𝓘(ℝ) ∞ (coreIm f)) (hic : HasCompactSupport (coreIm f))
      (hf : MemLp f.val 2 (physicalVolume g)),
      d.compactLift f = WithLp.toLp 2
        (realCoreLift g (coreRe f) hr hrc, realCoreLift g (coreIm f) hi hic) ∧
      d.realize (d.compactLift f) = hf.toLp f.val ∧
      (⇑(d.realize (d.compactLift f))) =ᵐ[physicalVolume g] f.val) ∧
  (∀ f h : SmoothComplexCore I M,
    Integrable (coreGradientPair g (coreRe f) (coreRe h)) (physicalVolume g) ∧
    Integrable (coreGradientPair g (coreIm f) (coreIm h)) (physicalVolume g) ∧
    Integrable (coreGradientPair g (coreRe f) (coreIm h)) (physicalVolume g) ∧
    Integrable (coreGradientPair g (coreIm f) (coreRe h)) (physicalVolume g) ∧
    Integrable (coreComplexGradientPair g f h) (physicalVolume g) ∧
    d.energy (d.compactLift f) (d.compactLift h) =
      (∫ x, coreComplexGradientPair g f h x ∂physicalVolume g)) ∧
  (∀ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f),
    ∃ h : SmoothComplexCore I M,
      h.val = (fun x => (f x : ℂ)) ∧
      d.compactLift h = WithLp.toLp 2 (realCoreLift g f hf hc, 0)) ∧
  closure (range d.compactLift) = univ

/-- All laws refer to the same form, dictionaries and canonical maps. -/
def FormLaws (g : SmoothRiemannianMetric I M) (d : FormData g) : Prop :=
  HilbertComplexificationLaws d.l2Hilbert ∧ HilbertComplexificationLaws d.h1Hilbert ∧
  AmbientLaws g d ∧ RealizationLaws g d ∧ EnergyLaws g d ∧ CompactCoreLaws g d

/-- Complete physical form contract. The only datum beyond the original geometry
is the given smooth real Riemannian metric. -/
def ComplexScalarPhysicalFormFullProp : Prop :=
  ∀ g : SmoothRiemannianMetric I M, ∃ d : FormData g, FormLaws g d

/-- Complete construction contract, including its reusable Hilbert construction. -/
def ComplexScalarPhysicalFormConstructionProp : Prop :=
  HilbertComplexificationFullProp.{uV} ∧
    ComplexScalarPhysicalFormFullProp (I := I) (M := M)

end Contract

section Hilbert

variable {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
private theorem twoCopies_ext {a b : TwoCopies V} (h₁ : a.fst = b.fst)
    (h₂ : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

@[instance_reducible]
private def complexModule : Module ℂ (TwoCopies V) where
  smul := complexAction
  one_smul a := by
    apply twoCopies_ext
    · change (1 : ℂ).re • a.fst - (1 : ℂ).im • a.snd = a.fst
      simp
    · change (1 : ℂ).im • a.fst + (1 : ℂ).re • a.snd = a.snd
      simp
  mul_smul z w a := by
    apply twoCopies_ext
    · change (z*w).re • a.fst - (z*w).im • a.snd =
        z.re • (w.re • a.fst - w.im • a.snd) - z.im • (w.im • a.fst + w.re • a.snd)
      rw [Complex.mul_re, Complex.mul_im]
      module
    · change (z*w).im • a.fst + (z*w).re • a.snd =
        z.im • (w.re • a.fst - w.im • a.snd) + z.re • (w.im • a.fst + w.re • a.snd)
      rw [Complex.mul_re, Complex.mul_im]
      module
  smul_zero z := by
    apply twoCopies_ext
    · change z.re • (0 : V) - z.im • 0 = 0
      simp
    · change z.im • (0 : V) + z.re • 0 = 0
      simp
  smul_add z a b := by
    apply twoCopies_ext
    · change z.re • (a.fst + b.fst) - z.im • (a.snd + b.snd) =
        (z.re • a.fst - z.im • a.snd) + (z.re • b.fst - z.im • b.snd)
      module
    · change z.im • (a.fst + b.fst) + z.re • (a.snd + b.snd) =
        (z.im • a.fst + z.re • a.snd) + (z.im • b.fst + z.re • b.snd)
      module
  zero_smul a := by
    apply twoCopies_ext
    · change (0 : ℂ).re • a.fst - (0 : ℂ).im • a.snd = 0
      simp
    · change (0 : ℂ).im • a.fst + (0 : ℂ).re • a.snd = 0
      simp
  add_smul z w a := by
    apply twoCopies_ext
    · change (z+w).re • a.fst - (z+w).im • a.snd =
        (z.re • a.fst - z.im • a.snd) + (w.re • a.fst - w.im • a.snd)
      rw [Complex.add_re, Complex.add_im]
      module
    · change (z+w).im • a.fst + (z+w).re • a.snd =
        (z.im • a.fst + z.re • a.snd) + (w.im • a.fst + w.re • a.snd)
      rw [Complex.add_re, Complex.add_im]
      module

private theorem complexAction_norm (z : ℂ) (a : TwoCopies V) :
    ‖complexAction z a‖ = ‖z‖ * ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Complex.sq_norm, Complex.normSq_apply,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖z.re • a.fst - z.im • a.snd‖ ^ 2 + ‖z.im • a.fst + z.re • a.snd‖ ^ 2 =
    (z.re * z.re + z.im * z.im) * (‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2)
  rw [norm_sub_sq_real, norm_add_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

@[instance_reducible]
private def complexSpace : NormedSpace ℂ (TwoCopies V) where
  toModule := complexModule
  norm_smul_le z a := (complexAction_norm z a).le

@[instance_reducible]
private def complexHilbert : InnerProductSpace ℂ (TwoCopies V) where
  toNormedSpace := complexSpace
  inner := extendPairing (fun a b : V => ⟪a,b⟫_ℝ)
  norm_sq_eq_re_inner a := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [extendPairing]
  conj_inner_symm a b := by
    apply Complex.ext
    · simp only [extendPairing, Complex.conj_re]
      rw [real_inner_comm b.fst a.fst, real_inner_comm b.snd a.snd]
    · simp only [extendPairing, Complex.conj_im]
      rw [real_inner_comm b.fst a.snd, real_inner_comm b.snd a.fst]
      ring
  add_left a b c := by
    apply Complex.ext <;> simp only [extendPairing, Complex.add_re, Complex.add_im,
      WithLp.add_fst, WithLp.add_snd, inner_add_left] <;> ring
  smul_left a b z := by
    change extendPairing (fun x y : V => ⟪x,y⟫_ℝ) (complexAction z a) b =
      conj z * extendPairing (fun x y : V => ⟪x,y⟫_ℝ) a b
    apply Complex.ext <;> simp only [extendPairing, complexAction, WithLp.toLp_fst,
      WithLp.toLp_snd, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      inner_add_left, inner_sub_left, real_inner_smul_left] <;> ring

private theorem complexHilbert_laws :
    HilbertComplexificationLaws (complexHilbert (V := V)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, WithLp.prod_norm_sq_eq_of_L2⟩

/-- The two-copy construction equips each real Hilbert space with its native complexification. -/
theorem hilbertComplexification : HilbertComplexificationFullProp.{uV} := by
  intro V _ _ _
  exact ⟨complexHilbert, complexHilbert_laws, inferInstance⟩

end Hilbert


section Physical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private def joinLp (a b : Lp ℝ 2 μ) : Lp ℂ 2 μ :=
  Complex.ofRealCLM.compLpL 2 μ a + Complex.I • Complex.ofRealCLM.compLpL 2 μ b

private theorem joinLp_ae (a b : Lp ℝ 2 μ) :
    ⇑(joinLp a b) =ᵐ[μ] fun x => Complex.mk (a x) (b x) := by
  let c := Complex.ofRealCLM.compLpL 2 μ a
  let d := Complex.ofRealCLM.compLpL 2 μ b
  change ⇑(c + Complex.I • d) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add c (Complex.I • d), Lp.coeFn_smul Complex.I d,
    Complex.ofRealCLM.coeFn_compLpL a, Complex.ofRealCLM.coeFn_compLpL b] with x hx hs ha hb
  change c x = _ at ha
  change d x = _ at hb
  rw [hx, Pi.add_apply, hs, Pi.smul_apply, ha, hb]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, smul_eq_mul]

private theorem joinLp_re (a b : Lp ℝ 2 μ) :
    Complex.reCLM.compLpL 2 μ (joinLp a b) = a := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (joinLp a b), joinLp_ae a b] with x hx h
  change _ = (joinLp a b x).re at hx
  rw [hx, h]

private theorem joinLp_im (a b : Lp ℝ 2 μ) :
    Complex.imCLM.compLpL 2 μ (joinLp a b) = b := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (joinLp a b), joinLp_ae a b] with x hx h
  change _ = (joinLp a b x).im at hx
  rw [hx, h]

private theorem joinLp_components (f : Lp ℂ 2 μ) :
    joinLp (Complex.reCLM.compLpL 2 μ f) (Complex.imCLM.compLpL 2 μ f) = f := by
  apply Lp.ext
  filter_upwards [joinLp_ae (Complex.reCLM.compLpL 2 μ f) (Complex.imCLM.compLpL 2 μ f),
    Complex.reCLM.coeFn_compLpL f, Complex.imCLM.coeFn_compLpL f] with x h hr hi
  rw [h, hr, hi]
  exact Complex.ext rfl rfl

private theorem joinLp_add (a b c d : Lp ℝ 2 μ) :
    joinLp (a + c) (b + d) = joinLp a b + joinLp c d := by
  simp only [joinLp, map_add, smul_add]
  abel

private theorem joinLp_smul (z : ℂ) (a b : Lp ℝ 2 μ) :
    joinLp (z.re • a - z.im • b) (z.im • a + z.re • b) = z • joinLp a b := by
  apply Lp.ext
  filter_upwards [joinLp_ae (z.re • a - z.im • b) (z.im • a + z.re • b),
    Lp.coeFn_sub (z.re • a) (z.im • b), Lp.coeFn_add (z.im • a) (z.re • b),
    Lp.coeFn_smul z.re a, Lp.coeFn_smul z.im b, Lp.coeFn_smul z.im a, Lp.coeFn_smul z.re b,
    Lp.coeFn_smul z (joinLp a b), joinLp_ae a b] with x h hs ha h₁ h₂ h₃ h₄ hz hj
  rw [h, hs, ha, Pi.sub_apply, Pi.add_apply, h₁, h₂, h₃, h₄, hz]
  change _ = z * joinLp a b x
  rw [hj]
  change Complex.mk (z.re * a x - z.im * b x) (z.im * a x + z.re * b x) =
    z * Complex.mk (a x) (b x)
  apply Complex.ext
  · rfl
  · change z.im * a x + z.re * b x = z.re * b x + z.im * a x
    exact add_comm _ _

private theorem lp_inner_integrable (f h : Lp ℂ 2 μ) :
    Integrable (fun x => star (f x) * h x) μ := by
  simpa only [RCLike.inner_apply', starRingEnd_apply] using L2.integrable_inner (𝕜 := ℂ) f h

private theorem lp_complex_inner (f h : Lp ℂ 2 μ) :
    ⟪f,h⟫_ℂ = (∫ x, star (f x) * h x ∂μ) := by
  simp only [L2.inner_def, RCLike.inner_apply', starRingEnd_apply]

private theorem lp_real_inner (f h : Lp ℝ 2 μ) :
    ⟪f,h⟫_ℝ = (∫ x, f x * h x ∂μ) := by
  simp only [L2.inner_def, Real.inner_apply]

private theorem lp_real_integrable (f h : Lp ℝ 2 μ) :
    Integrable (fun x => f x * h x) μ := by
  simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) f h

private theorem joinLp_inner (a b c d : Lp ℝ 2 μ) :
    ⟪joinLp a b, joinLp c d⟫_ℂ =
      Complex.mk (⟪a,c⟫_ℝ + ⟪b,d⟫_ℝ) (⟪a,d⟫_ℝ - ⟪b,c⟫_ℝ) := by
  let F := fun x => star (joinLp a b x) * joinLp c d x
  have hF : Integrable F μ := lp_inner_integrable _ _
  have hRe : (fun x => (F x).re) =ᵐ[μ] fun x => a x * c x + b x * d x := by
    filter_upwards [joinLp_ae a b, joinLp_ae c d] with x h₁ h₂
    change (star (joinLp a b x) * joinLp c d x).re = _
    rw [h₁, h₂]
    simp [Complex.mul_re]
  have hIm : (fun x => (F x).im) =ᵐ[μ] fun x => a x * d x - b x * c x := by
    filter_upwards [joinLp_ae a b, joinLp_ae c d] with x h₁ h₂
    change (star (joinLp a b x) * joinLp c d x).im = _
    rw [h₁, h₂]
    simp [Complex.mul_im, sub_eq_add_neg]
  rw [lp_complex_inner, lp_real_inner a c, lp_real_inner b d,
    lp_real_inner a d, lp_real_inner b c]
  apply Complex.ext
  · change RCLike.re (∫ x, F x ∂μ) = _
    rw [← integral_re hF]
    change (∫ x, (F x).re ∂μ) = _
    rw [integral_congr_ae hRe,
      integral_add (lp_real_integrable a c) (lp_real_integrable b d)]
  · change RCLike.im (∫ x, F x ∂μ) = _
    rw [← integral_im hF]
    change (∫ x, (F x).im ∂μ) = _
    rw [integral_congr_ae hIm,
      integral_sub (lp_real_integrable a d) (lp_real_integrable b c)]

private theorem joinLp_norm_sq (a b : Lp ℝ 2 μ) :
    ‖joinLp a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), joinLp_inner]
  simp

private theorem lp_integral_norm_sq (f : Lp ℂ 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ ∧ ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  refine ⟨(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f), ?_⟩
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

section Map

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

attribute [local instance] complexHilbert

private def extendLinear (j : V →L[ℝ] Lp ℝ 2 μ) : TwoCopies V →ₗ[ℂ] Lp ℂ 2 μ where
  toFun a := joinLp (j a.fst) (j a.snd)
  map_add' a b := by
    exact (by simpa only [WithLp.add_fst, WithLp.add_snd, map_add] using
      joinLp_add (j a.fst) (j a.snd) (j b.fst) (j b.snd))
  map_smul' z a := by
    change joinLp (j (z.re • a.fst - z.im • a.snd)) (j (z.im • a.fst + z.re • a.snd)) = _
    simpa only [map_sub, map_add, map_smul, RingHom.id_apply] using
      (joinLp_smul z (j a.fst) (j a.snd))

private def extendIsometry (j : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ) : TwoCopies V ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let A : TwoCopies V →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearMap := extendLinear j.toLinearIsometry.toContinuousLinearMap
      norm_map' := fun a => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖joinLp (j a.fst) (j a.snd)‖ ^ 2 = ‖a‖ ^ 2
        rw [joinLp_norm_sq, j.norm_map, j.norm_map, WithLp.prod_norm_sq_eq_of_L2] }
  refine LinearIsometryEquiv.ofSurjective A ?_
  intro f
  refine ⟨WithLp.toLp 2 (j.symm (Complex.reCLM.compLpL 2 μ f),
    j.symm (Complex.imCLM.compLpL 2 μ f)), ?_⟩
  change joinLp (j (j.symm _)) (j (j.symm _)) = f
  rw [j.apply_symm_apply, j.apply_symm_apply]
  exact joinLp_components f

private def extendContraction (j : V →L[ℝ] Lp ℝ 2 μ) (hj : ∀ a, ‖j a‖ ≤ ‖a‖) :
    TwoCopies V →L[ℂ] Lp ℂ 2 μ :=
  (extendLinear j).mkContinuous 1 fun a => by
    rw [one_mul]
    have h₁ : ‖j a.fst‖ ^ 2 ≤ ‖a.fst‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hj _) 2
    have h₂ : ‖j a.snd‖ ^ 2 ≤ ‖a.snd‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hj _) 2
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖joinLp (j a.fst) (j a.snd)‖ ^ 2 ≤ ‖a‖ ^ 2
    rw [joinLp_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add h₁ h₂

private theorem extendLinear_dense (j : V →L[ℝ] Lp ℝ 2 μ) (hj : DenseRange j) :
    DenseRange (extendLinear j) := by
  let A := extendIsometry (LinearIsometryEquiv.refl ℝ (Lp ℝ 2 μ))
  let B := WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ)
  have hd : DenseRange (j.prodMap j) := hj.prodMap hj
  have hb : DenseRange (B.symm ∘ j.prodMap j) :=
    B.symm.surjective.denseRange.comp hd B.symm.continuous
  have ha : DenseRange (A ∘ B.symm ∘ j.prodMap j) :=
    A.surjective.denseRange.comp hb A.continuous
  intro f
  refine closure_mono ?_ (ha f)
  rintro y ⟨a, rfl⟩
  exact ⟨WithLp.toLp 2 a, rfl⟩

end Map

end Physical


section Geometry

open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The geometry proof uses the same physical Borel space as the contract. -/
local instance proofBorelMeasure : MeasurableSpace M := borel M

/-- The measurable-space dictionary is the manifold's Borel dictionary. -/
local instance proofBorelSpace : BorelSpace M := ⟨rfl⟩
attribute [local instance] complexHilbert

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem coreRe_smooth (f : SmoothComplexCore I M) :
    ContMDiff I 𝓘(ℝ) ∞ (coreRe f) :=
  Complex.reCLM.contMDiff.comp f.property.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem coreIm_smooth (f : SmoothComplexCore I M) :
    ContMDiff I 𝓘(ℝ) ∞ (coreIm f) :=
  Complex.imCLM.contMDiff.comp f.property.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem coreRe_compact (f : SmoothComplexCore I M) : HasCompactSupport (coreRe f) :=
  f.property.2.comp_left Complex.zero_re

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem coreIm_compact (f : SmoothComplexCore I M) : HasCompactSupport (coreIm f) :=
  f.property.2.comp_left Complex.zero_im

private def canonicalLift (g : SmoothRiemannianMetric I M)
    (f : SmoothComplexCore I M) : ComplexTensorH1 g :=
  WithLp.toLp 2 (realCoreLift g (coreRe f) (coreRe_smooth f) (coreRe_compact f),
    realCoreLift g (coreIm f) (coreIm_smooth f) (coreIm_compact f))

private def canonicalRealize (g : SmoothRiemannianMetric I M) :
    ComplexTensorH1 g →L[ℂ] PhysicalL2 g :=
  extendContraction (scalarH1ToL2 g) (norm_scalarH1ToL2_apply_le g)

private def canonicalEnergy (g : SmoothRiemannianMetric I M) :
    ComplexTensorH1 g →L⋆[ℂ] ComplexTensorH1 g →L[ℂ] ℂ :=
  innerSL ℂ - (innerSL ℂ).bilinearComp (canonicalRealize g) (canonicalRealize g)

private def canonicalForm (g : SmoothRiemannianMetric I M) : FormData g where
  l2Hilbert := complexHilbert
  h1Hilbert := complexHilbert
  l2Equiv := extendIsometry (tensor00ScalarL2Equiv g)
  realize := canonicalRealize g
  energy := canonicalEnergy g
  compactLift := canonicalLift g

omit [I.Boundaryless] in
private theorem scalarEquiv_core_ae (g : SmoothRiemannianMetric I M) (a : SmoothCcTensor g 0 0) :
    ⇑(tensor00ScalarL2Equiv g (SmoothCcTensor.toL2 a)) =ᵐ[physicalVolume g]
      TensorRSField.scalar0 a.toSection := by
  change ⇑(tensor00ScalarL2Isometry g (SmoothCcTensor.toL2 a)) =ᵐ[physicalVolume g] _
  rw [tensor00ScalarL2Isometry_toL2]
  exact MemLp.coeFn_toLp _

private theorem canonicalAmbient (g : SmoothRiemannianMetric I M) :
    AmbientLaws g (canonicalForm g) := by
  let S := tensor00ScalarL2Equiv g
  let A := extendIsometry S
  have hA (a : ComplexTensorL2 g) :
      ⇑(A a) =ᵐ[physicalVolume g] fun x => Complex.mk (S a.fst x) (S a.snd x) :=
    joinLp_ae _ _
  refine ⟨hA, ?_, ?_, A.surjective, ?_, ?_⟩
  · intro a b
    refine (hA _).trans ?_
    filter_upwards [scalarEquiv_core_ae g a, scalarEquiv_core_ae g b] with x ha hb
    exact congrArg₂ Complex.mk ha hb
  · intro v
    let a := A.symm v
    have hv : joinLp (S a.fst) (S a.snd) = v := A.apply_symm_apply v
    refine ⟨S.injective ?_, S.injective ?_⟩
    · change S a.fst = S (S.symm (physicalRe g v))
      rw [S.apply_symm_apply]
      exact (joinLp_re (S a.fst) (S a.snd)).symm.trans (congrArg (physicalRe g) hv)
    · change S a.snd = S (S.symm (physicalIm g v))
      rw [S.apply_symm_apply]
      exact (joinLp_im (S a.fst) (S a.snd)).symm.trans (congrArg (physicalIm g) hv)
  · intro a
    refine ⟨?_, lp_integral_norm_sq (A a)⟩
    change ‖A a‖ ^ 2 = _
    rw [A.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  · intro a b
    refine ⟨lp_inner_integrable (A a) (A b), ?_⟩
    exact (A.inner_map_map a b).symm.trans (lp_complex_inner (A a) (A b))

private theorem canonicalRealization (g : SmoothRiemannianMetric I M) :
    RealizationLaws g (canonicalForm g) := by
  let j := scalarH1ToL2 g
  have hR (a : ComplexTensorH1 g) : canonicalRealize g a = joinLp (j a.fst) (j a.snd) := rfl
  refine ⟨?_, extendLinear_dense j (scalarH1ToL2_denseRange g), ?_⟩
  · intro a b h
    change canonicalRealize g a = canonicalRealize g b at h
    rw [hR, hR] at h
    apply twoCopies_ext
    · apply scalarH1ToL2_injective g
      exact (joinLp_re _ _).symm.trans
        ((congrArg (physicalRe g) h).trans (joinLp_re _ _))
    · apply scalarH1ToL2_injective g
      exact (joinLp_im _ _).symm.trans
        ((congrArg (physicalIm g) h).trans (joinLp_im _ _))
  · intro a
    exact ⟨joinLp_ae _ _, joinLp_re _ _, joinLp_im _ _⟩

private theorem canonicalEnergy_pair (g : SmoothRiemannianMetric I M) (a b : ComplexTensorH1 g) :
    canonicalEnergy g a b = extendPairing (fun v w => scalarMinimalEnergy g v w) a b := by
  let j := scalarH1ToL2 g
  change extendPairing (fun v w : TensorH1Compl g 0 0 => ⟪v,w⟫_ℝ) a b -
    ⟪joinLp (j a.fst) (j a.snd), joinLp (j b.fst) (j b.snd)⟫_ℂ = _
  rw [joinLp_inner]
  have h (x y : TensorH1Compl g 0 0) :
      scalarMinimalEnergy g x y = ⟪x,y⟫_ℝ - ⟪j x,j y⟫_ℝ := rfl
  apply Complex.ext <;> simp only [extendPairing, h, Complex.sub_re, Complex.sub_im] <;> ring

private theorem canonicalEnergy_self (g : SmoothRiemannianMetric I M) (a : ComplexTensorH1 g) :
    (canonicalEnergy g a a).im = 0 ∧ 0 ≤ (canonicalEnergy g a a).re ∧
      ‖a‖ ^ 2 = ‖canonicalRealize g a‖ ^ 2 + (canonicalEnergy g a a).re := by
  rw [canonicalEnergy_pair]
  change _ - _ = 0 ∧ 0 ≤ scalarMinimalEnergy g a.fst a.fst + scalarMinimalEnergy g a.snd a.snd ∧
    ‖a‖ ^ 2 = ‖joinLp (scalarH1ToL2 g a.fst) (scalarH1ToL2 g a.snd)‖ ^ 2 +
      (scalarMinimalEnergy g a.fst a.fst + scalarMinimalEnergy g a.snd a.snd)
  refine ⟨sub_eq_zero.mpr (scalarMinimalEnergy_symm g _ _),
    add_nonneg (scalarMinimalEnergy_nonneg g _) (scalarMinimalEnergy_nonneg g _), ?_⟩
  rw [WithLp.prod_norm_sq_eq_of_L2, joinLp_norm_sq]
  linarith [norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a.fst,
    norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a.snd]

private theorem canonicalEnergyLaws (g : SmoothRiemannianMetric I M) :
    EnergyLaws g (canonicalForm g) := by
  refine ⟨canonicalEnergy_pair g, ?_, canonicalEnergy_self g, ?_⟩
  · intro a b
    change canonicalEnergy g b a = star (canonicalEnergy g a b)
    rw [canonicalEnergy_pair, canonicalEnergy_pair]
    apply Complex.ext
    · simp only [extendPairing, Complex.star_def, Complex.conj_re]
      rw [scalarMinimalEnergy_symm g b.fst a.fst, scalarMinimalEnergy_symm g b.snd a.snd]
    · simp only [extendPairing, Complex.star_def, Complex.conj_im]
      rw [scalarMinimalEnergy_symm g b.fst a.snd, scalarMinimalEnergy_symm g b.snd a.fst]
      ring
  · intro a v hc hv
    have hn (x : ComplexTensorH1 g) :
        ‖canonicalRealize g x‖ ^ 2 + (canonicalEnergy g x x).re = ‖x‖ ^ 2 :=
      (canonicalEnergy_self g x).2.2.symm
    have hca : CauchySeq a := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hc (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn' => ?_⟩
      have h := hN m hm n hn'
      change ‖canonicalRealize g (a m - a n)‖ ^ 2 +
        (canonicalEnergy g (a m - a n) (a m - a n)).re < ε ^ 2 at h
      rw [hn] at h
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (a m - a n)]
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hca
    refine ⟨b, tendsto_nhds_unique ((canonicalRealize g).continuous.tendsto b |>.comp hb) hv,
      hb, ?_⟩
    change Tendsto (fun n => ‖canonicalRealize g (a n - b)‖ ^ 2 +
      (canonicalEnergy g (a n - b) (a n - b)).re) atTop (𝓝 0)
    simp_rw [hn]
    simpa using (hb.sub_const b).norm.pow 2


private theorem realCore_ae (g : SmoothRiemannianMetric I M) (v : M → ℝ)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v) :
    ⇑(scalarH1ToL2 g (realCoreLift g v hv hc)) =ᵐ[physicalVolume g] v := by
  unfold realCoreLift
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  exact (MemLp.coeFn_toLp _).trans
    (Filter.Eventually.of_forall (congrFun (SmoothCcTensor.scalar0_ofScalar g v hv hc)))

private theorem realCore_zero (g : SmoothRiemannianMetric I M)
    (hs : ContMDiff I 𝓘(ℝ) ∞ (0 : M → ℝ)) (hc : HasCompactSupport (0 : M → ℝ)) :
    realCoreLift g 0 hs hc = 0 := by
  apply scalarH1ToL2_injective g
  rw [map_zero]
  exact Lp.ext ((realCore_ae g 0 hs hc).trans (Lp.coeFn_zero ℝ 2 _).symm)

private theorem canonicalLift_ae (g : SmoothRiemannianMetric I M) (f : SmoothComplexCore I M) :
    ⇑(canonicalRealize g (canonicalLift g f)) =ᵐ[physicalVolume g] f.val := by
  let a := realCoreLift g (coreRe f) (coreRe_smooth f) (coreRe_compact f)
  let b := realCoreLift g (coreIm f) (coreIm_smooth f) (coreIm_compact f)
  change ⇑(joinLp (scalarH1ToL2 g a) (scalarH1ToL2 g b)) =ᵐ[physicalVolume g] _
  refine (joinLp_ae _ _).trans ?_
  filter_upwards [realCore_ae g (coreRe f) (coreRe_smooth f) (coreRe_compact f),
    realCore_ae g (coreIm f) (coreIm_smooth f) (coreIm_compact f)] with x ha hb
  change Complex.mk (scalarH1ToL2 g a x) (scalarH1ToL2 g b x) = f.val x
  rw [show scalarH1ToL2 g a x = coreRe f x from ha,
    show scalarH1ToL2 g b x = coreIm f x from hb]
  exact Complex.ext rfl rfl

private theorem corePair_integrable (g : SmoothRiemannianMetric I M) {v w : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hc : HasCompactSupport v) : Integrable (coreGradientPair g v w) (physicalVolume g) := by
  let : IsFiniteMeasureOnCompacts (physicalVolume g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hcont : Continuous (coreGradientPair g v w) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨v,hv⟩) (gradG g ⟨w,hw⟩)
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hnot
  have hz : gradFun g v x = 0 := by
    by_contra hn
    exact hnot (support_gradFun_subset g v hn)
  exact hx (by simp only [coreGradientPair, hz, map_zero, zero_apply])

private theorem realCore_pair (g : SmoothRiemannianMetric I M) {v w : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hd : HasCompactSupport w) :
    scalarMinimalEnergy g (realCoreLift g v hv hc) (realCoreLift g w hw hd) =
      ∫ x, coreGradientPair g v w x ∂physicalVolume g := by
  unfold realCoreLift
  rw [scalarMinimalEnergy_smoothToTensorH1Compl]
  change (∫ x, coreGradientPair g
    (TensorRSField.scalar0 (SmoothCcTensor.ofScalar g v hv hc).toSection)
    (TensorRSField.scalar0 (SmoothCcTensor.ofScalar g w hw hd).toSection) x ∂physicalVolume g) = _
  rw [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensor.scalar0_ofScalar]

private theorem integrable_complex_mk {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun x => Complex.mk (u x) (v x)) μ := by
  have he (x : X) : Complex.mk (u x) (v x) = (u x : ℂ) + Complex.I • (v x : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, smul_eq_mul]
  simp only [he]
  exact (Complex.ofRealCLM.integrable_comp hu).add
    ((Complex.ofRealCLM.integrable_comp hv).smul Complex.I)

private theorem integral_complex_mk {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    (∫ x, Complex.mk (u x) (v x) ∂μ) = Complex.mk (∫ x, u x ∂μ) (∫ x, v x ∂μ) := by
  have hf := integrable_complex_mk hu hv
  apply Complex.ext
  · change RCLike.re (∫ x, Complex.mk (u x) (v x) ∂μ) = _
    rw [← integral_re hf]
    rfl
  · change RCLike.im (∫ x, Complex.mk (u x) (v x) ∂μ) = _
    rw [← integral_im hf]
    rfl

private theorem canonicalCorePair (g : SmoothRiemannianMetric I M) (f h : SmoothComplexCore I M) :
    let r := coreGradientPair g (coreRe f) (coreRe h)
    let s := coreGradientPair g (coreIm f) (coreIm h)
    let u := coreGradientPair g (coreRe f) (coreIm h)
    let v := coreGradientPair g (coreIm f) (coreRe h)
    Integrable r (physicalVolume g) ∧ Integrable s (physicalVolume g) ∧
      Integrable u (physicalVolume g) ∧ Integrable v (physicalVolume g) ∧
      Integrable (coreComplexGradientPair g f h) (physicalVolume g) ∧
      canonicalEnergy g (canonicalLift g f) (canonicalLift g h) =
        ∫ x, coreComplexGradientPair g f h x ∂physicalVolume g := by
  dsimp only
  have hr := corePair_integrable g (coreRe_smooth f) (coreRe_smooth h) (coreRe_compact f)
  have hs := corePair_integrable g (coreIm_smooth f) (coreIm_smooth h) (coreIm_compact f)
  have hu := corePair_integrable g (coreRe_smooth f) (coreIm_smooth h) (coreRe_compact f)
  have hv := corePair_integrable g (coreIm_smooth f) (coreRe_smooth h) (coreIm_compact f)
  refine ⟨hr, hs, hu, hv, integrable_complex_mk (hr.add hs) (hu.sub hv), ?_⟩
  rw [canonicalEnergy_pair]
  unfold extendPairing canonicalLift
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, realCore_pair]
  unfold coreComplexGradientPair
  have hc := integral_complex_mk (hr.add hs) (hu.sub hv)
  exact (congrArg₂ Complex.mk (integral_add hr hs).symm (integral_sub hu hv).symm).trans hc.symm

private def packCore (v w : M → ℝ)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hd : HasCompactSupport w) :
    SmoothComplexCore I M := by
  let j := Complex.ofRealCLM
  let J := (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp j
  exact ⟨fun x => j (v x) + J (w x),
    (j.contMDiff.comp hv).add (J.contMDiff.comp hw),
    (hc.comp_left (map_zero j)).add (hd.comp_left (map_zero J))⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem packCore_re (v w : M → ℝ)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hd : HasCompactSupport w) :
    coreRe (packCore v w hv hc hw hd) = v := by
  funext x
  change ((v x : ℂ) + Complex.I * (w x : ℂ)).re = _
  simp [Complex.mul_re]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem packCore_im (v w : M → ℝ)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hd : HasCompactSupport w) :
    coreIm (packCore v w hv hc hw hd) = w := by
  funext x
  change ((v x : ℂ) + Complex.I * (w x : ℂ)).im = _
  simp [Complex.mul_im]

private theorem canonicalLift_pack (g : SmoothRiemannianMetric I M) (v w : M → ℝ)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hc : HasCompactSupport v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hd : HasCompactSupport w) :
    canonicalLift g (packCore v w hv hc hw hd) =
      WithLp.toLp 2 (realCoreLift g v hv hc, realCoreLift g w hw hd) := by
  apply twoCopies_ext
  · apply scalarH1ToL2_injective g
    apply Lp.ext
    have hp : coreRe (packCore v w hv hc hw hd) =ᵐ[physicalVolume g] v :=
      Filter.Eventually.of_forall (congrFun (packCore_re v w hv hc hw hd))
    exact (realCore_ae g _ _ _).trans (hp.trans (realCore_ae g v hv hc).symm)
  · apply scalarH1ToL2_injective g
    apply Lp.ext
    have hp : coreIm (packCore v w hv hc hw hd) =ᵐ[physicalVolume g] w :=
      Filter.Eventually.of_forall (congrFun (packCore_im v w hv hc hw hd))
    exact (realCore_ae g _ _ _).trans (hp.trans (realCore_ae g w hw hd).symm)

private theorem canonicalCoreDense (g : SmoothRiemannianMetric I M) :
    closure (range (canonicalLift g)) = univ := by
  let s := {a : TensorH1Compl g 0 0 | ∃ (v : M → ℝ) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hc : HasCompactSupport v), a = realCoreLift g v hv hc}
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (TensorH1Compl g 0 0) (TensorH1Compl g 0 0)
  have hs : Dense s := dense_scalar_lifts_tensorH1Compl g
  have hd : Dense (e.symm '' (s ×ˢ s)) :=
    e.symm.surjective.denseRange.dense_image e.symm.continuous (hs.prod hs)
  exact (hd.mono (by
    rintro a ⟨⟨v,w⟩,⟨⟨f,hf,hfc,rfl⟩,⟨h,hh,hhc,rfl⟩⟩,rfl⟩
    exact ⟨packCore f h hf hfc hh hhc, canonicalLift_pack g f h hf hfc hh hhc⟩)).closure_eq

private theorem canonicalCore (g : SmoothRiemannianMetric I M) :
    CompactCoreLaws g (canonicalForm g) := by
  let : IsFiniteMeasureOnCompacts (physicalVolume g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine ⟨?_, canonicalCorePair g, ?_, canonicalCoreDense g⟩
  · intro f
    have hf : MemLp f.val 2 (physicalVolume g) :=
      f.property.1.continuous.memLp_of_hasCompactSupport f.property.2
    exact ⟨coreRe_smooth f, coreRe_compact f, coreIm_smooth f, coreIm_compact f, hf,
      rfl, Lp.ext ((canonicalLift_ae g f).trans hf.coeFn_toLp.symm), canonicalLift_ae g f⟩
  · intro f hf hc
    have hz : ContMDiff I 𝓘(ℝ) ∞ (0 : M → ℝ) := contMDiff_const
    have hzc : HasCompactSupport (0 : M → ℝ) := HasCompactSupport.zero
    refine ⟨packCore f 0 hf hc hz hzc, ?_, ?_⟩
    · funext x
      change (f x : ℂ) + Complex.I * (0 : ℂ) = _
      simp
    · exact (canonicalLift_pack g f 0 hf hc hz hzc).trans
        (congrArg (fun b => WithLp.toLp 2 (realCoreLift g f hf hc,b)) (realCore_zero g hz hzc))

/-- Construct the native complex scalar form on the original physical measure. -/
theorem complexScalarPhysicalForm : ComplexScalarPhysicalFormFullProp (I := I) (M := M) := by
  intro g
  exact ⟨canonicalForm g, complexHilbert_laws, complexHilbert_laws,
    canonicalAmbient g, canonicalRealization g, canonicalEnergyLaws g, canonicalCore g⟩

/-- Construct both the reusable Hilbert complexification and the entire physical form. -/
theorem complexScalarPhysicalFormConstruction :
    ComplexScalarPhysicalFormConstructionProp.{uE,uH,uM,uV} (I := I) (M := M) :=
  ⟨hilbertComplexification, complexScalarPhysicalForm⟩

end Geometry

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ComplexScalar
