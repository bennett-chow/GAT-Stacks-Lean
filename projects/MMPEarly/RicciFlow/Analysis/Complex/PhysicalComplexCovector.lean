/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalMinimalHodgeJ

/-! # The physical complex cotangent quotient and minimal Hodge graph

The complex covectors satisfy the actual canonical J equation. The Hilbert space is
exactly their physical almost-everywhere quotient. Its mass and minimal joint-graph
energy have the unnormalized factor two relative to real covectors. No maximal-domain
or unrestricted scalar heat intertwining assertion is made.
-/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace BigOperators

namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
/-- The original complex atlas supplies the real smooth structure. -/
local instance realManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Actual continuous complex-valued covectors on the native real tangent fiber. -/
abbrev ComplexCovector (x : M) := TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ
/-- The intrinsic complex-linearity equation on the original real tangent bundle. -/
def Is10 (x : M) (a : ComplexCovector (E := E) x) : Prop :=
  ∀ v, a (ComplexManifold.canonicalRealTangentJ x v) = Complex.I * a v
/-- Real part of the actual covector, not an arbitrary quotient representative. -/
def realPart (x : M) (a : ComplexCovector (E := E) x) :
    CanonicalCovectorJOriginal.Covector (E := E) x := Complex.reCLM.comp a
/-- Imaginary part in the same native real cotangent fiber. -/
def imagPart (x : M) (a : ComplexCovector (E := E) x) :
    CanonicalCovectorJOriginal.Covector (E := E) x := Complex.imCLM.comp a
/-- The canonical (1,0) covector, with the original minus-i sign. -/
def liftReal (x : M) (a : CanonicalCovectorJOriginal.Covector (E := E) x) :
    ComplexCovector (E := E) x :=
  Complex.ofRealCLM.comp a - Complex.I • Complex.ofRealCLM.comp
    (a.comp (ComplexManifold.canonicalRealTangentJ x))
/-- Standard sesquilinear extension of the actual inverse real Riemannian metric.
Its norm is the full sum over a real orthonormal frame, without a hidden factor 1/2. -/
def complexPair (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (a b : ComplexCovector (E := E) x) : ℂ :=
  ((CanonicalCovectorJOriginal.pair g x (realPart x a) (realPart x b) +
    CanonicalCovectorJOriginal.pair g x (imagPart x a) (imagPart x b) : ℝ) : ℂ) +
  Complex.I * ((CanonicalCovectorJOriginal.pair g x (realPart x a) (imagPart x b) -
    CanonicalCovectorJOriginal.pair g x (imagPart x a) (realPart x b) : ℝ) : ℂ)

/-- The actual inverse, chart-complex-dual identification and physical normalization.
The local chart coefficient is genuinely complex-linear in E. -/
def FiberContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ (x : M) (a : CanonicalCovectorJOriginal.Covector (E := E) x),
    Is10 x (liftReal x a)) ∧
  (∀ (x : M) (a : CanonicalCovectorJOriginal.Covector (E := E) x),
    realPart x (liftReal x a) = a) ∧
  (∀ (x : M) (a : ComplexCovector (E := E) x),
    Is10 x a → liftReal x (realPart x a) = a) ∧
  (∀ (x : M) (a : ComplexCovector (E := E) x), Is10 x a → imagPart x a =
    -(realPart x a).comp (ComplexManifold.canonicalRealTangentJ x)) ∧
  (∀ (x : M) (a : CanonicalCovectorJOriginal.Covector (E := E) x),
    liftReal x (a.comp (ComplexManifold.canonicalRealTangentJ x)) =
    Complex.I • liftReal x a) ∧
  (∀ (c : OpenPartialHomeomorph M E), c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
    ∀ x ∈ c.source, ∀ a : ComplexCovector (E := E) x, Is10 x a ↔
      ∃! l : E →L[ℂ] ℂ,
        (l.restrictScalars ℝ).comp (ComplexManifold.chartDerivative c x) = a) ∧
  (∀ x a b, complexPair g x (liftReal x a) (liftReal x b) =
    2 * ((CanonicalCovectorJOriginal.pair g x a b : ℂ) + Complex.I *
      (CanonicalCovectorJOriginal.pair g x
        (a.comp (ComplexManifold.canonicalRealTangentJ x)) b : ℂ))) ∧
  (∀ x a b, complexPair g x a b =
    ∑ i : Fin (Module.finrank ℝ E),
      star (a (Geometry.Connection.smoothOrthoFrame g x i x)) *
        b (Geometry.Connection.smoothOrthoFrame g x i x)) ∧
  ∀ x a, (complexPair g x (liftReal x a) (liftReal x a)).re =
    2 * CanonicalCovectorJOriginal.pair g x a a

variable [SigmaCompactSpace M]
/-- The actual Borel measurable structure of the original manifold topology. -/
local instance canonicalMeasurableSpace : MeasurableSpace M := borel M
/-- This selected measurable structure is exactly the original Borel structure. -/
local instance canonicalBorelSpace : BorelSpace M := ⟨rfl⟩
/-- Literal complex-valued cotangent sections with the native bundle topology. -/
abbrev Section := ∀ x : M, ComplexCovector (E := E) x
/-- Actual square-integrable (1,0) section, before a.e. identification. -/
structure RawL2 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) where
  /-- Pointwise covector on the original carrier. -/
  «section» : Section (E := E) (M := M)
  /-- Complex-linearity for the actual canonical tangent J. -/
  complex_linear : ∀ x, Is10 x («section» x)
  /-- Original Borel measurability into the actual complex-valued Hom total space. -/
  measurable :
    letI : MeasurableSpace (TotalSpace (E →L[ℝ] ℂ)
      (ComplexCovector (E := E) (M := M))) := borel _
    AEMeasurable (fun x => TotalSpace.mk' (E →L[ℝ] ℂ) x («section» x))
      (CanonicalCovectorJOriginal.volume g)
  /-- Finite unnormalized physical complex square mass. -/
  finite_mass : Integrable (fun x => (complexPair g x («section» x) («section» x)).re)
    (CanonicalCovectorJOriginal.volume g)
/-- Equality of actual complex fibers almost everywhere for the SAME physical volume. -/
def rawSetoid (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Setoid (RawL2 g) where
  r a b := ∀ᵐ x ∂CanonicalCovectorJOriginal.volume g, a.section x = b.section x
  iseqv := ⟨fun _ => Filter.Eventually.of_forall (fun _ => rfl),
    fun h => h.mono (fun _ hx => hx.symm),
    fun h k => h.and k |>.mono (fun _ hx => hx.1.trans hx.2)⟩
/-- Physical complex L2 is the actual a.e. quotient, not a named real completion. -/
def PhysicalL2 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) := Quotient (rawSetoid g)
/-- Canonical class of an actual complex representative. -/
def rawClass (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : RawL2 g) : PhysicalL2 g :=
  Quotient.mk (rawSetoid g) a

/-- Laws of the produced inverse on representatives and on the same a.e. quotient.
These witness parameters are existentially produced by NativeContract below. -/
def RawQuotientLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) : Prop :=
    (∀ a x, (A a).section x = liftReal x (a.section x)) ∧
    (∀ a x, (R a).section x = realPart x (a.section x)) ∧
    Function.LeftInverse R A ∧ Function.RightInverse R A ∧
    (∀ a b, (rawSetoid g).r (A a) (A b) ↔
      (CanonicalCovectorJOriginal.rawSetoid g).r a b) ∧
    (∀ a, Q (CanonicalCovectorJOriginal.rawClass g a) = rawClass g (A a)) ∧
    (∀ a, Q.symm (rawClass g a) = CanonicalCovectorJOriginal.rawClass g (R a))

/-- The actual real-linear realization type, with one explicit restriction of the
produced complex scalar structure. This is a transparent map-type alias, not a new carrier. -/
abbrev PhysicalMap (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] :=
  letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  CovectorL2 g →L[ℝ] PhysicalL2 g

/-- The SAME Q and F identify actual raw integrals and the native completion.
No existence of F, density or desired integral is supplied as an input to NativeContract. -/
def L2Laws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g) : Prop :=
  letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  CompleteSpace (PhysicalL2 g) ∧
  (∀ a b : RawL2 g, Integrable (fun x => complexPair g x (a.section x) (b.section x))
      (CanonicalCovectorJOriginal.volume g) ∧
    ⟪rawClass g a, rawClass g b⟫_ℂ =
      ∫ x, complexPair g x (a.section x) (b.section x) ∂CanonicalCovectorJOriginal.volume g) ∧
  (∀ a b : RawL2 g, ∃ d : RawL2 g, d.section = a.section + b.section ∧
    rawClass g d = rawClass g a + rawClass g b) ∧
  (∀ (z : ℂ) (a : RawL2 g), ∃ b : RawL2 g, b.section = z • a.section ∧
    rawClass g b = z • rawClass g a) ∧
  (∃ a : RawL2 g, a.section = 0 ∧ rawClass g a = 0) ∧
  Function.Bijective F ∧ (∀ u, ‖F u‖ ^ 2 = 2 * ‖u‖ ^ 2) ∧
  (∀ u, F (CanonicalCovectorJ.l2JEquiv g hg.1 u) = Complex.I • F u) ∧
  (∀ S : SmoothCcTensor g 0 1, ∃ a : RawL2 g,
    (∀ x, a.section x = liftReal x (CanonicalCovectorJOriginal.coreSection g S x)) ∧
    F (S : CovectorL2 g) = rawClass g a) ∧
  DenseRange (fun S : SmoothCcTensor g 0 1 => F (S : CovectorL2 g)) ∧
  (∀ (c : ℕ → M) (hc : ∀ x : M, ∃ n,
    x ∈ Geometry.Connection.smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) u,
      F u = Q (CanonicalCovectorJ.physicalRealization g c hc u)) ∧
  ∀ F' : PhysicalMap g,
    (∀ S : SmoothCcTensor g 0 1, ∃ a : RawL2 g,
      (∀ x, a.section x = liftReal x (CanonicalCovectorJOriginal.coreSection g S x)) ∧
      F' (S : CovectorL2 g) = rawClass g a) → F' = F

/-- Literal real and imaginary compact one-form components on the original bundle. -/
def ComplexCore : Submodule ℝ
    ((compactForms (I := 𝓘(ℝ, E)) (M := M) 1) ×
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1)) where
  carrier := {a | ∀ x, asCovector a.2.val x =
    -(asCovector a.1.val x).comp (ComplexManifold.canonicalRealTangentJ x)}
  zero_mem' := by
    intro x
    ext v
    simp [asCovector_apply]
  add_mem' := by
    intro a b ha hb x
    ext v
    have h₁ := congrArg (fun c => c v) (ha x)
    have h₂ := congrArg (fun c => c v) (hb x)
    change asCovector (a.2.val + b.2.val) x v =
      -asCovector (a.1.val + b.1.val) x (ComplexManifold.canonicalRealTangentJ x v)
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      asCovector_apply, DifferentialForm.add_apply, ContinuousAlternatingMap.add_apply] at *
    linarith
  smul_mem' := by
    intro t a ha x
    ext v
    have hv := congrArg (fun c => c v) (ha x)
    change asCovector (t • a.2.val) x v =
      -asCovector (t • a.1.val) x (ComplexManifold.canonicalRealTangentJ x v)
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      asCovector_apply, DifferentialForm.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at *
    rw [hv]
    ring

/-- Actual complex section represented by a compact pair, not just its norm. -/
def complexCoreSection (a : ComplexCore (E := E) (M := M)) (x : M) :
    ComplexCovector (E := E) x :=
  Complex.ofRealCLM.comp (asCovector a.val.1.val x) +
    Complex.I • Complex.ofRealCLM.comp (asCovector a.val.2.val x)

/-- Native physical real Hodge graph coordinates, with the inherited Euclidean product norm. -/
abbrev ComplexGraphSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :=
  WithLp 2 (GraphSpace g × GraphSpace g)

/-- Actual compact complex graph, retaining the native degree-two normalization. -/
def complexCoreGraph {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g) :
    ComplexCore (E := E) (M := M) →ₗ[ℝ] ComplexGraphSpace g where
  toFun a := WithLp.toLp 2 (coreGraph B a.val.1, coreGraph B a.val.2)
  map_add' := by
    intro a b
    apply WithLp.ofLp_injective 2
    change (_, _) = (_, _)
    congr 1 <;> exact map_add _ _ _
  map_smul' := by
    intro t a
    apply WithLp.ofLp_injective 2
    change (_, _) = (_, _)
    congr 1 <;> exact map_smul _ _ _

/-- The literal closure; equality with a J graph is a produced conclusion. -/
def complexGraphDomain {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g) :
    Submodule ℝ (ComplexGraphSpace g) := (LinearMap.range (complexCoreGraph B)).topologicalClosure

/-- Actual inclusion of the original compact pair into its graph closure. -/
def complexCoreInclusion {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g) :
    ComplexCore (E := E) (M := M) →ₗ[ℝ] complexGraphDomain B :=
  (complexCoreGraph B).codRestrict (complexGraphDomain B) fun a =>
    (LinearMap.range (complexCoreGraph B)).le_topologicalClosure
      (LinearMap.mem_range_self _ a)

/-- The physical sesquilinear graph pairing includes mass and both derivative coordinates. -/
def complexGraphPair {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g)
    (u v : complexGraphDomain B) : ℂ :=
  ((⟪u.val.fst, v.val.fst⟫_ℝ + ⟪u.val.snd, v.val.snd⟫_ℝ : ℝ) : ℂ) +
  Complex.I * ((⟪u.val.fst, v.val.snd⟫_ℝ - ⟪u.val.snd, v.val.fst⟫_ℝ : ℝ) : ℂ)

/-- Unnormalized sesquilinear Hodge form, on the same actual closed graph. -/
def complexGraphEnergy {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g)
    (u v : complexGraphDomain B) : ℂ :=
  ((⟪u.val.fst.snd, v.val.fst.snd⟫_ℝ + ⟪u.val.snd.snd, v.val.snd.snd⟫_ℝ : ℝ) : ℂ) +
  Complex.I * ((⟪u.val.fst.snd, v.val.snd.snd⟫_ℝ -
    ⟪u.val.snd.snd, v.val.fst.snd⟫_ℝ : ℝ) : ℂ)

/-- Sesquilinear extension of the SAME real minimal Hodge energy, conjugate-linear first. -/
def realGraphEnergy {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g)
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (u v : graphDomain B) : ℂ :=
  (energy B u v : ℂ) + Complex.I * (energy B (H u) v : ℂ)

/-- Every graph law ties the produced complex structure and projection P to the SAME F.
The graph keeps its inherited real topology/norm, and its complex action is prescribed
componentwise. In particular its mass projection is not a new arbitrary realization. -/
def GraphLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) : Prop :=
  CompleteSpace (complexGraphDomain B) ∧
  (∀ u v, ⟪u, v⟫_ℂ = complexGraphPair B u v) ∧
  (∀ (z : ℂ) (u : complexGraphDomain B),
    (z • u).val = WithLp.toLp 2
      (z.re • u.val.fst - z.im • u.val.snd, z.im • u.val.fst + z.re • u.val.snd)) ∧
  (∀ (t : ℝ) (u : complexGraphDomain B), (t : ℂ) • u = t • u) ∧
  (∀ u, (K u).val = WithLp.toLp 2 (u.val, -(H u).val)) ∧
  (∀ u, ‖K u‖ ^ 2 = 2 * ‖u‖ ^ 2) ∧
  (∀ u, K (H u) = Complex.I • K u) ∧
  (∀ u v, complexGraphEnergy B (K u) (K v) =
    2 * PhysicalComplexCovectorOriginal.realGraphEnergy B H u v) ∧
  (∀ w : ComplexGraphSpace g, w ∈ complexGraphDomain B ↔
    ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val)) ∧
  (∀ w : complexGraphDomain B, ∃ a : ℕ → ComplexCore (E := E) (M := M),
    Tendsto (fun n => complexCoreGraph B (a n)) atTop (𝓝 w.val)) ∧
  (∀ w, P w = F w.val.fst.fst) ∧
  (∀ u, P (K u) = F (realize B u)) ∧
  Function.Injective P ∧ DenseRange P ∧ ‖P‖ ≤ 1 ∧
  (∀ w, ‖w‖ ^ 2 = ‖P w‖ ^ 2 + (complexGraphEnergy B w w).re) ∧
  (∀ u v, star (complexGraphEnergy B v u) = complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B (z • u) v = star z * complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B u (z • v) = z * complexGraphEnergy B u v) ∧
  (∀ a : ComplexCore (E := E) (M := M), ∃ q : RawL2 g,
    (∀ x, q.section x = complexCoreSection a x) ∧
    P (complexCoreInclusion B a) = rawClass g q ∧
    (complexGraphEnergy B (complexCoreInclusion B a) (complexCoreInclusion B a)).re =
      coreEnergy g a.val.1.val a.val.1.val + coreEnergy g a.val.2.val a.val.2.val) ∧
  (∀ a : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1),
    ∃ b : ComplexCore (E := E) (M := M), b.val = (a, -(C a)) ∧
      K (coreInclusion B a) = complexCoreInclusion B b) ∧
  ∀ (u : complexGraphDomain B) (a : ℕ → ComplexCore (E := E) (M := M)),
    Tendsto (fun n => complexCoreInclusion B (a n)) atTop (𝓝 u) →
      Tendsto (fun n => P (complexCoreInclusion B (a n))) atTop (𝓝 (P u))

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
end


noncomputable section
open DifferentialGeometry Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance realManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The real part is the literal inverse on every real covector. -/
theorem realPart_liftReal (x : M) (a : CanonicalCovectorJOriginal.Covector (E := E) x) :
    PhysicalComplexCovectorOriginal.realPart x (liftReal x a) = a := by
  ext v
  simp [PhysicalComplexCovectorOriginal.realPart, liftReal]

/-- Complex linearity forces the imaginary part, rather than assuming an inverse formula. -/
theorem imagPart_eq_neg_J (x : M) (a : ComplexCovector (E := E) x) (ha : Is10 x a) :
    imagPart x a = -(PhysicalComplexCovectorOriginal.realPart x a).comp
      (ComplexManifold.canonicalRealTangentJ x) := by
  ext v
  have h := congrArg Complex.re (ha v)
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub] at h
  change (a v).im = -(a (ComplexManifold.canonicalRealTangentJ x v)).re
  linarith

/-- No completion or measurable representative is selected: this is a fiberwise inverse. -/
theorem liftReal_realPart (x : M) (a : ComplexCovector (E := E) x) (ha : Is10 x a) :
    liftReal x (PhysicalComplexCovectorOriginal.realPart x a) = a := by
  ext v
  apply Complex.ext
  · simp [liftReal, PhysicalComplexCovectorOriginal.realPart]
  · have h := congrArg (fun b => b v) (imagPart_eq_neg_J x a ha)
    simpa [liftReal, PhysicalComplexCovectorOriginal.realPart, imagPart,
      Complex.mul_re, Complex.mul_im] using h.symm

/-- The actual canonical tangent square supplies (1,0) complex-linearity. -/
theorem liftReal_is10 (x : M) (a : CanonicalCovectorJOriginal.Covector (E := E) x) :
    Is10 x (liftReal x a) := by
  intro v
  have hJ := ComplexManifold.canonicalRealTangentJ_sq x v
  apply Complex.ext <;>
    simp [liftReal, hJ, Complex.mul_re, Complex.mul_im, map_neg]

/-- The canonical geometric map is injective, with no positivity or dimension hypothesis. -/
theorem liftReal_injective (x : M) : Function.Injective (liftReal (E := E) x) := by
  intro a b h
  have hr := congrArg (PhysicalComplexCovectorOriginal.realPart x) h
  simpa only [realPart_liftReal] using hr

/-- The same minus-i convention intertwines pullback by J with multiplication by i. -/
theorem liftReal_jstar (x : M) (a : CanonicalCovectorJOriginal.Covector (E := E) x) :
    liftReal x (a.comp (ComplexManifold.canonicalRealTangentJ x)) = Complex.I • liftReal x a := by
  ext v
  have hJ := ComplexManifold.canonicalRealTangentJ_sq x v
  apply Complex.ext <;> simp [liftReal, hJ, Complex.mul_re, Complex.mul_im]

/-- Real linearity is on the actual fiber and is needed before quotient transport. -/
theorem liftReal_smul (x : M) (t : ℝ)
    (a : CanonicalCovectorJOriginal.Covector (E := E) x) :
    liftReal x (t • a) = (t : ℂ) • liftReal x a := by
  ext v
  apply Complex.ext <;> simp [liftReal, Complex.mul_re, Complex.mul_im]

/-- The actual real/imaginary rotation supplies arbitrary complex scalar multiplication. -/
theorem liftReal_complex_scale (x : M) (z : ℂ)
    (a : CanonicalCovectorJOriginal.Covector (E := E) x) :
    liftReal x (z.re • a + z.im • a.comp (ComplexManifold.canonicalRealTangentJ x)) =
      z • liftReal x a := by
  ext v
  have hJ := ComplexManifold.canonicalRealTangentJ_sq x v
  apply Complex.ext <;> simp [liftReal, hJ, Complex.mul_re, Complex.mul_im]
  ring

/-- The imaginary component of the canonical lift is the negative J pullback. -/
theorem imagPart_liftReal (x : M) (a : CanonicalCovectorJOriginal.Covector (E := E) x) :
    imagPart x (liftReal x a) = -a.comp (ComplexManifold.canonicalRealTangentJ x) := by
  ext v
  simp [imagPart, liftReal]

/-- Lifting respects addition in the actual cotangent fiber. -/
theorem liftReal_add (x : M) (a b : CanonicalCovectorJOriginal.Covector (E := E) x) :
    liftReal x (a + b) = liftReal x a + liftReal x b := by
  ext v
  simp [liftReal]
  ring

/-- A real continuous linear functional commuting with i is genuinely complex-linear. -/
def complexLinearOfI (A : E →L[ℝ] ℂ)
    (hA : ∀ v, A (Complex.I • v) = Complex.I * A v) : E →L[ℂ] ℂ where
  toFun := A
  map_add' := A.map_add
  map_smul' z v := by
    have hz : z • v = z.re • v + z.im • (Complex.I • v) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul,
        Complex.re_add_im]
    rw [hz, map_add, map_smul, map_smul, hA]
    change (z.re : ℂ) * A v + (z.im : ℂ) * (Complex.I * A v) = z * A v
    conv_rhs => rw [← Complex.re_add_im z]
    ring
  cont := A.continuous

/-- The intrinsic (1,0) equation is exactly the actual holomorphic chart dual. -/
theorem is10_iff_chart (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (x : M) (hx : x ∈ c.source) (a : ComplexCovector (E := E) x) :
    Is10 x a ↔ ∃! l : E →L[ℂ] ℂ,
      (l.restrictScalars ℝ).comp (ComplexManifold.chartDerivative c x) = a := by
  obtain ⟨A, hA⟩ := ComplexManifold.chartDerivative_isInvertible hc hx
  constructor
  · intro ha
    have hi (v : E) : a (A.symm (Complex.I • v)) = Complex.I * a (A.symm v) := by
      have hj : ComplexManifold.canonicalRealTangentJ x (A.symm v) =
          A.symm (Complex.I • v) := by
        apply A.injective
        rw [A.apply_symm_apply]
        change A.toContinuousLinearMap _ = _
        rw [hA, ComplexManifold.chartDerivative_canonicalRealTangentJ hc hx]
        rw [← hA]
        simp
      rw [← hj]
      exact ha _
    let l := complexLinearOfI (a.comp A.symm.toContinuousLinearMap) hi
    have hl : (l.restrictScalars ℝ).comp (ComplexManifold.chartDerivative c x) = a := by
      ext v
      change a (A.symm (ComplexManifold.chartDerivative c x v)) = a v
      rw [← hA]
      simp
    refine ⟨l, hl, ?_⟩
    intro q hq
    ext v
    have h := congrArg (fun f => f (A.symm v)) hq
    change q (ComplexManifold.chartDerivative c x (A.symm v)) = a (A.symm v) at h
    rw [← hA] at h
    simpa [l, complexLinearOfI] using h
  · rintro ⟨l, hl, _⟩ v
    rw [← hl]
    change l (ComplexManifold.chartDerivative c x
      (ComplexManifold.canonicalRealTangentJ x v)) =
      Complex.I * l (ComplexManifold.chartDerivative c x v)
    rw [ComplexManifold.chartDerivative_canonicalRealTangentJ hc hx, map_smul]
    rfl

variable [FiniteDimensional ℂ E]

/-- Negation in each argument of the physical real pairing. -/
theorem pair_neg_neg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (a b : CanonicalCovectorJOriginal.Covector (E := E) x) :
    CanonicalCovectorJOriginal.pair g x (-a) (-b) =
      CanonicalCovectorJOriginal.pair g x a b := by
  simp [CanonicalCovectorJOriginal.pair, Geometry.Operator.metricSharp]

/-- Negation in the first argument of the physical real pairing. -/
theorem pair_neg_left (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (a b : CanonicalCovectorJOriginal.Covector (E := E) x) :
    CanonicalCovectorJOriginal.pair g x (-a) b =
      -CanonicalCovectorJOriginal.pair g x a b := rfl

/-- Negation in the second argument of the physical real pairing. -/
theorem pair_neg_right (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (a b : CanonicalCovectorJOriginal.Covector (E := E) x) :
    CanonicalCovectorJOriginal.pair g x a (-b) =
      -CanonicalCovectorJOriginal.pair g x a b := by
  change a ((Geometry.Operator.metricFlatMap g x).symm (-b.toLinearMap)) = _
  rw [map_neg, map_neg]
  rfl

/-- The full physical pairing of lifted real covectors has exactly factor two. -/
theorem complexPair_liftReal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (x : M)
    (a b : CanonicalCovectorJOriginal.Covector (E := E) x) :
    complexPair g x (liftReal x a) (liftReal x b) =
      2 * ((CanonicalCovectorJOriginal.pair g x a b : ℂ) + Complex.I *
        (CanonicalCovectorJOriginal.pair g x
          (a.comp (ComplexManifold.canonicalRealTangentJ x)) b : ℂ)) := by
  unfold complexPair
  rw [realPart_liftReal, realPart_liftReal, imagPart_liftReal, imagPart_liftReal,
    pair_neg_neg, CanonicalCovectorJ.pair_jstar g hg]
  rw [pair_neg_left, pair_neg_right, CanonicalCovectorJ.pair_right_jstar g hg]
  push_cast
  ring
/-- The physical real pairing is the full finite orthonormal-frame sum. -/
theorem pair_eq_frame_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (a b : CanonicalCovectorJOriginal.Covector (E := E) x) :
    CanonicalCovectorJOriginal.pair g x a b =
      ∑ i : Fin (Module.finrank ℝ E),
        a (Geometry.Connection.smoothOrthoFrame g x i x) *
          b (Geometry.Connection.smoothOrthoFrame g x i x) := by
  have hp : CanonicalCovectorJOriginal.pair g x a b = g.inner x
      (Geometry.Operator.metricSharp g x a.toLinearMap)
      (Geometry.Operator.metricSharp g x b.toLinearMap) :=
    (Geometry.Operator.inner_metricSharp g x a.toLinearMap _).symm
  rw [hp, Geometry.Curvature.g_inner_eq_orthonormal_parseval_sum g x _ _
    (fun i => Geometry.Connection.smoothOrthoFrame g x i x)
    (fun i j => by
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      exact Geometry.Connection.smoothOrthoFrame_orthonormal_at_center g x i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Geometry.Operator.inner_metricSharp, g.symm, Geometry.Operator.inner_metricSharp]
  rfl

/-- The native complex pairing is precisely the full unnormalized real-frame sum. -/
theorem complexPair_eq_frame_sum (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (a b : ComplexCovector (E := E) x) :
    complexPair g x a b = ∑ i : Fin (Module.finrank ℝ E),
      star (a (Geometry.Connection.smoothOrthoFrame g x i x)) *
        b (Geometry.Connection.smoothOrthoFrame g x i x) := by
  classical
  unfold complexPair
  rw [pair_eq_frame_sum, pair_eq_frame_sum, pair_eq_frame_sum, pair_eq_frame_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Complex.ext <;>
    simp [PhysicalComplexCovectorOriginal.realPart, imagPart,
      Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

/-- The diagonal has exactly twice the real covector mass. -/
theorem complexPair_liftReal_re (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (x : M)
    (a : CanonicalCovectorJOriginal.Covector (E := E) x) :
    (complexPair g x (liftReal x a) (liftReal x a)).re =
      2 * CanonicalCovectorJOriginal.pair g x a a := by
  rw [complexPair_liftReal g hg]
  simp

/-- The complete approved fiber contract, including actual chart and frame identifications. -/
theorem fiberContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) : FiberContract g :=
  ⟨liftReal_is10, realPart_liftReal, liftReal_realPart, imagPart_eq_neg_J,
    liftReal_jstar, is10_iff_chart, complexPair_liftReal g hg,
    complexPair_eq_frame_sum g, complexPair_liftReal_re g hg⟩

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance rawRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Postcomposition with a fixed scalar functional is continuous on the native Hom bundle. -/
theorem continuous_postcompose_total
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) :
    Continuous (fun z : TotalSpace (E →L[ℝ] F)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] F) =>
      TotalSpace.mk' (E →L[ℝ] G)
        (E := fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] G) z.1 (T.comp z.2)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  have h := (continuousAt_hom_bundle (RingHom.id ℝ)
    (id : TotalSpace (E →L[ℝ] F)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] F) → _)
      (x₀ := z₀)).mp continuousAt_id
  rw [continuousAt_hom_bundle]
  refine ⟨h.1, ?_⟩
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_assoc] at h ⊢
  exact continuousAt_const.clm_comp h.2

/-- The actual real-part inverse is continuous in the original complex covector topology. -/
theorem continuous_realPart_total :
    Continuous (fun z : TotalSpace (E →L[ℝ] ℂ) (ComplexCovector (E := E) (M := M)) =>
      TotalSpace.mk' (E →L[ℝ] ℝ) z.1
        (PhysicalComplexCovectorOriginal.realPart z.1 z.2)) :=
  continuous_postcompose_total Complex.reCLM

/-- The canonical minus-i lift is continuous on the original real cotangent total space. -/
theorem continuous_liftReal_total :
    Continuous (fun z : TotalSpace (E →L[ℝ] ℝ)
      (CanonicalCovectorJOriginal.Covector (E := E) (M := M)) =>
      TotalSpace.mk' (E →L[ℝ] ℂ) z.1 (liftReal z.1 z.2)) := by
  have ha := continuous_postcompose_total (E := E) (M := M) Complex.ofRealCLM
  have hb := (continuous_postcompose_total (E := E) (M := M)
    (-Complex.I • Complex.ofRealCLM)).comp CanonicalCovectorJ.continuous_jstar_total
  rw [continuous_iff_continuousAt]
  intro z₀
  have ha' := (continuousAt_hom_bundle (RingHom.id ℝ) _).mp (ha.continuousAt (x := z₀))
  have hb' := (continuousAt_hom_bundle (RingHom.id ℝ) _).mp (hb.continuousAt (x := z₀))
  rw [continuousAt_hom_bundle]
  refine ⟨ha'.1, ?_⟩
  convert ha'.2.add hb'.2 using 1
  funext z
  ext v
  simp [ContinuousLinearMap.inCoordinates, liftReal, sub_eq_add_neg]

variable [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M]
/-- The Borel measurable structure of the original manifold topology. -/
local instance rawMeasurableSpace : MeasurableSpace M := borel M
/-- The chosen original measurable structure is exactly its Borel structure. -/
local instance rawBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The inverse map on actual measurable finite-mass representatives. -/
def rawRealPart (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (a : RawL2 g) : CanonicalCovectorJOriginal.RawL2 g where
  «section» x := PhysicalComplexCovectorOriginal.realPart x (a.section x)
  measurable := by
    let : MeasurableSpace (TotalSpace (E →L[ℝ] ℂ)
      (ComplexCovector (E := E) (M := M))) := borel _
    let : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ)
      (CanonicalCovectorJOriginal.Covector (E := E) (M := M))) := borel _
    exact continuous_realPart_total.measurable.comp_aemeasurable a.measurable
  finite_mass := by
    have h := a.finite_mass.const_mul (1 / 2 : ℝ)
    convert h using 1
    funext x
    have hx := complexPair_liftReal_re g hg x
      (PhysicalComplexCovectorOriginal.realPart x (a.section x))
    rw [liftReal_realPart x _ (a.complex_linear x)] at hx
    linarith

/-- The lift produces actual complex-valued Borel sections and their full physical mass. -/
def rawLift (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (a : CanonicalCovectorJOriginal.RawL2 g) : RawL2 g where
  «section» x := liftReal x (a.section x)
  complex_linear x := liftReal_is10 x _
  measurable := by
    let : MeasurableSpace (TotalSpace (E →L[ℝ] ℝ)
      (CanonicalCovectorJOriginal.Covector (E := E) (M := M))) := borel _
    let : MeasurableSpace (TotalSpace (E →L[ℝ] ℂ)
      (ComplexCovector (E := E) (M := M))) := borel _
    exact continuous_liftReal_total.measurable.comp_aemeasurable a.measurable
  finite_mass := by
    convert a.finite_mass.const_mul (2 : ℝ) using 1
    funext x
    exact complexPair_liftReal_re g hg x _

/-- Actual real representatives are determined by their sections. -/
theorem realRaw_ext {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {a b : CanonicalCovectorJOriginal.RawL2 g} (h : a.section = b.section) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Actual complex representatives are determined by their sections. -/
theorem complexRaw_ext {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {a b : RawL2 g} (h : a.section = b.section) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- The produced raw real-part and lift are exact inverse maps. -/
theorem rawRealPart_rawLift (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (a : CanonicalCovectorJOriginal.RawL2 g) :
    rawRealPart g hg (rawLift g hg a) = a := by
  apply realRaw_ext
  funext x
  exact realPart_liftReal x _

/-- Every raw (1,0) section is reconstructed before taking the a.e. quotient. -/
theorem rawLift_rawRealPart (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (a : RawL2 g) :
    rawLift g hg (rawRealPart g hg a) = a := by
  apply complexRaw_ext
  funext x
  exact liftReal_realPart x _ (a.complex_linear x)

/-- The actual fiber inverse preserves and reflects equality for the same physical volume. -/
theorem rawLift_ae_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) (a b : CanonicalCovectorJOriginal.RawL2 g) :
    (rawSetoid g).r (rawLift g hg a) (rawLift g hg b) ↔
      (CanonicalCovectorJOriginal.rawSetoid g).r a b := by
  constructor
  · intro h
    exact h.mono fun x hx => liftReal_injective x hx
  · intro h
    exact h.mono fun x hx => congrArg (liftReal x) hx

/-- The genuine a.e. quotient equivalence, built from the produced inverse on raw sections. -/
def physicalQuotientEquiv (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) :
    CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g where
  toFun := Quotient.lift (fun a => rawClass g (rawLift g hg a))
    (fun a b h => Quotient.sound ((rawLift_ae_iff g hg a b).mpr h))
  invFun := Quotient.lift (fun a => CanonicalCovectorJOriginal.rawClass g (rawRealPart g hg a))
    (fun _ _ h => Quotient.sound (h.mono fun x hx =>
      congrArg (PhysicalComplexCovectorOriginal.realPart x) hx))
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro a
    change CanonicalCovectorJOriginal.rawClass g (rawRealPart g hg (rawLift g hg a)) = _
    rw [rawRealPart_rawLift]
    rfl
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro a
    change rawClass g (rawLift g hg (rawRealPart g hg a)) = _
    rw [rawLift_rawRealPart]
    rfl

/-- All raw and quotient inverse laws are supplied by the actual physical construction. -/
theorem rawQuotientLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g) :
    RawQuotientLaws g (rawLift g hg) (rawRealPart g hg) (physicalQuotientEquiv g hg) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rawRealPart_rawLift g hg,
    rawLift_rawRealPart g hg, rawLift_ae_iff g hg, fun _ => rfl, fun _ => rfl⟩

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry
open scoped InnerProductSpace ComplexConjugate
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof.Rotation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (J : V ≃ₗᵢ[ℝ] V) (hJ : ∀ x, J (J x) = -x)

/-- The existing native complex algebra lift supplies the scalar module, with no new carrier. -/
@[instance_reducible]
def complexModule : Module ℂ V :=
  Module.compHom V (Complex.liftAux J.toLinearEquiv.toLinearMap (by
    ext x
    exact hJ x)).toRingHom

/-- The scalar action has the prescribed real/imaginary rotation on the same vector. -/
theorem complex_smul (z : ℂ) (x : V) :
    letI := complexModule J hJ
    z • x = z.re • x + z.im • J x := rfl

include hJ in
/-- Orthogonal square-minus-one operators are skew for the actual real inner product. -/
theorem inner_skew (x y : V) : ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ := by
  have h := J.inner_map_map x (J y)
  rw [hJ, inner_neg_right] at h
  linarith

include hJ in
/-- The diagonal imaginary part vanishes, including the zero-dimensional space. -/
theorem inner_self_J (x : V) : ⟪J x, x⟫_ℝ = 0 := by
  have h := inner_skew J hJ x x
  rw [real_inner_comm x (J x)]
  rw [real_inner_comm x (J x)] at h
  linarith

/-- Conjugate-first complex pairing with an explicit physical normalization. -/
def pairing (c : ℝ) (x y : V) : ℂ :=
  (c : ℂ) * ((⟪x, y⟫_ℝ : ℂ) + Complex.I * (⟪J x, y⟫_ℝ : ℂ))

/-- The real part is the normalized actual real inner product. -/
theorem pairing_re (c : ℝ) (x y : V) : (pairing J c x y).re = c * ⟪x, y⟫_ℝ := by
  simp only [pairing, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero]

/-- The complete positive Hermitian algebra, without replacing any existing norm. -/
@[instance_reducible]
def innerCore (c : ℝ) (hc : 0 < c) :
    letI := complexModule J hJ
    InnerProductSpace.Core ℂ V := by
  letI := complexModule J hJ
  exact
    { inner := pairing J c
      conj_inner_symm := by
        intro x y
        simp only [pairing, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
        rw [inner_skew J hJ y x, real_inner_comm y x, real_inner_comm y (J x)]
        push_cast
        ring
      re_inner_nonneg := by
        intro x
        change 0 ≤ (pairing J c x x).re
        rw [pairing_re]
        exact mul_nonneg hc.le (real_inner_self_nonneg (x := x))
      add_left := by
        intro x y z
        simp only [pairing, map_add, inner_add_left]
        push_cast
        ring
      smul_left := by
        intro x y z
        rw [complex_smul]
        simp only [pairing, map_add, map_smul, hJ, inner_add_left,
          real_inner_smul_left, inner_neg_left]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
      definite := by
        intro x hx
        have hr := congrArg Complex.re hx
        rw [pairing_re, Complex.zero_re] at hr
        have hz : ⟪x, x⟫_ℝ = 0 := (mul_eq_zero.mp hr).resolve_left hc.ne'
        exact (inner_self_eq_zero).mp hz }
/-- The unit-normalized core produces exactly the preexisting real norm. -/
theorem unitCore_norm_eq (x : V) :
    letI := complexModule J hJ
    @norm V (innerCore J hJ 1 (by norm_num)).toNormedAddCommGroup.toNorm x = ‖x‖ := by
  let := complexModule J hJ
  change Real.sqrt ((pairing J 1 x x).re) = ‖x‖
  rw [pairing_re, one_mul, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]

/-- Complex norm compatibility is proved while retaining the original normed group. -/
@[instance_reducible]
def compatibleNormedSpace :
    letI := complexModule J hJ
    NormedSpace ℂ V := by
  letI := complexModule J hJ
  let C := innerCore J hJ 1 (by norm_num)
  refine { norm_smul_le := ?_ }
  intro z x
  have h : @norm V C.toNormedAddCommGroup.toNorm (z • x) ≤
      ‖z‖ * @norm V C.toNormedAddCommGroup.toNorm x := by
    let := C.toNormedAddCommGroup
    let : InnerProductSpace.Core ℂ V := C
    let : NormedSpace ℂ V := InnerProductSpace.Core.toNormedSpace
    exact norm_smul_le z x
  simpa only [C, unitCore_norm_eq] using h

/-- The complex Hilbert dictionary preserves the original norm, group and topology. -/
@[instance_reducible]
def compatibleInnerProductSpace : InnerProductSpace ℂ V := by
  letI := complexModule J hJ
  letI := compatibleNormedSpace J hJ
  exact
    { innerCore J hJ 1 (by norm_num) with
      norm_sq_eq_re_inner := by
        intro x
        change ‖x‖ ^ 2 = (pairing J 1 x x).re
        rw [pairing_re, one_mul, real_inner_self_eq_norm_sq] }

/-- Restriction of the produced complex scalars is the original real scalar action. -/
theorem real_smul (r : ℝ) (x : V) :
    letI := complexModule J hJ
    (r : ℂ) • x = r • x := by
  let := complexModule J hJ
  rw [complex_smul]
  simp

/-- The original real scalars and produced complex scalars form the actual scalar tower. -/
theorem scalarTower :
    letI := complexModule J hJ
    IsScalarTower ℝ ℂ V := by
  let := complexModule J hJ
  refine ⟨?_⟩
  intro r z x
  simp only [complex_smul, Complex.smul_re, Complex.smul_im, smul_add, smul_smul,
    smul_eq_mul]

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof.Rotation

end


noncomputable section
open scoped InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof.Transport
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {W : Type*} (e : W ≃ V)

/-- The positive physical normalization is nonzero over the complex scalars. -/
theorem sqrt_two_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

/-- Scaling a genuine equivalence supplies the unnormalized physical norm. -/
def scaledEquiv : W ≃ V where
  toFun x := (Real.sqrt 2 : ℂ) • e x
  invFun y := e.symm ((Real.sqrt 2 : ℂ)⁻¹ • y)
  left_inv x := by
    simp only [smul_smul, inv_mul_cancel₀ sqrt_two_ne, one_smul, Equiv.symm_apply_apply]
  right_inv y := by
    simp only [Equiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ sqrt_two_ne, one_smul]

/-- The quotient norm and group come from this actual scaled bijection. -/
abbrev normedGroup : NormedAddCommGroup W := (scaledEquiv e).normedAddCommGroup

/-- Complex scalar multiplication is transported on the same quotient carrier. -/
abbrev normedSpace :
    letI := normedGroup e
    NormedSpace ℂ W := by
  letI := normedGroup e
  exact (scaledEquiv e).addEquiv.normedSpace ℂ

/-- The actual complex Hilbert inner product is transported without changing the quotient. -/
abbrev innerProductSpace :
    letI := normedGroup e
    letI := normedSpace e
    InnerProductSpace ℂ W := by
  letI := normedGroup e
  letI := normedSpace e
  exact InnerProductSpace.induced ((scaledEquiv e).addEquiv.linearEquiv ℂ)

/-- The scaled coordinate map is an onto complex isometry. -/
def coordinateIsometry :
    letI := normedGroup e
    letI := normedSpace e
    W ≃ₗᵢ[ℂ] V := by
  letI := normedGroup e
  letI := normedSpace e
  exact { (scaledEquiv e).addEquiv.linearEquiv ℂ with norm_map' := fun _ => rfl }

/-- Actual inner products have the full factor two. -/
theorem inner_eq (x y : W) :
    letI := normedGroup e
    letI := normedSpace e
    letI := innerProductSpace e
    ⟪x, y⟫_ℂ = 2 * ⟪e x, e y⟫_ℂ := by
  let := normedGroup e
  let := normedSpace e
  let := innerProductSpace e
  change ⟪(Real.sqrt 2 : ℂ) • e x, (Real.sqrt 2 : ℂ) • e y⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal]
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * ⟪e x, e y⟫_ℂ := by ring
    _ = _ := by rw [hs]

/-- The actual quotient norm squares are twice the original real physical norm squares. -/
theorem norm_sq (x : W) :
    letI := normedGroup e
    ‖x‖ ^ 2 = 2 * ‖e x‖ ^ 2 := by
  let := normedGroup e
  change ‖(Real.sqrt 2 : ℂ) • e x‖ ^ 2 = _
  rw [norm_smul, mul_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Completeness is inherited from an onto actual isometry, including the empty model. -/
theorem completeSpace [CompleteSpace V] :
    letI := normedGroup e
    CompleteSpace W := by
  let := normedGroup e
  let := normedSpace e
  exact (coordinateIsometry e).toIsometryEquiv.completeSpace

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The canonical unscaled realization is a real continuous linear map. -/
def realize :
    letI := normedGroup e
    letI := normedSpace e
    letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
    V →L[ℝ] W := by
  letI := normedGroup e
  letI := normedSpace e
  letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  let t : V →L[ℝ] W :=
    (coordinateIsometry e).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact t.comp ((Real.sqrt 2) • ContinuousLinearMap.id ℝ V)

/-- The resulting map is literally the original unscaled inverse. -/
theorem realize_apply (u : V) :
    letI := normedGroup e
    letI := normedSpace e
    letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
    realize e u = e.symm u := by
  let := normedGroup e
  let := normedSpace e
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  change e.symm ((Real.sqrt 2 : ℂ)⁻¹ • (Real.sqrt 2 : ℝ) • u) = e.symm u
  rw [← IsScalarTower.algebraMap_smul ℂ (Real.sqrt 2) u]
  change e.symm ((Real.sqrt 2 : ℂ)⁻¹ • (Real.sqrt 2 : ℂ) • u) = e.symm u
  rw [smul_smul, inv_mul_cancel₀ sqrt_two_ne, one_smul]
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof.Transport

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance l2RealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)

/-- The original completed geometric J supplies the complex module, without assuming one. -/
theorem nativeJ_square (u : CovectorL2 g) :
    CanonicalCovectorJ.l2JEquiv g hg.1 (CanonicalCovectorJ.l2JEquiv g hg.1 u) = -u :=
  CanonicalCovectorJ.l2J_sq g hg.1 u

/-- The existing real normed-space structure of the native covector L2 space. -/
local instance nativeRealSpace : NormedSpace ℝ (CovectorL2 g) := inferInstance

/-- The canonical complex Hilbert structure on the original real completion. -/
abbrev nativeComplexInner : InnerProductSpace ℂ (CovectorL2 g) :=
  Rotation.compatibleInnerProductSpace (CanonicalCovectorJ.l2JEquiv g hg.1) (nativeJ_square g hg)

/-- Its real scalar restriction is the original real action. -/
theorem nativeScalarTower :
    letI := nativeComplexInner g hg
    IsScalarTower ℝ ℂ (CovectorL2 g) :=
  Rotation.scalarTower (CanonicalCovectorJ.l2JEquiv g hg.1) (nativeJ_square g hg)

variable [NormedAddCommGroup (CanonicalCovectorJOriginal.PhysicalL2 g)]
  [NormedSpace ℝ (CanonicalCovectorJOriginal.PhysicalL2 g)]
  (R : CovectorL2 g ≃ₗᵢ[ℝ] CanonicalCovectorJOriginal.PhysicalL2 g)

/-- The actual quotient inverse followed by the already produced real physical realization. -/
def quotientToNative : PhysicalL2 g ≃ CovectorL2 g :=
  (physicalQuotientEquiv g hg.1).symm.trans R.symm.toEquiv

/-- The complex quotient norm has the full physical factor two. -/
abbrev l2NormedGroup : NormedAddCommGroup (PhysicalL2 g) :=
  letI := nativeComplexInner g hg
  letI := nativeScalarTower g hg
  Transport.normedGroup (quotientToNative g hg R)

/-- The produced complex scalar structure on the original quotient. -/
abbrev l2NormedSpace :
    letI := l2NormedGroup g hg R
    NormedSpace ℂ (PhysicalL2 g) :=
  letI := nativeComplexInner g hg
  letI := nativeScalarTower g hg
  Transport.normedSpace (quotientToNative g hg R)

/-- The produced Hermitian inner product on the same quotient. -/
abbrev l2InnerProductSpace :
    letI := l2NormedGroup g hg R
    letI := l2NormedSpace g hg R
    InnerProductSpace ℂ (PhysicalL2 g) :=
  letI := nativeComplexInner g hg
  letI := nativeScalarTower g hg
  Transport.innerProductSpace (quotientToNative g hg R)

/-- This is the unscaled geometric lift of the real native L² completion. -/
def l2Realization :
    letI := l2NormedGroup g hg R
    letI := l2NormedSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    CovectorL2 g →L[ℝ] PhysicalL2 g :=
  letI := nativeComplexInner g hg
  letI := nativeScalarTower g hg
  Transport.realize (quotientToNative g hg R)

/-- The realization is literally the produced quotient map composed with the real realization. -/
theorem l2Realization_apply (u : CovectorL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2NormedSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    l2Realization g hg R u = physicalQuotientEquiv g hg.1 (R u) :=
  letI := nativeComplexInner g hg
  letI := nativeScalarTower g hg
  Transport.realize_apply (quotientToNative g hg R) u

/-- The constructed realization is onto and injective on the actual quotient. -/
theorem l2Realization_bijective :
    letI := l2NormedGroup g hg R
    letI := l2NormedSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    Function.Bijective (l2Realization g hg R)  := by
  let := nativeComplexInner g hg
  let := nativeScalarTower g hg
  let := l2NormedGroup g hg R
  let := l2NormedSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  have h : (l2Realization g hg R : CovectorL2 g → PhysicalL2 g) =
      (quotientToNative g hg R).symm := by
    funext u
    exact l2Realization_apply g hg R u
  rw [h]
  exact (quotientToNative g hg R).symm.bijective

/-- The full norm factor is two, not an assumed normalization convention. -/
theorem l2Realization_norm_sq (u : CovectorL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2NormedSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    ‖l2Realization g hg R u‖ ^ 2 = 2 * ‖u‖ ^ 2  := by
  let := nativeComplexInner g hg
  let := nativeScalarTower g hg
  let := l2NormedGroup g hg R
  let := l2NormedSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  rw [Transport.norm_sq, l2Realization_apply]
  simp [quotientToNative]

/-- The actual quotient is complete by the produced onto coordinate isometry. -/
theorem l2_completeSpace :
    letI := l2NormedGroup g hg R
    CompleteSpace (PhysicalL2 g) :=
  letI := nativeComplexInner g hg
  letI := nativeScalarTower g hg
  Transport.completeSpace (quotientToNative g hg R)
/-- The native inverse coordinate of the physical realization is the original datum. -/
theorem quotientToNative_realization (u : CovectorL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2NormedSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    quotientToNative g hg R (l2Realization g hg R u) = u := by
  let := l2NormedGroup g hg R
  let := l2NormedSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  rw [l2Realization_apply]
  simp [quotientToNative]

/-- The original geometric J is multiplication by i on the same physical quotient. -/
theorem l2Realization_J (u : CovectorL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    l2Realization g hg R (CanonicalCovectorJ.l2JEquiv g hg.1 u) =
      Complex.I • l2Realization g hg R u := by
  let := nativeComplexInner g hg
  let := nativeScalarTower g hg
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  apply (Transport.coordinateIsometry (quotientToNative g hg R)).injective
  rw [map_smul]
  change (Real.sqrt 2 : ℂ) • quotientToNative g hg R
      (l2Realization g hg R (CanonicalCovectorJ.l2JEquiv g hg.1 u)) =
    Complex.I • (Real.sqrt 2 : ℂ) • quotientToNative g hg R (l2Realization g hg R u)
  rw [quotientToNative_realization, quotientToNative_realization, smul_comm Complex.I]
  congr 1
  change _ = Complex.I.re • u + Complex.I.im • CanonicalCovectorJ.l2JEquiv g hg.1 u
  simp

/-- The produced Hermitian inner product is the physical factor-two complexification. -/
theorem l2Realization_inner (u v : CovectorL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    ⟪l2Realization g hg R u, l2Realization g hg R v⟫_ℂ =
      2 * ((⟪u, v⟫_ℝ : ℂ) + Complex.I *
        (⟪CanonicalCovectorJ.l2JEquiv g hg.1 u, v⟫_ℝ : ℂ)) := by
  let := nativeComplexInner g hg
  let := nativeScalarTower g hg
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  rw [Transport.inner_eq, quotientToNative_realization, quotientToNative_realization]
  change (2 : ℂ) * (1 * (_ : ℂ)) = (_ : ℂ)
  rw [one_mul]
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance integralRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (CanonicalCovectorJOriginal.PhysicalL2 g)]
  [InnerProductSpace ℝ (CanonicalCovectorJOriginal.PhysicalL2 g)]
  (R : CovectorL2 g ≃ₗᵢ[ℝ] CanonicalCovectorJOriginal.PhysicalL2 g)

/-- The physical realization agrees with the actual raw lift, before any integral calculation. -/
theorem l2Realization_rawLift (a : CanonicalCovectorJOriginal.RawL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    l2Realization g hg R (R.symm (CanonicalCovectorJOriginal.rawClass g a)) =
      rawClass g (rawLift g hg.1 a) := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  rw [l2Realization_apply, R.apply_symm_apply]
  rfl

/-- Every actual complex representative is realized by its real part. -/
theorem l2Realization_raw (a : RawL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    l2Realization g hg R (R.symm (CanonicalCovectorJOriginal.rawClass g
      (rawRealPart g hg.1 a))) = rawClass g a := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  rw [l2Realization_rawLift, rawLift_rawRealPart]

variable (Jq : CanonicalCovectorJOriginal.PhysicalL2 g ≃ₗᵢ[ℝ]
  CanonicalCovectorJOriginal.PhysicalL2 g)
  (hInt : ∀ a b : CanonicalCovectorJOriginal.RawL2 g,
    Integrable (fun x => CanonicalCovectorJOriginal.pair g x (a.section x) (b.section x))
      (CanonicalCovectorJOriginal.volume g))
  (hInner : ∀ a b : CanonicalCovectorJOriginal.RawL2 g,
    ⟪CanonicalCovectorJOriginal.rawClass g a, CanonicalCovectorJOriginal.rawClass g b⟫_ℝ =
      ∫ x, CanonicalCovectorJOriginal.pair g x (a.section x) (b.section x)
        ∂CanonicalCovectorJOriginal.volume g)
  (hJraw : ∀ a : CanonicalCovectorJOriginal.RawL2 g,
    ∃ b : CanonicalCovectorJOriginal.RawL2 g,
      b.section = CanonicalCovectorJOriginal.jstar a.section ∧
        Jq (CanonicalCovectorJOriginal.rawClass g a) = CanonicalCovectorJOriginal.rawClass g b)
  (hJR : ∀ u, R (CanonicalCovectorJ.l2JEquiv g hg.1 u) = Jq (R u))

include Jq hInt hInner hJraw hJR

/-- Real physical representatives supply integrability and the exact Hermitian integral. -/
theorem lifted_physical_inner (a b : CanonicalCovectorJOriginal.RawL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    Integrable (fun x => complexPair g x (liftReal x (a.section x))
      (liftReal x (b.section x))) (CanonicalCovectorJOriginal.volume g) ∧
    ⟪rawClass g (rawLift g hg.1 a), rawClass g (rawLift g hg.1 b)⟫_ℂ =
      ∫ x, complexPair g x (liftReal x (a.section x)) (liftReal x (b.section x))
        ∂CanonicalCovectorJOriginal.volume g := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  obtain ⟨ja, hja, hJqa⟩ := hJraw a
  have hf : (fun x => complexPair g x (liftReal x (a.section x))
      (liftReal x (b.section x))) = fun x =>
      (2 : ℂ) * ((CanonicalCovectorJOriginal.pair g x (a.section x) (b.section x) : ℂ) +
        Complex.I * (CanonicalCovectorJOriginal.pair g x (ja.section x) (b.section x) : ℂ)) := by
    funext x
    rw [complexPair_liftReal g hg.1, hja]
    rfl
  have hi₁ := (hInt a b).ofReal (𝕜 := ℂ)
  have hi₂ := (hInt ja b).ofReal (𝕜 := ℂ)
  have hj : ⟪CanonicalCovectorJ.l2JEquiv g hg.1
      (R.symm (CanonicalCovectorJOriginal.rawClass g a)),
      R.symm (CanonicalCovectorJOriginal.rawClass g b)⟫_ℝ =
      ∫ x, CanonicalCovectorJOriginal.pair g x (ja.section x) (b.section x)
        ∂CanonicalCovectorJOriginal.volume g := by
    rw [← R.inner_map_map, hJR, R.apply_symm_apply, R.apply_symm_apply, hJqa, hInner]
  have hab : ⟪R.symm (CanonicalCovectorJOriginal.rawClass g a),
      R.symm (CanonicalCovectorJOriginal.rawClass g b)⟫_ℝ =
      ∫ x, CanonicalCovectorJOriginal.pair g x (a.section x) (b.section x)
        ∂CanonicalCovectorJOriginal.volume g := by
    rw [← R.inner_map_map, R.apply_symm_apply, R.apply_symm_apply, hInner]
  constructor
  · rw [hf]
    exact (hi₁.add (hi₂.const_mul Complex.I)).const_mul 2
  · rw [← l2Realization_rawLift g hg R a, ← l2Realization_rawLift g hg R b,
      l2Realization_inner, hab, hj, hf, integral_const_mul]
    have hadd := integral_add hi₁ (hi₂.const_mul Complex.I)
    simp only [integral_const_mul, integral_ofReal] at hadd
    exact congrArg (fun z : ℂ => 2 * z) hadd.symm

/-- The same physical integral law holds for every raw (1,0) representative. -/
theorem actual_physical_inner (a b : RawL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    Integrable (fun x => complexPair g x (a.section x) (b.section x))
      (CanonicalCovectorJOriginal.volume g) ∧
    ⟪rawClass g a, rawClass g b⟫_ℂ =
      ∫ x, complexPair g x (a.section x) (b.section x) ∂CanonicalCovectorJOriginal.volume g := by
  have h := lifted_physical_inner g hg R Jq hInt hInner hJraw hJR
    (rawRealPart g hg.1 a) (rawRealPart g hg.1 b)
  rw [rawLift_rawRealPart, rawLift_rawRealPart] at h
  simpa only [rawRealPart, liftReal_realPart _ _ (a.complex_linear _),
    liftReal_realPart _ _ (b.complex_linear _)] using h
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance algebraRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (CanonicalCovectorJOriginal.PhysicalL2 g)]
  [InnerProductSpace ℝ (CanonicalCovectorJOriginal.PhysicalL2 g)]
  (R : CovectorL2 g ≃ₗᵢ[ℝ] CanonicalCovectorJOriginal.PhysicalL2 g)

/-- The already constructed quotient equivalence is genuinely real continuous linear. -/
def quotientLiftMap :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    CanonicalCovectorJOriginal.PhysicalL2 g →L[ℝ] PhysicalL2 g := by
  letI := l2NormedGroup g hg R
  letI := l2InnerProductSpace g hg R
  letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  exact (l2Realization g hg R).comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The linear map is exactly the actual a.e.-class equivalence. -/
theorem quotientLiftMap_apply (q : CanonicalCovectorJOriginal.PhysicalL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    quotientLiftMap g hg R q = physicalQuotientEquiv g hg.1 q := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  change l2Realization g hg R (R.symm q) = _
  rw [l2Realization_apply, R.apply_symm_apply]

/-- Addition of raw sections induces the actual quotient addition. -/
theorem physical_add
    (hAdd : ∀ a b : CanonicalCovectorJOriginal.RawL2 g, ∃ c : CanonicalCovectorJOriginal.RawL2 g,
      c.section = a.section + b.section ∧ CanonicalCovectorJOriginal.rawClass g c =
        CanonicalCovectorJOriginal.rawClass g a + CanonicalCovectorJOriginal.rawClass g b)
    (a b : RawL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    ∃ d : RawL2 g, d.section = a.section + b.section ∧
      rawClass g d = rawClass g a + rawClass g b := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  obtain ⟨c, hc, hcq⟩ := hAdd (rawRealPart g hg.1 a) (rawRealPart g hg.1 b)
  refine ⟨rawLift g hg.1 c, ?_, ?_⟩
  · funext x
    change liftReal x (c.section x) = a.section x + b.section x
    rw [hc]
    change liftReal x (realPart x (a.section x) + realPart x (b.section x)) = _
    rw [liftReal_add, liftReal_realPart x _ (a.complex_linear x),
      liftReal_realPart x _ (b.complex_linear x)]
  · have h := congrArg (quotientLiftMap g hg R) hcq
    rw [map_add, quotientLiftMap_apply, quotientLiftMap_apply, quotientLiftMap_apply] at h
    change rawClass g (rawLift g hg.1 c) =
      rawClass g (rawLift g hg.1 (rawRealPart g hg.1 a)) +
      rawClass g (rawLift g hg.1 (rawRealPart g hg.1 b)) at h
    simpa only [rawLift_rawRealPart] using h

/-- The actual zero raw section induces the zero of the produced quotient. -/
theorem physical_zero
    (hZero : ∃ a : CanonicalCovectorJOriginal.RawL2 g,
      a.section = 0 ∧ CanonicalCovectorJOriginal.rawClass g a = 0) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    ∃ a : RawL2 g, a.section = 0 ∧ rawClass g a = 0 := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  obtain ⟨a, ha, hqa⟩ := hZero
  refine ⟨rawLift g hg.1 a, ?_, ?_⟩
  · funext x
    ext v
    simp [rawLift, liftReal, ha]
  · have h := congrArg (quotientLiftMap g hg R) hqa
    rw [map_zero, quotientLiftMap_apply] at h
    exact h

/-- Raw J covariance gives the same complex scalar action on a.e. classes. -/
theorem quotientLiftMap_J
    (Jq : CanonicalCovectorJOriginal.PhysicalL2 g ≃ₗᵢ[ℝ]
      CanonicalCovectorJOriginal.PhysicalL2 g)
    (hJR : ∀ u, R (CanonicalCovectorJ.l2JEquiv g hg.1 u) = Jq (R u))
    (q : CanonicalCovectorJOriginal.PhysicalL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    quotientLiftMap g hg R (Jq q) = Complex.I • quotientLiftMap g hg R q := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  obtain ⟨u, rfl⟩ := R.surjective q
  rw [← hJR]
  change l2Realization g hg R (R.symm (R (CanonicalCovectorJ.l2JEquiv g hg.1 u))) =
    Complex.I • l2Realization g hg R (R.symm (R u))
  rw [R.symm_apply_apply, R.symm_apply_apply, l2Realization_J]

/-- Real and imaginary rotation is the full complex action on the same quotient. -/
theorem quotientLiftMap_complex_scale
    (Jq : CanonicalCovectorJOriginal.PhysicalL2 g ≃ₗᵢ[ℝ]
      CanonicalCovectorJOriginal.PhysicalL2 g)
    (hJR : ∀ u, R (CanonicalCovectorJ.l2JEquiv g hg.1 u) = Jq (R u))
    (z : ℂ) (q : CanonicalCovectorJOriginal.PhysicalL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    quotientLiftMap g hg R (z.re • q + z.im • Jq q) = z • quotientLiftMap g hg R q := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  rw [map_add, map_smul, map_smul, quotientLiftMap_J g hg R Jq hJR]
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
  rw [Complex.re_add_im]
/-- Arbitrary complex scalar multiplication is supplied by actual finite-mass raw sections. -/
theorem physical_smul
    (Jq : CanonicalCovectorJOriginal.PhysicalL2 g ≃ₗᵢ[ℝ]
      CanonicalCovectorJOriginal.PhysicalL2 g)
    (hJR : ∀ u, R (CanonicalCovectorJ.l2JEquiv g hg.1 u) = Jq (R u))
    (hJraw : ∀ a : CanonicalCovectorJOriginal.RawL2 g,
      ∃ b : CanonicalCovectorJOriginal.RawL2 g,
        b.section = CanonicalCovectorJOriginal.jstar a.section ∧
        Jq (CanonicalCovectorJOriginal.rawClass g a) = CanonicalCovectorJOriginal.rawClass g b)
    (hAdd : ∀ a b : CanonicalCovectorJOriginal.RawL2 g, ∃ c : CanonicalCovectorJOriginal.RawL2 g,
      c.section = a.section + b.section ∧ CanonicalCovectorJOriginal.rawClass g c =
        CanonicalCovectorJOriginal.rawClass g a + CanonicalCovectorJOriginal.rawClass g b)
    (hSmul : ∀ (r : ℝ) (a : CanonicalCovectorJOriginal.RawL2 g),
      ∃ b : CanonicalCovectorJOriginal.RawL2 g,
        b.section = r • a.section ∧ CanonicalCovectorJOriginal.rawClass g b =
          r • CanonicalCovectorJOriginal.rawClass g a)
    (z : ℂ) (a : RawL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    ∃ b : RawL2 g, b.section = z • a.section ∧ rawClass g b = z • rawClass g a := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  let ar := rawRealPart g hg.1 a
  obtain ⟨ja, hja, hJqa⟩ := hJraw ar
  obtain ⟨ra, hra, hrqa⟩ := hSmul z.re ar
  obtain ⟨ia, hia, hiqa⟩ := hSmul z.im ja
  obtain ⟨c, hc, hcq⟩ := hAdd ra ia
  refine ⟨rawLift g hg.1 c, ?_, ?_⟩
  · funext x
    change liftReal x (c.section x) = z • a.section x
    rw [hc, hra, hia, hja]
    change liftReal x (z.re • realPart x (a.section x) + z.im •
      (realPart x (a.section x)).comp (ComplexManifold.canonicalRealTangentJ x)) = _
    rw [liftReal_complex_scale, liftReal_realPart x _ (a.complex_linear x)]
  · rw [hrqa, hiqa, ← hJqa] at hcq
    have h := congrArg (quotientLiftMap g hg R) hcq
    rw [quotientLiftMap_complex_scale g hg R Jq hJR, quotientLiftMap_apply,
      quotientLiftMap_apply] at h
    change rawClass g (rawLift g hg.1 c) =
      z • rawClass g (rawLift g hg.1 (rawRealPart g hg.1 a)) at h
    simpa only [rawLift_rawRealPart] using h

/-- Actual compact tensors are represented by their physical complex lift. -/
theorem physical_core
    (hCore : ∀ S : SmoothCcTensor g 0 1, ∃ a : CanonicalCovectorJOriginal.RawL2 g,
      a.section = CanonicalCovectorJOriginal.coreSection g S ∧
      R (S : CovectorL2 g) = CanonicalCovectorJOriginal.rawClass g a)
    (S : SmoothCcTensor g 0 1) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    ∃ a : RawL2 g, (∀ x, a.section x =
      liftReal x (CanonicalCovectorJOriginal.coreSection g S x)) ∧
      l2Realization g hg R (S : CovectorL2 g) = rawClass g a := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  obtain ⟨a, ha, hRa⟩ := hCore S
  refine ⟨rawLift g hg.1 a, ?_, ?_⟩
  · intro x
    change liftReal x (a.section x) = _
    rw [ha]
  · rw [l2Realization_apply, hRa]
    rfl

/-- Density is inherited from the native compact core through the produced onto map. -/
theorem physical_core_dense :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    DenseRange (fun S : SmoothCcTensor g 0 1 => l2Realization g hg R (S : CovectorL2 g)) := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  exact (l2Realization_bijective g hg R).2.denseRange.comp
    UniformSpace.Completion.denseRange_coe (l2Realization g hg R).continuous

/-- The actual compact-core values uniquely determine the continuous physical map. -/
theorem physical_unique
    (hCore : ∀ S : SmoothCcTensor g 0 1, ∃ a : CanonicalCovectorJOriginal.RawL2 g,
      a.section = CanonicalCovectorJOriginal.coreSection g S ∧
      R (S : CovectorL2 g) = CanonicalCovectorJOriginal.rawClass g a) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    ∀ F' : PhysicalMap g,
      (∀ S : SmoothCcTensor g 0 1, ∃ a : RawL2 g,
        (∀ x, a.section x = liftReal x (CanonicalCovectorJOriginal.coreSection g S x)) ∧
        F' (S : CovectorL2 g) = rawClass g a) → F' = l2Realization g hg R := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  intro F' hF'
  ext u
  apply congrFun (UniformSpace.Completion.denseRange_coe.equalizer F'.continuous
    (l2Realization g hg R).continuous _) u
  funext S
  change F' (S : CovectorL2 g) = l2Realization g hg R (S : CovectorL2 g)
  obtain ⟨a, ha, hFa⟩ := hF' S
  obtain ⟨b, hb, hFb⟩ := physical_core g hg R hCore S
  rw [hFa, hFb]
  apply Quotient.sound
  exact Filter.Eventually.of_forall fun x => (ha x).trans (hb x).symm
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance frameRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (CanonicalCovectorJOriginal.PhysicalL2 g)]
  [InnerProductSpace ℝ (CanonicalCovectorJOriginal.PhysicalL2 g)]
  (R : CovectorL2 g ≃ₗᵢ[ℝ] CanonicalCovectorJOriginal.PhysicalL2 g)
  (hInner : ∀ a b : CanonicalCovectorJOriginal.RawL2 g,
    ⟪CanonicalCovectorJOriginal.rawClass g a, CanonicalCovectorJOriginal.rawClass g b⟫_ℝ =
      ∫ x, CanonicalCovectorJOriginal.pair g x (a.section x) (b.section x)
        ∂CanonicalCovectorJOriginal.volume g)
  (hCore : ∀ S : SmoothCcTensor g 0 1, ∃ a : CanonicalCovectorJOriginal.RawL2 g,
    a.section = CanonicalCovectorJOriginal.coreSection g S ∧
    R (S : CovectorL2 g) = CanonicalCovectorJOriginal.rawClass g a)

include hCore in
/-- The produced core value is the canonical raw compact-tensor class. -/
theorem realRealization_core (S : SmoothCcTensor g 0 1) :
    R (S : CovectorL2 g) =
      CanonicalCovectorJOriginal.rawClass g (CanonicalCovectorJ.rawCore g S) := by
  obtain ⟨a, ha, hRa⟩ := hCore S
  rw [hRa]
  apply Quotient.sound
  exact Filter.Eventually.of_forall fun x => congrFun ha x

include hInner hCore in
/-- Different actual frame covers produce the same a.e. class, without identifying dictionaries. -/
theorem realRealization_frame_independent
    (c : ℕ → M) (hc : ∀ x : M, ∃ n,
      x ∈ Geometry.Connection.smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) (u : CovectorL2 g) :
    R u = CanonicalCovectorJ.physicalRealization g c hc u := by
  have htest (S : SmoothCcTensor g 0 1) :
      ⟪CanonicalCovectorJ.physicalRealization g c hc u, R (S : CovectorL2 g)⟫_ℝ =
        ⟪u, (S : CovectorL2 g)⟫_ℝ := by
    obtain ⟨a, ha⟩ := Quotient.exists_rep (CanonicalCovectorJ.physicalRealization g c hc u)
    change CanonicalCovectorJOriginal.rawClass g a =
      CanonicalCovectorJ.physicalRealization g c hc u at ha
    rw [← ha, realRealization_core g R hCore, hInner]
    let := CanonicalCovectorJ.physicalNormedAddCommGroup g c hc
    let := CanonicalCovectorJ.physicalNormedSpace g c hc
    let := CanonicalCovectorJ.physicalInnerProductSpace g c hc
    have h := (CanonicalCovectorJ.physicalRealization g c hc).inner_map_map u (S : CovectorL2 g)
    rw [CanonicalCovectorJ.physicalRealization_core, ← ha,
      CanonicalCovectorJ.physical_inner_eq_integral] at h
    exact h
  have hall : (fun v : CovectorL2 g =>
      ⟪CanonicalCovectorJ.physicalRealization g c hc u, R v⟫_ℝ) =
      fun v => ⟪u, v⟫_ℝ := by
    apply UniformSpace.Completion.denseRange_coe.equalizer
      (continuous_const.inner R.continuous) (continuous_const.inner continuous_id)
    funext S
    exact htest S
  apply ext_inner_right ℝ
  intro q
  obtain ⟨v, rfl⟩ := R.surjective q
  rw [R.inner_map_map, congrFun hall v]

include hInner hCore in
/-- The same Q and F work for every actual countable native frame cover. -/
theorem physical_frame_independent
    (c : ℕ → M) (hc : ∀ x : M, ∃ n,
      x ∈ Geometry.Connection.smoothOrthoOpen (I := 𝓘(ℝ, E)) (c n)) (u : CovectorL2 g) :
    letI := l2NormedGroup g hg R
    letI := l2InnerProductSpace g hg R
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    l2Realization g hg R u =
      physicalQuotientEquiv g hg.1 (CanonicalCovectorJ.physicalRealization g c hc u) := by
  let := l2NormedGroup g hg R
  let := l2InnerProductSpace g hg R
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  rw [l2Realization_apply, realRealization_frame_independent g R hInner hCore c hc u]
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance contractRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- On a fixed real normed group the continuous real scalar action is unique. -/
theorem realNormedSpace_unique {V : Type*} [NormedAddCommGroup V]
    (S T : NormedSpace ℝ V) : S = T := by
  ext r x
  exact @map_real_smul V _ S.toModule _ (by let := S; infer_instance)
    V _ T.toModule _ (by let := T; infer_instance) _
    (V →+ V) _ _ (AddMonoidHom.id V) continuous_id r x

/-- The full approved L² laws, including rough representatives and all frame covers,
are conclusions for one quotient equivalence and one produced realization. -/
theorem l2Contract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) :
    ∃ qN : NormedAddCommGroup (PhysicalL2 g),
    letI := qN
    ∃ qI : InnerProductSpace ℂ (PhysicalL2 g),
    letI := qI
    ∃ F : PhysicalMap g, L2Laws g hg (physicalQuotientEquiv g hg.1) F := by
  obtain ⟨rqN, rqS, rqI, R, Jq, _, hInt, hInner, hAdd, hSmul, hZero,
    hCore, hJraw, hJR, _⟩ := CanonicalCovectorJ.physicalQuotientLaws g hg
  let := rqN
  have hs := realNormedSpace_unique rqS rqI.toNormedSpace
  cases hs
  let := rqI
  refine ⟨l2NormedGroup g hg R, l2InnerProductSpace g hg R, l2Realization g hg R, ?_⟩
  exact ⟨l2_completeSpace g hg R,
    actual_physical_inner g hg R Jq hInt hInner hJraw hJR,
    physical_add g hg R hAdd, physical_smul g hg R Jq hJR hJraw hAdd hSmul,
    physical_zero g hg R hZero, l2Realization_bijective g hg R,
    l2Realization_norm_sq g hg R, l2Realization_J g hg R,
    physical_core g hg R hCore, physical_core_dense g hg R,
    physical_frame_independent g hg R hInner hCore, physical_unique g hg R hCore⟩
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance graphRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [FiniteDimensional ℂ E] [SigmaCompactSpace M] in
/-- A compact native one-form is determined by its actual one-slot covector. -/
theorem core_asCovector_ext
    {a b : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1)}
    (h : ∀ x, asCovector a.val x = asCovector b.val x) : a = b := by
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  exact (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, E) x) (F := ℝ) (0 : Fin 1)).symm.injective (h x)

variable (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
  (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
  (hC : ∀ a x, asCovector (C a).val x =
    (asCovector a.val x).comp (ComplexManifold.canonicalRealTangentJ x))

include hC in
/-- Each real compact form supplies its actual (1,0) complex pair. -/
def pairedCore (a : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1)) :
    ComplexCore (E := E) (M := M) := by
  refine ⟨(a, -(C a)), ?_⟩
  intro x
  ext v
  have h := congrArg (fun c => c v) (hC a x)
  simpa only [asCovector_apply, Submodule.coe_neg, DifferentialForm.neg_apply,
    ContinuousAlternatingMap.neg_apply, neg_apply,
    ContinuousLinearMap.comp_apply, neg_one_smul] using congrArg Neg.neg h

omit [FiniteDimensional ℂ E] [SigmaCompactSpace M] in
/-- Every compact complex pair is that same geometric pair, not an independent imaginary form. -/
theorem complexCore_eq_paired (a : ComplexCore (E := E) (M := M)) :
    a = pairedCore C hC a.val.1 := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply core_asCovector_ext
    intro x
    rw [a.property x, ← hC a.val.1 x]
    ext v
    simp only [pairedCore, Submodule.coe_neg, asCovector_apply, DifferentialForm.neg_apply,
      ContinuousAlternatingMap.neg_apply, neg_apply, neg_one_smul]

variable {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g)
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)

/-- Actual real and imaginary graph coordinates, with their inherited product norm. -/
def pairedGraph : graphDomain B →L[ℝ] ComplexGraphSpace g := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GraphSpace g) (GraphSpace g)
  exact e.symm.toContinuousLinearMap.comp
    ((graphDomain B).subtypeL.prod
      (-((graphDomain B).subtypeL.comp H.toContinuousLinearEquiv.toContinuousLinearMap)))

/-- The graph-coordinate map has exactly the prescribed actual values. -/
theorem pairedGraph_apply (u : graphDomain B) :
    pairedGraph B H u = WithLp.toLp 2 (u.val, -(H u).val) := rfl

/-- Both real graph coordinates contribute the physical factor two. -/
theorem pairedGraph_norm_sq (u : graphDomain B) :
    ‖pairedGraph B H u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖u.val‖ ^ 2 + ‖-(H u).val‖ ^ 2 = _
  rw [norm_neg]
  change ‖u‖ ^ 2 + ‖H u‖ ^ 2 = _
  rw [H.norm_map]
  ring

/-- The actual graph map is bounded below by its first coordinate. -/
theorem pairedGraph_antilipschitz : AntilipschitzWith 1 (pairedGraph B H) := by
  apply (pairedGraph B H).antilipschitz_of_bound
  intro u
  have h := WithLp.norm_fst_le (GraphSpace g) (pairedGraph B H u)
  change ‖u‖ ≤ ‖pairedGraph B H u‖ at h
  simpa only [NNReal.coe_one, one_mul] using h

/-- The actual paired-graph range is closed whenever the existing minimal graph is complete. -/
theorem pairedGraph_range_closed [CompleteSpace (graphDomain B)] :
    IsClosed (Set.range (pairedGraph B H)) :=
  ((pairedGraph_antilipschitz B H).isClosedEmbedding
    (pairedGraph B H).uniformContinuous).isClosed_range
variable (hHcore : ∀ a, H (coreInclusion B a) = coreInclusion B (C a))

include hC hHcore in
/-- The paired native graph is the literal complex core graph on every compact form. -/
theorem pairedGraph_core (a : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1)) :
    pairedGraph B H (coreInclusion B a) = complexCoreGraph B (pairedCore C hC a) := by
  rw [pairedGraph_apply, hHcore]
  apply WithLp.ofLp_injective 2
  change (coreGraph B a, -(coreGraph B (C a))) = (coreGraph B a, coreGraph B (-(C a)))
  rw [map_neg]

include hC hHcore in
/-- All actual complex compact graphs belong to the same paired-graph range. -/
theorem complexCoreGraph_range_subset :
    Set.range (complexCoreGraph B) ⊆ Set.range (pairedGraph B H) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨coreInclusion B a.val.1, ?_⟩
  rw [pairedGraph_core C hC B H hHcore]
  congr 1
  exact (complexCore_eq_paired C hC a).symm

include hC hHcore in
/-- The true complex minimal domain is exactly the graph of the already produced real J. -/
theorem complexGraphDomain_eq_paired [CompleteSpace (graphDomain B)]
    (hDense : DenseRange (coreInclusion B)) (w : ComplexGraphSpace g) :
    w ∈ complexGraphDomain B ↔
      ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val) := by
  change w ∈ closure (Set.range (complexCoreGraph B)) ↔ _
  constructor
  · intro hw
    have hr := closure_minimal (complexCoreGraph_range_subset C hC B H hHcore)
      (pairedGraph_range_closed B H) hw
    obtain ⟨u, hu⟩ := hr
    exact ⟨u, hu.symm⟩
  · rintro ⟨u, rfl⟩
    have hu := mem_closure_image (pairedGraph B H).continuous.continuousAt (hDense u)
    apply closure_mono _ hu
    rintro _ ⟨v, ⟨a, rfl⟩, rfl⟩
    exact ⟨pairedCore C hC a, (pairedGraph_core C hC B H hHcore a).symm⟩

/-- Every element of the literal closure is the limit of an actual complex compact sequence. -/
theorem complexGraph_core_sequence (w : complexGraphDomain B) :
    ∃ a : ℕ → ComplexCore (E := E) (M := M),
      Tendsto (fun n => complexCoreGraph B (a n)) atTop (𝓝 w.val) := by
  have hw : w.val ∈ closure (Set.range (complexCoreGraph B)) := w.property
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hw
  choose a ha using hv
  refine ⟨a, ?_⟩
  convert ht using 1
  funext n
  exact ha n
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance graphHilbertRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g)
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  (hd : ∀ w : ComplexGraphSpace g, w ∈ complexGraphDomain B ↔
    ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val))

/-- The proved range identity restricts the actual paired graph to its original closure. -/
def pairedGraphToDomain : graphDomain B →L[ℝ] complexGraphDomain B :=
  (pairedGraph B H).codRestrict (complexGraphDomain B) fun u => (hd _).mpr ⟨u, rfl⟩

/-- The paired graph is injective because its first native coordinate is unchanged. -/
theorem pairedGraphToDomain_injective : Function.Injective (pairedGraphToDomain B H hd) := by
  intro u v huv
  apply (pairedGraph_antilipschitz B H).injective
  exact congrArg Subtype.val huv

/-- Surjectivity is precisely the proved literal closure identity. -/
theorem pairedGraphToDomain_surjective : Function.Surjective (pairedGraphToDomain B H hd) := by
  intro w
  obtain ⟨u, hu⟩ := (hd w.val).mp w.property
  exact ⟨u, Subtype.ext hu.symm⟩

/-- The real graph identification is produced with explicit bounds in both directions. -/
def graphEquiv : graphDomain B ≃L[ℝ] complexGraphDomain B := by
  let e := LinearEquiv.ofBijective (pairedGraphToDomain B H hd).toLinearMap
    ⟨pairedGraphToDomain_injective B H hd, pairedGraphToDomain_surjective B H hd⟩
  apply e.toContinuousLinearEquivOfBounds 2 1
  · intro u
    have hn := pairedGraph_norm_sq B H u
    change ‖e u‖ ^ 2 = 2 * ‖u‖ ^ 2 at hn
    nlinarith [norm_nonneg (e u), norm_nonneg u, sq_nonneg ‖u‖]
  · intro w
    have hn := pairedGraph_norm_sq B H (e.symm w)
    change ‖e (e.symm w)‖ ^ 2 = 2 * ‖e.symm w‖ ^ 2 at hn
    rw [e.apply_symm_apply] at hn
    nlinarith [norm_nonneg w, norm_nonneg (e.symm w), sq_nonneg ‖e.symm w‖]

/-- The real equivalence has the prescribed native paired coordinates. -/
theorem graphEquiv_apply (u : graphDomain B) :
    (graphEquiv B H hd u).val = WithLp.toLp 2 (u.val, -(H u).val) := rfl

/-- The graph equivalence has exactly the physical factor two. -/
theorem graphEquiv_norm_sq (u : graphDomain B) :
    ‖graphEquiv B H hd u‖ ^ 2 = 2 * ‖u‖ ^ 2 := pairedGraph_norm_sq B H u

/-- Conjugating the actual real J supplies an isometric graph rotation. -/
def graphRotation : complexGraphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B := by
  let K := graphEquiv B H hd
  let e := (K.symm.trans H.toContinuousLinearEquiv).trans K
  refine { e.toLinearEquiv with norm_map' := ?_ }
  intro w
  have h₁ := graphEquiv_norm_sq B H hd (H (K.symm w))
  have h₂ := graphEquiv_norm_sq B H hd (K.symm w)
  change ‖e w‖ ^ 2 = 2 * ‖H (K.symm w)‖ ^ 2 at h₁
  change ‖K (K.symm w)‖ ^ 2 = 2 * ‖K.symm w‖ ^ 2 at h₂
  rw [H.norm_map] at h₁
  rw [K.apply_symm_apply] at h₂
  change ‖e w‖ = ‖w‖
  nlinarith [norm_nonneg (e w), norm_nonneg w]

/-- The rotation and actual graph equivalence intertwine by construction. -/
theorem graphRotation_graphEquiv (u : graphDomain B) :
    graphRotation B H hd (graphEquiv B H hd u) = graphEquiv B H hd (H u) := by
  change graphEquiv B H hd (H ((graphEquiv B H hd).symm (graphEquiv B H hd u))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable (hH : ∀ u, H (H u) = -u)

include hH in
/-- The produced graph rotation squares to minus the identity, including rank zero. -/
theorem graphRotation_square (w : complexGraphDomain B) :
    graphRotation B H hd (graphRotation B H hd w) = -w := by
  obtain ⟨u, rfl⟩ := (graphEquiv B H hd).surjective w
  rw [graphRotation_graphEquiv, graphRotation_graphEquiv, hH]
  exact (graphEquiv B H hd).map_neg u

/-- The actual complex Hilbert structure retains the inherited real norm and topology. -/
abbrev graphInnerProductSpace : InnerProductSpace ℂ (complexGraphDomain B) :=
  Rotation.compatibleInnerProductSpace (graphRotation B H hd) (graphRotation_square B H hd hH)

include hH in
/-- Rotation has literal real/imaginary native graph coordinates. -/
theorem graphRotation_coordinates (w : complexGraphDomain B) :
    (graphRotation B H hd w).val = WithLp.toLp 2 (-w.val.snd, w.val.fst) := by
  obtain ⟨u, rfl⟩ := (graphEquiv B H hd).surjective w
  rw [graphRotation_graphEquiv, graphEquiv_apply, graphEquiv_apply, hH]
  apply WithLp.ofLp_injective 2
  change ((H u).val, -(-u).val) = (-(-(H u).val), u.val)
  simp only [Submodule.coe_neg, neg_neg]

/-- Complex multiplication is the required componentwise rotation on the original graph. -/
theorem graph_complex_smul (z : ℂ) (w : complexGraphDomain B) :
    letI := graphInnerProductSpace B H hd hH
    (z • w).val = WithLp.toLp 2
      (z.re • w.val.fst - z.im • w.val.snd, z.im • w.val.fst + z.re • w.val.snd) := by
  let := graphInnerProductSpace B H hd hH
  change (z.re • w + z.im • graphRotation B H hd w).val = _
  change z.re • w.val + z.im • (graphRotation B H hd w).val = _
  rw [graphRotation_coordinates B H hd hH]
  apply WithLp.ofLp_injective 2
  change (z.re • w.val.fst + z.im • -w.val.snd,
    z.re • w.val.snd + z.im • w.val.fst) = _
  simp only [smul_neg, sub_eq_add_neg, add_comm]

/-- The real scalar action is unchanged by the produced complex dictionary. -/
theorem graph_real_smul (t : ℝ) (w : complexGraphDomain B) :
    letI := graphInnerProductSpace B H hd hH
    (t : ℂ) • w = t • w :=
  Rotation.real_smul (graphRotation B H hd) (graphRotation_square B H hd hH) t w

/-- The same real graph equivalence intertwines J with multiplication by i. -/
theorem graphEquiv_J (u : graphDomain B) :
    letI := graphInnerProductSpace B H hd hH
    graphEquiv B H hd (H u) = Complex.I • graphEquiv B H hd u := by
  let := graphInnerProductSpace B H hd hH
  change _ = Complex.I.re • graphEquiv B H hd u +
    Complex.I.im • graphRotation B H hd (graphEquiv B H hd u)
  simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]
  exact (graphRotation_graphEquiv B H hd u).symm
/-- The produced Hermitian product is the literal physical graph pairing. -/
theorem graph_inner_eq (u v : complexGraphDomain B) :
    letI := graphInnerProductSpace B H hd hH
    ⟪u, v⟫_ℂ = complexGraphPair B u v := by
  let := graphInnerProductSpace B H hd hH
  change (1 : ℂ) * ((⟪u, v⟫_ℝ : ℂ) + Complex.I *
    (⟪graphRotation B H hd u, v⟫_ℝ : ℂ)) = _
  rw [one_mul]
  change ((⟪u.val, v.val⟫_ℝ : ℂ) + Complex.I *
    (⟪(graphRotation B H hd u).val, v.val⟫_ℝ : ℂ)) = _
  rw [graphRotation_coordinates B H hd hH, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  change (((⟪u.val.fst, v.val.fst⟫_ℝ + ⟪u.val.snd, v.val.snd⟫_ℝ : ℝ) : ℂ) +
    Complex.I * ((⟪-u.val.snd, v.val.fst⟫_ℝ + ⟪u.val.fst, v.val.snd⟫_ℝ : ℝ) : ℂ)) = _
  rw [inner_neg_left]
  unfold complexGraphPair
  push_cast
  ring

/-- The literal closed graph is complete before any complex scalar structure is produced. -/
theorem complexGraph_complete : CompleteSpace (complexGraphDomain B) := by
  have : IsClosed (complexGraphDomain B : Set (ComplexGraphSpace g)) :=
    (LinearMap.range (complexCoreGraph B)).isClosed_topologicalClosure
  infer_instance
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
/-- Algebraic transport of conjugate symmetry through a surjective realization. -/
theorem energy_transfer_conj {V W : Type*} (K : V → W) (hK : Function.Surjective K)
    (e : V → V → ℂ) (q : W → W → ℂ)
    (hq : ∀ u v, q (K u) (K v) = 2 * e u v)
    (he : ∀ u v, star (e v u) = e u v) (w z : W) : star (q z w) = q w z := by
  obtain ⟨u, rfl⟩ := hK w
  obtain ⟨v, rfl⟩ := hK z
  rw [hq, hq, star_mul, star_ofNat, he]
  exact mul_comm _ _

/-- Complexification of an actual real derivative pairing, conjugate-first. -/
def derivativeComplexPair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b c d : V) : ℂ :=
  ((⟪a, c⟫_ℝ + ⟪b, d⟫_ℝ : ℝ) : ℂ) +
    Complex.I * ((⟪a, d⟫_ℝ - ⟪b, c⟫_ℝ : ℝ) : ℂ)

/-- Literal real-coordinate expansion proves conjugate linearity. -/
theorem derivativeComplexPair_left {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (z : ℂ) (a b c d : V) :
    derivativeComplexPair (z.re • a - z.im • b) (z.im • a + z.re • b) c d =
      star z * derivativeComplexPair a b c d := by
  apply Complex.ext <;>
    simp only [derivativeComplexPair, inner_sub_left, inner_add_left, real_inner_smul_left,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] <;> ring

/-- Literal real-coordinate expansion proves linearity in the second argument. -/
theorem derivativeComplexPair_right {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (z : ℂ) (a b c d : V) :
    derivativeComplexPair a b (z.re • c - z.im • d) (z.im • c + z.re • d) =
      z * derivativeComplexPair a b c d := by
  apply Complex.ext <;>
    simp only [derivativeComplexPair, inner_sub_right, inner_add_right, real_inner_smul_right,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance energyRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g)
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  (hd : ∀ w : ComplexGraphSpace g, w ∈ complexGraphDomain B ↔
    ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val))
  (hH : ∀ u, H (H u) = -u)
  (hEnergy : ∀ u v, energy B (H u) (H v) = energy B u v)

/-- The inherited real inner product of the literal closed complex graph. -/
local instance energyOriginalRealInner : InnerProductSpace ℝ (complexGraphDomain B) :=
  inferInstance
/-- The inherited real normed-space structure of the literal closed complex graph. -/
local instance energyOriginalRealSpace : NormedSpace ℝ (complexGraphDomain B) :=
  inferInstance

include hH hEnergy in
/-- Integrated real energy is skew under one J, from its actual two-J invariance. -/
theorem real_energy_J_skew (u v : graphDomain B) :
    energy B u (H v) = -energy B (H u) v := by
  exact (hEnergy u (H v)).symm.trans
    ((congrArg (energy B (H u)) (hH v)).trans ((energy B (H u)).map_neg v))

/-- The four real derivative pairings of an actual paired graph, with signs exposed. -/
theorem paired_graph_energy_expansion (u v : graphDomain B)
    (w z : complexGraphDomain B)
    (hw : w.val = WithLp.toLp 2 (u.val, -(H u).val))
    (hz : z.val = WithLp.toLp 2 (v.val, -(H v).val)) :
    complexGraphEnergy B w z =
      ((energy B u v + energy B (H u) (H v) : ℝ) : ℂ) +
      Complex.I * ((-energy B u (H v) + energy B (H u) v : ℝ) : ℂ) := by
  unfold complexGraphEnergy
  rw [hw, hz]
  change (((⟪u.val.snd, v.val.snd⟫_ℝ +
      ⟪-(H u).val.snd, -(H v).val.snd⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪u.val.snd, -(H v).val.snd⟫_ℝ -
        ⟪-(H u).val.snd, v.val.snd⟫_ℝ : ℝ) : ℂ)) = _
  simp only [inner_neg_right, inner_neg_left, sub_neg_eq_add, neg_neg]
  rfl

/-- The factor-two identity uses only the real invariance and skew identities. -/
theorem four_real_pairings (a b c d : ℝ) (hb : b = a) (hc : c = -d) :
    ((a + b : ℝ) : ℂ) + Complex.I * ((-c + d : ℝ) : ℂ) =
      2 * ((a : ℂ) + Complex.I * (d : ℂ)) := by
  rw [hb, hc]
  push_cast
  ring

include hH hEnergy in
/-- The literal complex graph energy has exactly twice the original Hermitian energy. -/
theorem paired_graph_energy_of_coordinates (u v : graphDomain B)
    (w z : complexGraphDomain B)
    (hw : w.val = WithLp.toLp 2 (u.val, -(H u).val))
    (hz : z.val = WithLp.toLp 2 (v.val, -(H v).val)) :
    complexGraphEnergy B w z =
      2 * PhysicalComplexCovectorOriginal.realGraphEnergy B H u v := by
  rw [paired_graph_energy_expansion B H u v w z hw hz]
  exact four_real_pairings (energy B u v) (energy B (H u) (H v))
    (energy B u (H v)) (energy B (H u) v)
    (hEnergy u v) (real_energy_J_skew B H hH hEnergy u v)

include hH hEnergy in
/-- The actual produced graph equivalence preserves the full factor-two physical energy. -/
theorem paired_graph_energy (u v : graphDomain B) :
    complexGraphEnergy B (graphEquiv B H hd u) (graphEquiv B H hd v) =
      2 * PhysicalComplexCovectorOriginal.realGraphEnergy B H u v :=
  paired_graph_energy_of_coordinates B H hH hEnergy u v _ _
    (graphEquiv_apply B H hd u) (graphEquiv_apply B H hd v)
include hd hH hEnergy in
/-- The literal graph energy is Hermitian, from the actual integrated real form. -/
theorem graph_energy_conj
    (hc : ∀ u v, star (PhysicalComplexCovectorOriginal.realGraphEnergy B H v u) =
      PhysicalComplexCovectorOriginal.realGraphEnergy B H u v)
    (w z : complexGraphDomain B) :
    star (complexGraphEnergy B z w) = complexGraphEnergy B w z :=
  energy_transfer_conj (graphEquiv B H hd) (graphEquiv B H hd).surjective
    (PhysicalComplexCovectorOriginal.realGraphEnergy B H) (complexGraphEnergy B)
    (paired_graph_energy B H hd hH hEnergy) hc w z

section ScalarEnergy
variable [SMul ℂ (complexGraphDomain B)]
  (hS : ∀ (z : ℂ) (w : complexGraphDomain B),
    (z • w).val = WithLp.toLp 2
      (z.re • w.val.fst - z.im • w.val.snd, z.im • w.val.fst + z.re • w.val.snd))

include hS in
/-- Actual componentwise complex multiplication makes the physical energy conjugate-linear. -/
theorem graph_energy_smul_left (c : ℂ) (w z : complexGraphDomain B) :
    complexGraphEnergy B (c • w) z = star c * complexGraphEnergy B w z := by
  unfold complexGraphEnergy
  rw [hS c w]
  exact derivativeComplexPair_left c w.val.fst.snd w.val.snd.snd z.val.fst.snd z.val.snd.snd

include hS in
/-- Actual componentwise complex multiplication makes the second energy argument linear. -/
theorem graph_energy_smul_right (c : ℂ) (w z : complexGraphDomain B) :
    complexGraphEnergy B w (c • z) = c * complexGraphEnergy B w z := by
  unfold complexGraphEnergy
  rw [hS c z]
  exact derivativeComplexPair_right c w.val.fst.snd w.val.snd.snd z.val.fst.snd z.val.snd.snd
end ScalarEnergy
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

/-- A continuous real-linear map commuting with i is a complex continuous linear map. -/
def complexCLMOfI {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ V] [NormedSpace ℂ W] [NormedSpace ℝ V] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ W]
    (A : V →L[ℝ] W) (hA : ∀ v, A (Complex.I • v) = Complex.I • A v) : V →L[ℂ] W where
  toFun := A
  map_add' := A.map_add
  map_smul' z v := by
    have hz : z • v = z.re • v + z.im • (Complex.I • v) := by
      rw [← IsScalarTower.algebraMap_smul ℂ z.re v,
        ← IsScalarTower.algebraMap_smul ℂ z.im (Complex.I • v)]
      change z • v = (z.re : ℂ) • v + (z.im : ℂ) • (Complex.I • v)
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    rw [hz, map_add, map_smul, map_smul, hA]
    rw [← IsScalarTower.algebraMap_smul ℂ z.re (A v),
      ← IsScalarTower.algebraMap_smul ℂ z.im (Complex.I • A v)]
    change (z.re : ℂ) • A v + (z.im : ℂ) • (Complex.I • A v) = z • A v
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  cont := A.continuous

/-- A real mass map intertwining the proved rotation acquires complex linearity. -/
def complexCLMOfRotation {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (J : V ≃ₗᵢ[ℝ] V) (hJ : ∀ v, J (J v) = -v)
    (A : letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
      V →L[ℝ] W) (hA : ∀ v, A (J v) = Complex.I • A v) :
    letI := Rotation.compatibleInnerProductSpace J hJ
    V →L[ℂ] W := by
  letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  letI := Rotation.compatibleInnerProductSpace J hJ
  letI : IsScalarTower ℝ ℂ V := Rotation.scalarTower J hJ
  apply complexCLMOfI A
  intro v
  change A (Complex.I.re • v + Complex.I.im • J v) = _
  simpa only [Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add] using hA v

/-- Surjective coordinates transfer the geometric rotation through the same mass map. -/
theorem mass_rotation_transfer {V W U Q : Type*} [SMul ℂ Q]
    (K : V → W) (hK : Function.Surjective K) (A : W → Q) (F : U → Q)
    (m : V → U) (H : V → V) (R : W → W) (J : U → U)
    (hAK : ∀ v, A (K v) = F (m v)) (hRK : ∀ v, R (K v) = K (H v))
    (hm : ∀ v, m (H v) = J (m v)) (hF : ∀ u, F (J u) = Complex.I • F u)
    (w : W) : A (R w) = Complex.I • A w := by
  obtain ⟨v, rfl⟩ := hK w
  rw [hRK, hAK, hm, hF, hAK]

open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance massRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
  (F : PhysicalMap g) (B : CoreMaps g) (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  (hd : ∀ w : ComplexGraphSpace g, w ∈ complexGraphDomain B ↔
    ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val))
  (hH : ∀ u, H (H u) = -u)

/-- The inherited real normed-space structure of the literal closed complex graph. -/
local instance graphOriginalRealSpace : NormedSpace ℝ (complexGraphDomain B) := inferInstance

/-- The actual real mass map uses the SAME physical realization and real graph projection. -/
def graphMassReal :
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    complexGraphDomain B →L[ℝ] PhysicalL2 g := by
  letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  exact F.comp ((realize B).comp (graphEquiv B H hd).symm.toContinuousLinearMap)

/-- Its value on the paired graph is the original native physical mass. -/
theorem graphMassReal_graphEquiv (u : graphDomain B) :
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    graphMassReal g F B H hd (graphEquiv B H hd u) = F (realize B u) := by
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  change F (realize B ((graphEquiv B H hd).symm (graphEquiv B H hd u))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable (hMass : ∀ u, realize B (H u) = CanonicalCovectorJ.l2JEquiv g hg.1 (realize B u))
  (hFJ : ∀ u, F (CanonicalCovectorJ.l2JEquiv g hg.1 u) = Complex.I • F u)

include hMass hFJ in
/-- The real physical mass map intertwines the actual closed-graph rotation. -/
theorem graphMassReal_rotation (w : complexGraphDomain B) :
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    graphMassReal g F B H hd (graphRotation B H hd w) =
      Complex.I • graphMassReal g F B H hd w := by
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  exact mass_rotation_transfer (graphEquiv B H hd) (graphEquiv B H hd).surjective
    (graphMassReal g F B H hd) F (realize B) H (graphRotation B H hd)
    (CanonicalCovectorJ.l2JEquiv g hg.1) (graphMassReal_graphEquiv g F B H hd)
    (graphRotation_graphEquiv B H hd) hMass hFJ w

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The graph coordinates have the original mass coordinate before complex structures. -/
theorem graphEquiv_first_mass (u : graphDomain B) :
    (graphEquiv B H hd u).val.fst.fst = realize B u :=
  congrArg (fun w : ComplexGraphSpace g => w.fst.fst) (graphEquiv_apply B H hd u)

/-- The real mass map is literally the physical first coordinate. -/
theorem graphMassReal_coordinates (w : complexGraphDomain B) :
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    graphMassReal g F B H hd w = F w.val.fst.fst := by
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  obtain ⟨u, rfl⟩ := (graphEquiv B H hd).surjective w
  exact (graphMassReal_graphEquiv g F B H hd u).trans
    (congrArg F (graphEquiv_first_mass g B H hd u).symm)

/-- Real mass range density uses the original realization and graph equivalence. -/
theorem graphMassReal_dense (hFsurj : Function.Surjective F)
    (hReal : DenseRange (realize B)) :
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    DenseRange (graphMassReal g F B H hd) := by
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  have h := hFsurj.denseRange.comp hReal F.continuous
  exact h.comp (graphEquiv B H hd).symm.surjective.denseRange
    (F.continuous.comp (realize B).continuous)

include hMass hFJ in
/-- The physical mass projection on the actual complex minimal graph is produced. -/
def graphMass :
    letI := graphInnerProductSpace B H hd hH
    complexGraphDomain B →L[ℂ] PhysicalL2 g :=
  complexCLMOfRotation (graphRotation B H hd) (graphRotation_square B H hd hH)
    (graphMassReal g F B H hd) (graphMassReal_rotation g hg F B H hd hMass hFJ)

/-- The produced mass map has the original geometric value on every paired graph. -/
theorem graphMass_graphEquiv (u : graphDomain B) :
    letI := graphInnerProductSpace B H hd hH
    graphMass g hg F B H hd hH hMass hFJ (graphEquiv B H hd u) = F (realize B u) :=
  graphMassReal_graphEquiv g F B H hd u

/-- It is literally the SAME F applied to the first physical mass coordinate. -/
theorem graphMass_coordinates (w : complexGraphDomain B) :
    letI := graphInnerProductSpace B H hd hH
    graphMass g hg F B H hd hH hMass hFJ w = F w.val.fst.fst :=
  graphMassReal_coordinates g F B H hd w

/-- The complex mass map keeps the actual real mass projection and graph inverse. -/
theorem graphMass_apply (w : complexGraphDomain B) :
    letI := graphInnerProductSpace B H hd hH
    graphMass g hg F B H hd hH hMass hFJ w =
      F (realize B ((graphEquiv B H hd).symm w)) := rfl

/-- The mass projection remains injective on the actual minimal graph. -/
theorem graphMass_injective (hFinj : Function.Injective F)
    (hReal : Function.Injective (realize B)) :
    letI := graphInnerProductSpace B H hd hH
    Function.Injective (graphMass g hg F B H hd hH hMass hFJ) := by
  let := graphInnerProductSpace B H hd hH
  intro u v huv
  apply (graphEquiv B H hd).symm.injective
  apply hReal
  apply hFinj
  exact huv

/-- The range is dense because both the original mass projection and physical realization are. -/
theorem graphMass_dense (hFsurj : Function.Surjective F)
    (hReal : DenseRange (realize B)) :
    letI := graphInnerProductSpace B H hd hH
    DenseRange (graphMass g hg F B H hd hH hMass hFJ) :=
  graphMassReal_dense g F B H hd hFsurj hReal

/-- The real physical mass estimate is proved before introducing complex scalars. -/
theorem graphMassReal_norm_le (hFnorm : ∀ u, ‖F u‖ ^ 2 = 2 * ‖u‖ ^ 2)
    (w : complexGraphDomain B) :
    letI : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
    ‖graphMassReal g F B H hd w‖ ≤ ‖w‖ := by
  let : NormedSpace ℝ (PhysicalL2 g) := NormedSpace.restrictScalars ℝ ℂ _
  obtain ⟨u, rfl⟩ := (graphEquiv B H hd).surjective w
  have hp := congrArg norm (graphMassReal_graphEquiv g F B H hd u)
  have hf := hFnorm (realize B u)
  have hk := graphEquiv_norm_sq B H hd u
  have hr := WithLp.norm_fst_le (CovectorL2 g) u.val
  change ‖realize B u‖ ≤ ‖u‖ at hr
  have hs : ‖realize B u‖ ^ 2 ≤ ‖u‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hr
  have hb : ‖F (realize B u)‖ ≤ ‖graphEquiv B H hd u‖ := by
    nlinarith [norm_nonneg (F (realize B u)), norm_nonneg (graphEquiv B H hd u)]
  exact hp.trans_le hb

/-- The physical mass projection is contractive for the inherited complex graph norm. -/
theorem graphMass_norm_le (hFnorm : ∀ u, ‖F u‖ ^ 2 = 2 * ‖u‖ ^ 2)
    (w : complexGraphDomain B) :
    letI := graphInnerProductSpace B H hd hH
    ‖graphMass g hg F B H hd hH hMass hFJ w‖ ≤ ‖w‖ :=
  graphMassReal_norm_le g F B H hd hFnorm w

/-- The actual complex operator norm of the mass map is at most one. -/
theorem graphMass_opNorm_le (hFnorm : ∀ u, ‖F u‖ ^ 2 = 2 * ‖u‖ ^ 2) :
    letI := graphInnerProductSpace B H hd hH
    ‖graphMass g hg F B H hd hH hMass hFJ‖ ≤ 1 := by
  let := graphInnerProductSpace B H hd hH
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  simpa only [one_mul] using graphMass_norm_le g hg F B H hd hH hMass hFJ hFnorm w
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance coreRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

omit [FiniteDimensional ℂ E] [SigmaCompactSpace M] in
/-- The actual compact complex section is the canonical lift of its real component. -/
theorem complexCoreSection_lift (a : ComplexCore (E := E) (M := M)) (x : M) :
    complexCoreSection a x = liftReal x (asCovector a.val.1.val x) := by
  ext v
  have h := congrArg (fun c => c v) (a.property x)
  change asCovector a.val.2.val x v =
    -asCovector a.val.1.val x (ComplexManifold.canonicalRealTangentJ x v) at h
  change (asCovector a.val.1.val x v : ℂ) +
    Complex.I * (asCovector a.val.2.val x v : ℂ) = _
  rw [h]
  change _ = (asCovector a.val.1.val x v : ℂ) -
    Complex.I * (asCovector a.val.1.val x (ComplexManifold.canonicalRealTangentJ x v) : ℂ)
  push_cast
  ring

variable {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g)

/-- The real part retains precisely the two actual real derivative energies. -/
theorem complexGraphEnergy_re (u v : complexGraphDomain B) :
    (complexGraphEnergy B u v).re =
      ⟪u.val.fst.snd, v.val.fst.snd⟫_ℝ + ⟪u.val.snd.snd, v.val.snd.snd⟫_ℝ := by
  simp only [complexGraphEnergy, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]

/-- The core energy is the literal physical sum of both derivative component energies. -/
theorem complexCore_energy
    (hE : ∀ a b, energy B (coreInclusion B a) (coreInclusion B b) =
      coreEnergy g a.val b.val) (a : ComplexCore (E := E) (M := M)) :
    (complexGraphEnergy B (complexCoreInclusion B a) (complexCoreInclusion B a)).re =
      coreEnergy g a.val.1.val a.val.1.val + coreEnergy g a.val.2.val a.val.2.val := by
  rw [complexGraphEnergy_re]
  exact congrArg₂ (· + ·) (hE a.val.1 a.val.1) (hE a.val.2 a.val.2)

variable [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
  (F : PhysicalMap g)

/-- The same physical realization supplies the actual compact complex representative. -/
theorem complexCore_raw (hB : CoreMapIdentities B)
    (hF : ∀ S : SmoothCcTensor g 0 1, ∃ a : RawL2 g,
      (∀ x, a.section x = liftReal x (CanonicalCovectorJOriginal.coreSection g S x)) ∧
      F (S : CovectorL2 g) = rawClass g a)
    (a : ComplexCore (E := E) (M := M)) :
    ∃ q : RawL2 g, (∀ x, q.section x = complexCoreSection a x) ∧
      F (oneL2 B a.val.1) = rawClass g q := by
  obtain ⟨q, hq, hclass⟩ := hF (B.one a.val.1)
  refine ⟨q, ?_, hclass⟩
  intro x
  calc
    q.section x = liftReal x (CanonicalCovectorJOriginal.coreSection g (B.one a.val.1) x) := hq x
    _ = liftReal x (asCovector a.val.1.val x) :=
      congrArg (liftReal x) (CanonicalMinimalHodgeJ.coreSection_one g B hB a.val.1 x)
    _ = complexCoreSection a x := (complexCoreSection_lift a x).symm

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end


noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance normRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} (B : CoreMaps g)
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  (hd : ∀ w : ComplexGraphSpace g, w ∈ complexGraphDomain B ↔
    ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val))
  (hH : ∀ u, H (H u) = -u)
  (hEnergy : ∀ u v, energy B (H u) (H v) = energy B u v)

variable [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
  (F : PhysicalMap g)

/-- Pure real arithmetic in the exact norm/energy decomposition. -/
theorem norm_energy_arithmetic (a b c d e : ℝ)
    (ha : a = 2 * b) (hb : c = 2 * d) (ht : d + e = b) : a = c + 2 * e := by
  linarith

include hH hEnergy in
omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The real part of the physical graph energy has the literal factor two. -/
theorem graph_energy_self_re
    (hSelf : ∀ u, PhysicalComplexCovectorOriginal.realGraphEnergy B H u u =
      (energy B u u : ℂ)) (u : graphDomain B) :
    (complexGraphEnergy B (graphEquiv B H hd u) (graphEquiv B H hd u)).re =
      2 * energy B u u := by
  have h := (paired_graph_energy B H hd hH hEnergy u u).trans
    (congrArg (fun z : ℂ => 2 * z) (hSelf u))
  have hr (t : ℝ) : ((2 : ℂ) * (t : ℂ)).re = 2 * t := by simp
  exact (congrArg Complex.re h).trans (hr _)

/-- Norm and energy pass along a surjective map without unfolding its geometric model. -/
theorem norm_energy_transfer {U V W : Type*}
    [SeminormedAddCommGroup U] [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    (K : U → V) (hK : Function.Surjective K) (P : V → W) (m : U → W)
    (a e : U → ℝ) (q : V → ℝ)
    (hKn : ∀ u, ‖K u‖ ^ 2 = 2 * ‖u‖ ^ 2)
    (hm : ∀ u, ‖m u‖ ^ 2 = 2 * a u)
    (ht : ∀ u, a u + e u = ‖u‖ ^ 2)
    (hp : ∀ u, P (K u) = m u) (he : ∀ u, q (K u) = 2 * e u) (w : V) :
    ‖w‖ ^ 2 = ‖P w‖ ^ 2 + q w := by
  obtain ⟨u, rfl⟩ := hK w
  rw [hp, he]
  exact norm_energy_arithmetic _ _ _ _ _ (hKn u) (hm u) (ht u)

include hH hEnergy in
/-- The same physical mass and derivative energy exactly decompose the inherited graph norm. -/
theorem graph_norm_decomposition
    (hFnorm : ∀ u, ‖F u‖ ^ 2 = 2 * ‖u‖ ^ 2)
    (hTotal : ∀ u, ‖realize B u‖ ^ 2 + energy B u u = ‖u‖ ^ 2)
    (hSelf : ∀ u, PhysicalComplexCovectorOriginal.realGraphEnergy B H u u =
      (energy B u u : ℂ))
    (P : complexGraphDomain B → PhysicalL2 g)
    (hP : ∀ u, P (graphEquiv B H hd u) = F (realize B u))
    (w : complexGraphDomain B) :
    ‖w‖ ^ 2 = ‖P w‖ ^ 2 + (complexGraphEnergy B w w).re :=
  norm_energy_transfer (graphEquiv B H hd) (graphEquiv B H hd).surjective P
    (fun u => F (realize B u)) (fun u => ‖realize B u‖ ^ 2) (fun u => energy B u u)
    (fun w => (complexGraphEnergy B w w).re) (graphEquiv_norm_sq B H hd)
    (fun u => hFnorm (realize B u)) hTotal hP (graph_energy_self_re B H hd hH hEnergy hSelf) w

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

noncomputable section
open DifferentialGeometry Bundle Filter MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance graphContractRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
  (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) (F : PhysicalMap g)

/-- The literal domain information needed for the complex graph construction. -/
structure GraphInputs (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) : Prop where
  /-- The real graph is complete. -/
  complete : CompleteSpace (graphDomain B)
  /-- The actual real compact core is dense. -/
  dense : DenseRange (coreInclusion B)
  /-- The actual mass map is injective. -/
  mass_inj : Function.Injective (realize B)
  /-- The actual mass map has dense range. -/
  mass_dense : DenseRange (realize B)
  /-- The mass and energy give the real graph norm. -/
  total : ∀ u, ‖realize B u‖ ^ 2 + energy B u u = ‖u‖ ^ 2
  /-- The real energy on compact forms is the physical integral. -/
  core_energy : ∀ a b, energy B (coreInclusion B a) (coreInclusion B b) =
    coreEnergy g a.val b.val
  /-- Original physical core identifications. -/
  core_maps : CoreMapIdentities B
  /-- Pointwise geometric action of the compact-core rotation. -/
  core_action : ∀ a x, asCovector (C a).val x =
    (asCovector a.val x).comp (ComplexManifold.canonicalRealTangentJ x)
  /-- The closed rotation extends the compact action. -/
  extends_core : ∀ a, H (coreInclusion B a) = coreInclusion B (C a)
  /-- It acts by the actual physical rotation on mass. -/
  mass_action : ∀ u, realize B (H u) = CanonicalCovectorJ.l2JEquiv g hg.1 (realize B u)
  /-- The closed rotation squares to minus identity. -/
  square : ∀ u, H (H u) = -u
  /-- It preserves the actual real energy. -/
  energy_action : ∀ u v, energy B (H u) (H v) = energy B u v
  /-- The original complex energy is Hermitian. -/
  conjugate : ∀ u v, star (PhysicalComplexCovectorOriginal.realGraphEnergy B H u v) =
    PhysicalComplexCovectorOriginal.realGraphEnergy B H v u
  /-- Its diagonal is the original real energy. -/
  self : ∀ u, PhysicalComplexCovectorOriginal.realGraphEnergy B H u u = (energy B u u : ℂ)

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- Produce the literal paired-domain characterization from the extracted actual facts. -/
theorem graphInputs_domain (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    ∀ w : ComplexGraphSpace g, w ∈ complexGraphDomain B ↔
      ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val) := by
  let := D.complete
  exact complexGraphDomain_eq_paired C D.core_action B H D.extends_core D.dense

/-- The already proved physical L² facts used by the graph construction. -/
structure MassInputs : Prop where
  /-- The SAME physical map is bijective. -/
  bijective : Function.Bijective F
  /-- It has the literal unnormalized factor two. -/
  norm_sq : ∀ u, ‖F u‖ ^ 2 = 2 * ‖u‖ ^ 2
  /-- It intertwines the canonical rotation. -/
  rotation : ∀ u, F (CanonicalCovectorJ.l2JEquiv g hg.1 u) = Complex.I • F u
  /-- Its compact representatives are the actual lifted covectors. -/
  core : ∀ S : SmoothCcTensor g 0 1, ∃ a : RawL2 g,
    (∀ x, a.section x = liftReal x (CanonicalCovectorJOriginal.coreSection g S x)) ∧
    F (S : CovectorL2 g) = rawClass g a

/-- Extract the needed mass facts without changing the whole L² contract. -/
theorem massInputs (hF : L2Laws g hg Q F) : MassInputs g hg F :=
  ⟨hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1,
    hF.2.2.2.2.2.2.2.2.1⟩

/-- Share the actual produced Hilbert dictionary without repeated reducible expansion. -/
@[instance_reducible]
def graphInputInner (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    InnerProductSpace ℂ (complexGraphDomain B) :=
  graphInnerProductSpace B H (graphInputs_domain g hg B C H D) D.square

/-- The physical mass projection with the derived real and mass inputs shared. -/
def graphInputMass (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    complexGraphDomain B →L[ℂ] PhysicalL2 g :=
  graphMass g hg F B H (graphInputs_domain g hg B C H D) D.square D.mass_action U.rotation

/-- A literal consecutive block of the original graph laws, for shared elaboration. -/
def GraphStructureLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
     (B : CoreMaps g)
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
     : Prop :=
  CompleteSpace (complexGraphDomain B) ∧
  (∀ u v, ⟪u, v⟫_ℂ = complexGraphPair B u v) ∧
  (∀ (z : ℂ) (u : complexGraphDomain B),
    (z • u).val = WithLp.toLp 2
      (z.re • u.val.fst - z.im • u.val.snd, z.im • u.val.fst + z.re • u.val.snd)) ∧
  (∀ (t : ℝ) (u : complexGraphDomain B), (t : ℂ) • u = t • u) ∧
  (∀ u, (K u).val = WithLp.toLp 2 (u.val, -(H u).val)) ∧
  (∀ u, ‖K u‖ ^ 2 = 2 * ‖u‖ ^ 2) ∧
  (∀ u, K (H u) = Complex.I • K u) ∧
  (∀ u v, complexGraphEnergy B (K u) (K v) =
    2 * PhysicalComplexCovectorOriginal.realGraphEnergy B H u v) ∧
  (∀ w : ComplexGraphSpace g, w ∈ complexGraphDomain B ↔
    ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val)) ∧
  (∀ w : complexGraphDomain B, ∃ a : ℕ → ComplexCore (E := E) (M := M),
    Tendsto (fun n => complexCoreGraph B (a n)) atTop (𝓝 w.val))

/-- A literal consecutive block of the original graph laws, for shared elaboration. -/
def GraphMassLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) : Prop :=
  (∀ w, P w = F w.val.fst.fst) ∧
  (∀ u, P (K u) = F (realize B u)) ∧
  Function.Injective P ∧
  DenseRange P ∧
  ‖P‖ ≤ 1 ∧
  (∀ w, ‖w‖ ^ 2 = ‖P w‖ ^ 2 + (complexGraphEnergy B w w).re)

/-- A literal consecutive block of the original graph laws, for shared elaboration. -/
def GraphEnergyLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
     (B : CoreMaps g)
    
    [InnerProductSpace ℂ (complexGraphDomain B)]
     : Prop :=
  (∀ u v, star (complexGraphEnergy B v u) = complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B (z • u) v = star z * complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B u (z • v) = z * complexGraphEnergy B u v)

/-- A literal consecutive block of the original graph laws, for shared elaboration. -/
def GraphCoreLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
     (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) : Prop :=
  (∀ a : ComplexCore (E := E) (M := M), ∃ q : RawL2 g,
    (∀ x, q.section x = complexCoreSection a x) ∧
    P (complexCoreInclusion B a) = rawClass g q ∧
    (complexGraphEnergy B (complexCoreInclusion B a) (complexCoreInclusion B a)).re =
      coreEnergy g a.val.1.val a.val.1.val + coreEnergy g a.val.2.val a.val.2.val) ∧
  (∀ a : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1),
    ∃ b : ComplexCore (E := E) (M := M), b.val = (a, -(C a)) ∧
      K (coreInclusion B a) = complexCoreInclusion B b) ∧
  ∀ (u : complexGraphDomain B) (a : ℕ → ComplexCore (E := E) (M := M)),
    Tendsto (fun n => complexCoreInclusion B (a n)) atTop (𝓝 u) →
      Tendsto (fun n => P (complexCoreInclusion B (a n))) atTop (𝓝 (P u))

/-- Append a tail to a finite conjunction without expanding geometric expressions. -/
theorem and_append3 {a0 a1 a2 b : Prop}
    (h : a0 ∧ a1 ∧ a2) (hb : b) : a0 ∧ a1 ∧ a2 ∧ b := by
  rcases h with ⟨h0, h1, h2⟩
  exact ⟨h0, h1, h2, hb⟩

/-- Append a tail to a finite conjunction without expanding geometric expressions. -/
theorem and_append6 {a0 a1 a2 a3 a4 a5 b : Prop}
    (h : a0 ∧ a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5) (hb : b) : a0 ∧ a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ b := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  exact ⟨h0, h1, h2, h3, h4, h5, hb⟩

/-- Append a tail to a finite conjunction without expanding geometric expressions. -/
theorem and_append10 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b : Prop}
    (h : a0 ∧ a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9) (hb : b) :
    a0 ∧ a1 ∧ a2 ∧ a3 ∧ a4 ∧ a5 ∧ a6 ∧ a7 ∧ a8 ∧ a9 ∧ b := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hb⟩

/-- Reassociate the four literal blocks into the entire unchanged graph contract. -/
theorem graphLaws_assemble (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (h₁ : GraphStructureLaws g B H K)
    (h₂ : GraphMassLaws g F B K P)
    (h₃ : GraphEnergyLaws g B)
    (h₄ : GraphCoreLaws g B C K P) : GraphLaws g F B C H K P :=
  and_append10 h₁ (and_append6 h₂ (and_append3 h₃ h₄))

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal complete clause for the produced physical graph. -/
theorem input_complete (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    CompleteSpace (complexGraphDomain B) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact complexGraph_complete B

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal inner clause for the produced physical graph. -/
theorem input_inner (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ u v, ⟪u, v⟫_ℂ = complexGraphPair B u v) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graph_inner_eq B H hd D.square

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal smul clause for the produced physical graph. -/
theorem input_smul (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ (z : ℂ) (u : complexGraphDomain B),
    (z • u).val = WithLp.toLp 2
      (z.re • u.val.fst - z.im • u.val.snd, z.im • u.val.fst + z.re • u.val.snd)) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graph_complex_smul B H hd D.square

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal real smul clause for the produced physical graph. -/
theorem input_real_smul (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ (t : ℝ) (u : complexGraphDomain B), (t : ℂ) • u = t • u) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graph_real_smul B H hd D.square

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal coordinates clause for the produced physical graph. -/
theorem input_coordinates (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ u, ((graphEquiv B H (graphInputs_domain g hg B C H D)) u).val = WithLp.toLp 2 (u.val,
      -(H u).val)) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graphEquiv_apply B H hd

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal norm sq clause for the produced physical graph. -/
theorem input_norm_sq (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ u, ‖(graphEquiv B H (graphInputs_domain g hg B C H D)) u‖ ^ 2 = 2 * ‖u‖ ^ 2) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graphEquiv_norm_sq B H hd

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal J clause for the produced physical graph. -/
theorem input_J (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ u, (graphEquiv B H (graphInputs_domain g hg B C H D)) (H u) = Complex.I • (graphEquiv B
      H (graphInputs_domain g hg B C H D)) u) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graphEquiv_J B H hd D.square

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal energy clause for the produced physical graph. -/
theorem input_energy (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ u v, complexGraphEnergy B ((graphEquiv B H (graphInputs_domain g hg B C H D)) u)
      ((graphEquiv B H (graphInputs_domain g hg B C H D)) v) =
    2 * PhysicalComplexCovectorOriginal.realGraphEnergy B H u v) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact paired_graph_energy B H hd D.square D.energy_action

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal domain clause for the produced physical graph. -/
theorem input_domain (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ w : ComplexGraphSpace g, w ∈ complexGraphDomain B ↔
    ∃ u : graphDomain B, w = WithLp.toLp 2 (u.val, -(H u).val)) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact hd

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal sequence clause for the produced physical graph. -/
theorem input_sequence (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ w : complexGraphDomain B, ∃ a : ℕ → ComplexCore (E := E) (M := M),
    Tendsto (fun n => complexCoreGraph B (a n)) atTop (𝓝 w.val)) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact complexGraph_core_sequence B

/-- The literal mass coordinates clause for the produced physical graph. -/
theorem input_mass_coordinates (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    (∀ w, (graphInputMass g hg F B C H D U) w = F w.val.fst.fst) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graphMass_coordinates g hg F B H hd D.square D.mass_action U.rotation

/-- The literal mass paired clause for the produced physical graph. -/
theorem input_mass_paired (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    (∀ u, (graphInputMass g hg F B C H D U) ((graphEquiv B H (graphInputs_domain g hg B C H D))
      u) = F (realize B u)) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graphMass_graphEquiv g hg F B H hd D.square D.mass_action U.rotation

/-- The literal mass injective clause for the produced physical graph. -/
theorem input_mass_injective (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    Function.Injective (graphInputMass g hg F B C H D U) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graphMass_injective g hg F B H hd D.square D.mass_action U.rotation U.bijective.1 D.mass_inj

/-- The literal mass dense clause for the produced physical graph. -/
theorem input_mass_dense (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    DenseRange (graphInputMass g hg F B C H D U) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graphMass_dense g hg F B H hd D.square D.mass_action U.rotation U.bijective.2 D.mass_dense

/-- The literal mass bound clause for the produced physical graph. -/
theorem input_mass_bound (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    ‖(graphInputMass g hg F B C H D U)‖ ≤ 1 := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graphMass_opNorm_le g hg F B H hd D.square D.mass_action U.rotation U.norm_sq

/-- The literal norm energy clause for the produced physical graph. -/
theorem input_norm_energy (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    (∀ w, ‖w‖ ^ 2 = ‖(graphInputMass g hg F B C H D U) w‖ ^ 2 + (complexGraphEnergy B w w).re) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graph_norm_decomposition B H hd D.square D.energy_action F U.norm_sq D.total D.self
    (graphInputMass g hg F B C H D U)
    (graphMass_graphEquiv g hg F B H hd D.square D.mass_action U.rotation)

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal conjugate clause for the produced physical graph. -/
theorem input_conjugate (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ u v, star (complexGraphEnergy B v u) = complexGraphEnergy B u v) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graph_energy_conj B H hd D.square D.energy_action (fun u v => D.conjugate v u)

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal energy left clause for the produced physical graph. -/
theorem input_energy_left (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ (z : ℂ) u v, complexGraphEnergy B (z • u) v = star z * complexGraphEnergy B u v) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graph_energy_smul_left B (graph_complex_smul B H hd D.square)

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal energy right clause for the produced physical graph. -/
theorem input_energy_right (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ (z : ℂ) u v, complexGraphEnergy B u (z • v) = z * complexGraphEnergy B u v) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  exact graph_energy_smul_right B (graph_complex_smul B H hd D.square)

/-- The literal core raw clause for the produced physical graph. -/
theorem input_core_raw (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    (∀ a : ComplexCore (E := E) (M := M), ∃ q : RawL2 g,
    (∀ x, q.section x = complexCoreSection a x) ∧
    (graphInputMass g hg F B C H D U) (complexCoreInclusion B a) = rawClass g q ∧
    (complexGraphEnergy B (complexCoreInclusion B a) (complexCoreInclusion B a)).re =
      coreEnergy g a.val.1.val a.val.1.val + coreEnergy g a.val.2.val a.val.2.val) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  intro a
  obtain ⟨q, hq, hclass⟩ := complexCore_raw B F D.core_maps U.core a
  refine ⟨q, hq, ?_, complexCore_energy B D.core_energy a⟩
  exact (graphMass_coordinates g hg F B H hd D.square D.mass_action U.rotation
    (complexCoreInclusion B a)).trans hclass

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- The literal paired core clause for the produced physical graph. -/
theorem input_paired_core (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H) :
    letI := graphInputInner g hg B C H D
    (∀ a : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1),
    ∃ b : ComplexCore (E := E) (M := M), b.val = (a, -(C a)) ∧
      (graphEquiv B H (graphInputs_domain g hg B C H D)) (coreInclusion B a) =
      complexCoreInclusion B b) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  intro a
  refine ⟨pairedCore C D.core_action a, rfl, ?_⟩
  apply Subtype.ext
  exact pairedGraph_core C D.core_action B H D.extends_core a

/-- The literal mass sequence clause for the produced physical graph. -/
theorem input_mass_sequence (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    ∀ (u : complexGraphDomain B) (a : ℕ → ComplexCore (E := E) (M := M)),
    Tendsto (fun n => complexCoreInclusion B (a n)) atTop (𝓝 u) →
      Tendsto (fun n => (graphInputMass g hg F B C H D U) (complexCoreInclusion B (a n))) atTop
      (𝓝 ((graphInputMass g hg F B C H D U) u)) := by
  let := graphInputInner g hg B C H D
  let hd := graphInputs_domain g hg B C H D
  intro u a ha
  exact (graphInputMass g hg F B C H D U).continuous.continuousAt.tendsto.comp ha

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- Produce the literal GraphStructureLaws block from the actual geometric facts. -/
theorem graphInputLaws1 (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    :
    letI := graphInputInner g hg B C H D
    GraphStructureLaws g B H (graphEquiv B H (graphInputs_domain g hg B C H D)) := by
  let := graphInputInner g hg B C H D
  exact ⟨input_complete g hg B C H D,
    input_inner g hg B C H D,
    input_smul g hg B C H D,
    input_real_smul g hg B C H D,
    input_coordinates g hg B C H D,
    input_norm_sq g hg B C H D,
    input_J g hg B C H D,
    input_energy g hg B C H D,
    input_domain g hg B C H D,
    input_sequence g hg B C H D⟩

/-- Produce the literal GraphMassLaws block from the actual geometric facts. -/
theorem graphInputLaws2 (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    GraphMassLaws g F B (graphEquiv B H (graphInputs_domain g hg B C H D))
      (graphInputMass g hg F B C H D U) := by
  let := graphInputInner g hg B C H D
  exact ⟨input_mass_coordinates g hg F B C H D U,
    input_mass_paired g hg F B C H D U,
    input_mass_injective g hg F B C H D U,
    input_mass_dense g hg F B C H D U,
    input_mass_bound g hg F B C H D U,
    input_norm_energy g hg F B C H D U⟩

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)] in
/-- Produce the literal GraphEnergyLaws block from the actual geometric facts. -/
theorem graphInputLaws3 (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    :
    letI := graphInputInner g hg B C H D
    GraphEnergyLaws g B := by
  let := graphInputInner g hg B C H D
  exact ⟨input_conjugate g hg B C H D,
    input_energy_left g hg B C H D,
    input_energy_right g hg B C H D⟩

/-- Produce the literal GraphCoreLaws block from the actual geometric facts. -/
theorem graphInputLaws4 (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    GraphCoreLaws g B C (graphEquiv B H (graphInputs_domain g hg B C H D))
      (graphInputMass g hg F B C H D U) := by
  let := graphInputInner g hg B C H D
  exact ⟨input_core_raw g hg F B C H D U,
    input_paired_core g hg B C H D,
    input_mass_sequence g hg F B C H D U⟩

/-- The literal final 6 graph clauses. -/
def GraphFinalLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (_F : PhysicalMap g) (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (_H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) : Prop :=
  (∀ u v, star (complexGraphEnergy B v u) = complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B (z • u) v = star z * complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B u (z • v) = z * complexGraphEnergy B u v) ∧
  (∀ a : ComplexCore (E := E) (M := M), ∃ q : RawL2 g,
    (∀ x, q.section x = complexCoreSection a x) ∧
    P (complexCoreInclusion B a) = rawClass g q ∧
    (complexGraphEnergy B (complexCoreInclusion B a) (complexCoreInclusion B a)).re =
      coreEnergy g a.val.1.val a.val.1.val + coreEnergy g a.val.2.val a.val.2.val) ∧
  (∀ a : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1),
    ∃ b : ComplexCore (E := E) (M := M), b.val = (a, -(C a)) ∧
      K (coreInclusion B a) = complexCoreInclusion B b) ∧
  ∀ (u : complexGraphDomain B) (a : ℕ → ComplexCore (E := E) (M := M)),
    Tendsto (fun n => complexCoreInclusion B (a n)) atTop (𝓝 u) →
      Tendsto (fun n => P (complexCoreInclusion B (a n))) atTop (𝓝 (P u))

/-- The literal final 12 graph clauses. -/
def GraphTailLaws (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (_H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g) : Prop :=
  (∀ w, P w = F w.val.fst.fst) ∧
  (∀ u, P (K u) = F (realize B u)) ∧
  Function.Injective P ∧
  DenseRange P ∧
  ‖P‖ ≤ 1 ∧
  (∀ w, ‖w‖ ^ 2 = ‖P w‖ ^ 2 + (complexGraphEnergy B w w).re) ∧
  (∀ u v, star (complexGraphEnergy B v u) = complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B (z • u) v = star z * complexGraphEnergy B u v) ∧
  (∀ (z : ℂ) u v, complexGraphEnergy B u (z • v) = z * complexGraphEnergy B u v) ∧
  (∀ a : ComplexCore (E := E) (M := M), ∃ q : RawL2 g,
    (∀ x, q.section x = complexCoreSection a x) ∧
    P (complexCoreInclusion B a) = rawClass g q ∧
    (complexGraphEnergy B (complexCoreInclusion B a) (complexCoreInclusion B a)).re =
      coreEnergy g a.val.1.val a.val.1.val + coreEnergy g a.val.2.val a.val.2.val) ∧
  (∀ a : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1),
    ∃ b : ComplexCore (E := E) (M := M), b.val = (a, -(C a)) ∧
      K (coreInclusion B a) = complexCoreInclusion B b) ∧
  ∀ (u : complexGraphDomain B) (a : ℕ → ComplexCore (E := E) (M := M)),
    Tendsto (fun n => complexCoreInclusion B (a n)) atTop (𝓝 u) →
      Tendsto (fun n => P (complexCoreInclusion B (a n))) atTop (𝓝 (P u))

/-- Append the literal energy and core blocks for the same graph. -/
theorem graphInputFinalLaws (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    GraphFinalLaws g F B C H (graphEquiv B H (graphInputs_domain g hg B C H D))
      (graphInputMass g hg F B C H D U) :=
  and_append3 (graphInputLaws3 g hg B C H D) (graphInputLaws4 g hg F B C H D U)

/-- Append the mass block to the already produced energy and core tail. -/
theorem graphInputTailLaws (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    GraphTailLaws g F B C H (graphEquiv B H (graphInputs_domain g hg B C H D))
      (graphInputMass g hg F B C H D U) :=
  and_append6 (graphInputLaws2 g hg F B C H D U) (graphInputFinalLaws g hg F B C H D U)

/-- Reassociate the structural head and the mass-energy tail before choosing concrete maps. -/
theorem graphLaws_from_tail (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (h₁ : GraphStructureLaws g B H K)
    (h₂ : GraphTailLaws g F B C H K P) : GraphLaws g F B C H K P :=
  and_append10 h₁ h₂

open Lean Elab Term in
/-- Apply the checked reassociation theorem to the exact already elaborated goal parameters.
This creates an ordinary theorem application; the kernel checks both supplied block proofs. -/
elab "assemble_graph% " h₁:term " and " h₂:term : term <= expectedType => do
  let mut target ← instantiateMVars expectedType
  while target.isLet do
    target := target.letBody!.instantiate1 target.letValue!
  let .const name levels := target.getAppFn | throwError "expected a graph-law application"
  unless name == ``PhysicalComplexCovectorOriginal.GraphLaws do
    throwError "expected the complete original graph laws"
  let a ← elabTerm h₁ none
  let b ← elabTerm h₂ none
  return mkAppN (mkConst ``graphLaws_from_tail levels) (target.getAppArgs ++ #[a, b])

/-- The entire literal conjunction for the same concrete Hilbert dictionary and mass map. -/
theorem graphInputAllLaws (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    GraphLaws g F B C H (graphEquiv B H (graphInputs_domain g hg B C H D))
      (graphInputMass g hg F B C H D U) :=
  assemble_graph% (graphInputLaws1 g hg B C H D) and (graphInputTailLaws g hg F B C H D U)

/-- Assemble the entire physical graph, with all witnesses shared between the four blocks. -/
theorem graphContract_from_inputs (B : CoreMaps g)
    (C : (compactForms (I := 𝓘(ℝ, E)) (M := M) 1) →ₗ[ℝ]
      (compactForms (I := 𝓘(ℝ, E)) (M := M) 1))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B) (D : GraphInputs g hg B C H)
    (U : MassInputs g hg F) :
    letI := graphInputInner g hg B C H D
    ∃ (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
      (P : complexGraphDomain B →L[ℂ] PhysicalL2 g), GraphLaws g F B C H K P := by
  let := graphInputInner g hg B C H D
  let K := graphEquiv B H (graphInputs_domain g hg B C H D)
  let P := graphInputMass g hg F B C H D U
  exact ⟨K, P, graphInputAllLaws g hg F B C H D U⟩

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof

end
end

noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
open PhysicalComplexCovectorOriginal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance canonicalProducerRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Symmetry and the actual skew action imply the Hermitian identity for the literal form. -/
theorem realGraphEnergy_hermitian {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (B : CoreMaps g) (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (hs : ∀ u v, energy B u v = energy B v u)
    (hj : ∀ u v, energy B (H u) v = -energy B u (H v)) (u v : graphDomain B) :
    star (realGraphEnergy B H u v) = realGraphEnergy B H v u := by
  have hi := (hj v u).trans (congrArg Neg.neg (hs v (H u)))
  have hc (a b : ℝ) : star ((a : ℂ) + Complex.I * (b : ℂ)) =
      (a : ℂ) + Complex.I * ((-b : ℝ) : ℂ) := by simp
  exact (hc (energy B u v) (energy B (H u) v)).trans
    (congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * (b : ℂ)) (hs u v) hi.symm)

/-- The zero skew diagonal identifies the literal form with its actual real energy. -/
theorem realGraphEnergy_diagonal {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (B : CoreMaps g) (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (hz : ∀ u, energy B (H u) u = 0) (u : graphDomain B) :
    realGraphEnergy B H u u = (energy B u u : ℂ) := by
  exact (congrArg (fun t : ℝ => (energy B u u : ℂ) + Complex.I * (t : ℂ))
    (hz u)).trans (by simp)

open Lean Elab Term in
/-- Build the ordinary graph-input constructor from the exact elaborated original context.
Every field is inferred separately and the resulting constructor application is kernel checked. -/
elab "assemble_graph_inputs%[" xs:term,* "]" : term <= expectedType => do
  let target ← instantiateMVars expectedType
  let .const name levels := target.getAppFn | throwError "expected graph inputs"
  unless name == ``GraphInputs do throwError "expected exact GraphInputs"
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  unless args.size == 14 do throwError "expected all fourteen physical inputs"
  return mkAppN (mkConst ``GraphInputs.mk levels) (target.getAppArgs ++ args)

/-- The actual geometric compact action and its closed extension supply all graph inputs. -/
theorem canonicalGraphInputs (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hB : CoreMapIdentities B) (hClosed : ClosedFormContract B) :
    GraphInputs g hg B (CanonicalMinimalHodgeJ.coreAction g B hB)
      (CanonicalMinimalHodgeJ.graphJEquiv g hg B hB hClosed) := by
  exact assemble_graph_inputs%[hClosed.1, hClosed.2.1, hClosed.2.2.1, hClosed.2.2.2.1,
    hClosed.2.2.2.2.2.2.2.2.2.1, hClosed.2.2.2.2.2.2.2.2.2.2.1, hB,
    CanonicalMinimalHodgeJ.coreAction_asCovector g B hB,
    CanonicalMinimalHodgeJ.graphJ_core g hg B hB hClosed,
    CanonicalMinimalHodgeJ.realize_graphJ g hg B hB hClosed,
    CanonicalMinimalHodgeJ.graphJEquiv_sq g hg B hB hClosed,
    CanonicalMinimalHodgeJ.graphJ_energy g hg B hB hClosed,
    realGraphEnergy_hermitian B (CanonicalMinimalHodgeJ.graphJEquiv g hg B hB hClosed)
      (CanonicalMinimalHodgeJ.energy_symm g B)
      (CanonicalMinimalHodgeJ.graphJ_energy_skew g hg B hB hClosed),
    realGraphEnergy_diagonal B (CanonicalMinimalHodgeJ.graphJEquiv g hg B hB hClosed)
      (CanonicalMinimalHodgeJ.graphJ_energy_self g hg B hB hClosed)]

/-- Produce the SAME physical quotient, complex Hilbert structure, canonical realization,
and actual minimal Hodge graph from the original Kähler geometry. Both physical mass
and derivative energy retain their literal factor two; no realization or domain is supplied. -/
def CanonicalRealizationContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : Prop :=
    FiberContract g ∧
    ∃ qN : NormedAddCommGroup (PhysicalL2 g),
    letI := qN
    ∃ qI : InnerProductSpace ℂ (PhysicalL2 g),
    letI := qI
    ∃ (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
      (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
      (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
      (F : PhysicalMap g),
      RawQuotientLaws g A R Q ∧ L2Laws g hg Q F ∧
      ∃ (B : CoreMaps g) (hB : CoreMapIdentities B),
        NativeClosability B ∧ ∃ hClosed : ClosedFormContract B,
        NativeGreen B ∧
        let C := CanonicalMinimalHodgeJ.coreAction g B hB
        let H := CanonicalMinimalHodgeJ.graphJEquiv g hg B hB hClosed
        ∃ gI : InnerProductSpace ℂ (complexGraphDomain B),
        letI := gI
        ∃ (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
          (P : complexGraphDomain B →L[ℂ] PhysicalL2 g), GraphLaws g F B C H K P

/-- The complete canonical physical realization is produced from the original geometry. -/
theorem physicalComplexCovector (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : CanonicalRealizationContract g hg := by
  obtain ⟨qN, qI, F, hF⟩ := l2Contract g hg
  let := qN
  let := qI
  obtain ⟨B, hB, hClose, hClosed, hGreen⟩ := (physicalMinimalHodgeForm g).2
  let C := CanonicalMinimalHodgeJ.coreAction g B hB
  let H := CanonicalMinimalHodgeJ.graphJEquiv g hg B hB hClosed
  let D := canonicalGraphInputs g hg B hB hClosed
  refine ⟨fiberContract g hg.1, qN, qI, rawLift g hg.1, rawRealPart g hg.1,
    physicalQuotientEquiv g hg.1, F, rawQuotientLaws g hg.1, hF,
    B, hB, hClose, hClosed, hGreen, graphInputInner g hg B C H D, ?_⟩
  exact graphContract_from_inputs g hg F B C H D
    (massInputs g hg (physicalQuotientEquiv g hg.1) F hF)
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorProof
end
