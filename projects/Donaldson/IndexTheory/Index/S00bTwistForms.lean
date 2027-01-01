import IndexTheory.Index.S00bPrequantumData
import Mathlib.Tactic.Linter

/-!
# Connection forms on a spin-c cocycle twisted by prequantum data (S00b, part 2)

Given spin-c connection forms `A` on `C` and prequantum data `P` for `Ω`, the twisted cocycle
`P.L.twistedCocycle C` (Codex, on the cover `ι × κ`) carries the connection forms
`twistForms P A`: the tangent part of `A` and the determinant part
`A.det_{p.1} + 2 λ_{p.2}`, where `λ_k = -2πi θ_k` is the unitary line connection of `P`.
All overlap laws are proved from those of `A` and the gluing law of `P`.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter DifferentialGeometry
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.CocycleRefinement4
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.S00bPrequantization

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Product rule for complex-valued functions on a real manifold. -/
theorem mvfderiv_mul_complex {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x)
    (X : TangentSpace I x) :
    mvfderiv I (fun y => f y * g y) x X =
      f x * mvfderiv I g x X + g x * mvfderiv I f x X := by
  have h := (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv
  have h' := congrArg (fun T => T X) h
  exact h'

end Calculus

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι κ : Type*} {C : SpinCCocycle4 I M ι}

/-- The twisted transitions have the same tangent action. -/
theorem twisted_tangentCLM (L : SmoothCircleCocycle I M κ) (p q : ι × κ) (y : M) :
    spinCTangentCLM ((L.twistedCocycle C).transition p q y) =
      spinCTangentCLM (C.transition p.1 q.1 y) := by
  change spinCTangentCLM (spinCCentralCircle (L.transition p.2 q.2 y) * C.transition p.1 q.1 y) = _
  simp only [spinCTangentCLM, map_mul, spinCCentralCircle_tangent, one_mul]

/-- The inverse twisted transitions have the same tangent action. -/
theorem twisted_tangentCLM_inv (L : SmoothCircleCocycle I M κ) (p q : ι × κ) (y : M) :
    spinCTangentCLM ((L.twistedCocycle C).transition p q y)⁻¹ =
      spinCTangentCLM (C.transition p.1 q.1 y)⁻¹ := by
  change spinCTangentCLM (spinCCentralCircle (L.transition p.2 q.2 y) * C.transition p.1 q.1 y)⁻¹ = _
  simp only [spinCTangentCLM, map_inv, map_mul, spinCCentralCircle_tangent, one_mul]

/-- The twisted determinant character, as a complex function. -/
theorem twisted_determinant_fun (L : SmoothCircleCocycle I M κ) (p q : ι × κ) :
    (fun y => (spinCDeterminant ((L.twistedCocycle C).transition p q y) : ℂ)) =
      fun y => (L.transition p.2 q.2 y : ℂ) ^ 2 * (spinCDeterminant (C.transition p.1 q.1 y) : ℂ) := by
  funext y
  rw [L.twistedCocycle_determinant C p q y, Circle.coe_mul, Circle.coe_pow]

variable [IsManifold I ∞ M] {Ω : DifferentialForm I M 2}

/-- The determinant correction `2 λ_k = -4πi θ_k` of the twisted connection. -/
def twistCorrection (P : PrequantumData Ω κ) (k : κ) : ∀ x : M, TangentSpace I x →L[ℝ] ℂ :=
  imaginaryOneForm (fun x => (-4 * Real.pi) • P.θ k x)

theorem twistCorrection_apply (P : PrequantumData Ω κ) (k : κ) (x : M) (X : TangentSpace I x) :
    twistCorrection P k x X = Complex.I * (((-4 * Real.pi) * P.θ k x X : ℝ) : ℂ) := rfl

/-- **Connection forms on the twisted cocycle**: tangent part of `A`, determinant part
`A.det_{p.1} - 4πi θ_{p.2}`. -/
def twistForms (P : PrequantumData Ω κ) (A : SpinCConnectionForms4 C) :
    SpinCConnectionForms4 (P.L.twistedCocycle C) where
  tangentForm p x := A.tangentForm p.1 x
  determinantForm p x := A.determinantForm p.1 x + twistCorrection P p.2 x
  tangent_skew p x hx X := A.tangent_skew p.1 x (show x ∈ C.baseSet p.1 ∩ P.L.baseSet p.2 from hx).1 X
  determinant_imaginary p x hx X := by
    have h := A.determinant_imaginary p.1 x (show x ∈ C.baseSet p.1 ∩ P.L.baseSet p.2 from hx).1 X
    change star (A.determinantForm p.1 x X + twistCorrection P p.2 x X) =
      -(A.determinantForm p.1 x X + twistCorrection P p.2 x X)
    rw [star_add, h, twistCorrection_apply]
    simp [Complex.ext_iff]
    ring
  tangent_overlap p q x hx X := by
    have hx' : x ∈ (C.baseSet p.1 ∩ P.L.baseSet p.2) ∩ (C.baseSet q.1 ∩ P.L.baseSet q.2) := hx
    have hfun : (fun y => spinCTangentCLM ((P.L.twistedCocycle C).transition p q y)) =
        fun y => spinCTangentCLM (C.transition p.1 q.1 y) :=
      funext (twisted_tangentCLM P.L p q)
    rw [hfun, twisted_tangentCLM_inv, spinCTangentConjugate, twisted_tangentCLM,
      twisted_tangentCLM_inv]
    exact A.tangent_overlap p.1 q.1 x ⟨hx'.1.1, hx'.2.1⟩ X
  determinant_overlap p q x hx X := by
    have hx' : x ∈ (C.baseSet p.1 ∩ P.L.baseSet p.2) ∩ (C.baseSet q.1 ∩ P.L.baseSet q.2) := hx
    have hC : x ∈ C.baseSet p.1 ∩ C.baseSet q.1 := ⟨hx'.1.1, hx'.2.1⟩
    have hL : x ∈ P.L.baseSet p.2 ∩ P.L.baseSet q.2 := ⟨hx'.1.2, hx'.2.2⟩
    have hℓ : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (P.L.transition p.2 q.2 y : ℂ)) x :=
      ((P.L.contMDiffOn_scalar p.2 q.2).contMDiffAt
        (((P.L.isOpen_baseSet _).inter (P.L.isOpen_baseSet _)).mem_nhds hL)).mdifferentiableAt
          (by simp)
    have hδ : MDifferentiableAt I 𝓘(ℝ, ℂ)
        (fun y => (spinCDeterminant (C.transition p.1 q.1 y) : ℂ)) x :=
      ((C.contMDiffOn_determinant p.1 q.1).contMDiffAt
        (((C.isOpen_baseSet _).inter (C.isOpen_baseSet _)).mem_nhds hC)).mdifferentiableAt
          (by simp)
    have hℓ2 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (P.L.transition p.2 q.2 y : ℂ) ^ 2) x :=
      hℓ.pow 2
    have hsq : mvfderiv I (fun y => (P.L.transition p.2 q.2 y : ℂ) ^ 2) x X =
        2 * (P.L.transition p.2 q.2 x : ℂ) *
          mvfderiv I (fun y => (P.L.transition p.2 q.2 y : ℂ)) x X := by
      have h := mvfderiv_mul_complex hℓ hℓ X
      simp only [← sq] at h
      rw [h]
      ring
    have hd := mvfderiv_mul_complex hℓ2 hδ X
    have hA := A.determinant_overlap p.1 q.1 x hC X
    have hP := P.overlap p.2 q.2 x hL X
    have hℓ0 : (P.L.transition p.2 q.2 x : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hδ0 : (spinCDeterminant (C.transition p.1 q.1 x) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    change A.determinantForm q.1 x X + twistCorrection P q.2 x X =
      (A.determinantForm p.1 x X + twistCorrection P p.2 x X) -
        (spinCDeterminant ((P.L.twistedCocycle C).transition p q x) : ℂ)⁻¹ *
          mvfderiv I (fun y => (spinCDeterminant ((P.L.twistedCocycle C).transition p q y) : ℂ))
            x X
    have hDℓ : mvfderiv I (fun y => (P.L.transition p.2 q.2 y : ℂ)) x X =
        (P.L.transition p.2 q.2 x : ℂ) *
          ((2 * Real.pi * Complex.I) * ((P.θ q.2 x X - P.θ p.2 x X : ℝ) : ℂ)) := by
      rw [← hP, ← mul_assoc, mul_inv_cancel₀ hℓ0, one_mul]
    rw [twisted_determinant_fun P.L p q, P.L.twistedCocycle_determinant C p q x, Circle.coe_mul,
      Circle.coe_pow, hd, hsq, hA, twistCorrection_apply, twistCorrection_apply, hDℓ]
    field_simp
    push_cast
    ring

/-- Frame regularity of the twisted connection forms, from that of `A` and smoothness of the
local one-forms of `P`; the coframes are those of `C` on the first index. -/
theorem twistForms_regularity (P : PrequantumData Ω κ) {A : SpinCConnectionForms4 C}
    {g : SmoothRiemannianMetric I M} {q : ι → ∀ x : M, MetricTangentCoframe g x}
    (RA : SpinCFrameRegularity4 A g q) :
    SpinCFrameRegularity4 (twistForms P A) g (fun p x => q p.1 x) where
  frame_smooth p a := (RA.frame_smooth p.1 a).mono inter_subset_left
  tangent_smooth p a := (RA.tangent_smooth p.1 a).mono inter_subset_left
  determinant_smooth p a := by
    have hθ := (P.smooth p.2).contMDiffOn_apply (P.L.isOpen_baseSet p.2) (C.isOpen_baseSet p.1)
      (RA.frame_smooth p.1 a)
    have hθ' : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => twistCorrection P p.2 x
        (((q p.1 x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
        (C.baseSet p.1 ∩ P.L.baseSet p.2) := by
      have hL : ContDiff ℝ ∞ (fun t : ℝ => Complex.I * (((-4 * Real.pi) * t : ℝ) : ℂ)) := by
        exact (VariationWeitzenbock4.imaginaryInclusion.contDiff).comp
          (contDiff_const.mul contDiff_id)
      exact (hL.contMDiff.comp_contMDiffOn hθ).mono (fun x hx => ⟨hx.2, hx.1⟩)
    exact ((RA.determinant_smooth p.1 a).mono inter_subset_left).add hθ'

end IndexTheory.Index.S00bPrequantization
#lint- only unusedArguments simpNF checkType synTaut
