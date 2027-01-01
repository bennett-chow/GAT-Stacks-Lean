import IndexTheory.Index.CirclePhaseSlice
import IndexTheory.Index.SplitSubmersionLevelSet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linter

/-! The phase constraint is a genuine additional regular equation on an
actual equivariant zero locus. Orbit tangency is differentiated from the Circle
action; no smooth quotient or tangent-kernel conclusion is supplied. -/
noncomputable section
namespace IndexTheory.Index.RegularPhaseSlice
open Set Filter Topology Metric
open CirclePhaseSlice SplitSubmersionLevelSet
open scoped ContDiff

section Linear
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Correct a right inverse in one actual kernel direction to impose a real
phase equation. This map is bounded and real-linear by construction. -/
def jointRightInverse (R : F →L[ℝ] X) (L : X →L[ℝ] ℝ) (w : X) :
    (F × ℝ) →L[ℝ] X :=
  R.comp (ContinuousLinearMap.fst ℝ F ℝ) +
    ((L w)⁻¹ • (ContinuousLinearMap.snd ℝ F ℝ -
      L.comp (R.comp (ContinuousLinearMap.fst ℝ F ℝ)))).smulRight w

@[simp] theorem jointRightInverse_apply (R : F →L[ℝ] X) (L : X →L[ℝ] ℝ)
    (w : X) (p : F × ℝ) :
    jointRightInverse R L w p = R p.1 + ((p.2 - L (R p.1)) / L w) • w := by
  change R p.1 + ((L w)⁻¹ * (p.2 - L (R p.1))) • w = _
  rw [div_eq_mul_inv, mul_comm]

/-- The actual joint derivative has the explicitly constructed bounded right inverse. -/
theorem joint_comp_rightInverse (D : X →L[ℝ] F) (R : F →L[ℝ] X)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) (L : X →L[ℝ] ℝ)
    (w : X) (hw : D w = 0) (hL : L w ≠ 0) :
    (D.prod L).comp (jointRightInverse R L w) = ContinuousLinearMap.id ℝ (F × ℝ) := by
  apply ContinuousLinearMap.ext
  intro p
  have hRy : D (R p.1) = p.1 := congrArg (fun T : F →L[ℝ] F => T p.1) hR
  apply Prod.ext
  · change D (jointRightInverse R L w p) = p.1
    rw [jointRightInverse_apply, map_add, map_smul, hw, smul_zero, add_zero, hRy]
  · change L (jointRightInverse R L w p) = p.2
    rw [jointRightInverse_apply, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hL]
    ring

/-- The original derivative also splits after restriction to the actual
closed phase hyperplane. -/
theorem exists_restricted_rightInverse (D : X →L[ℝ] F) (R : F →L[ℝ] X)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) (L : X →L[ℝ] ℝ)
    (w : X) (hw : D w = 0) (hL : L w ≠ 0) :
    ∃ S : F →L[ℝ] L.ker,
      (D.comp L.ker.subtypeL).comp S = ContinuousLinearMap.id ℝ F ∧
      ∀ y, (S y : X) = R y - (L (R y) / L w) • w := by
  let B := jointRightInverse R L w
  have hB := joint_comp_rightInverse D R hR L w hw hL
  let S : F →L[ℝ] L.ker := (B.comp (ContinuousLinearMap.inl ℝ F ℝ)).codRestrict _ (by
    intro y
    exact congrArg (fun T : (F × ℝ) →L[ℝ] F × ℝ => (T (y,0)).2) hB)
  refine ⟨S,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    exact congrArg (fun T : (F × ℝ) →L[ℝ] F × ℝ => (T (y,0)).1) hB
  · intro y
    change B (y,0) = _
    rw [jointRightInverse_apply, zero_sub, neg_div, neg_smul, sub_eq_add_neg]

end Linear

section Phase
variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal orbit vector has zero connection component. -/
def orbitVector (x : A × E) : A × E := (0, Complex.I • x.2)

/-- Differentiate the actual Circle orbit in the original product norm. -/
theorem hasDerivAt_orbit (x : A × E) :
    HasDerivAt (fun t : ℝ => (x.1,(Circle.exp t : ℂ) • x.2)) (orbitVector x) 0 := by
  have hi : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := 0)).hasDerivAt.mul_const Complex.I
  have he : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by
    simpa only [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using hi.cexp
  exact (hasDerivAt_const (0 : ℝ) x.1).prodMk (he.smul_const x.2)

/-- The orbit direction lies in the actual equation-derivative kernel at an
actual equivariant zero. No differentiability of a quotient is assumed. -/
theorem orbitVector_mem_derivative_kernel {f : A × E → F} {x : A × E}
    (hf : DifferentiableAt ℝ f x) (hx : f x = 0)
    (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : A × E), f (y.1, (z : ℂ) • y.2) = V z (f y)) :
    fderiv ℝ f x (orbitVector x) = 0 := by
  have hc : (x.1,(Circle.exp (0 : ℝ) : ℂ) • x.2) = x := by simp
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x.1,(Circle.exp (0 : ℝ) : ℂ) • x.2) :=
    hc.symm ▸ hf.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 (hasDerivAt_orbit x)
  have he : (fun t : ℝ => f (x.1,(Circle.exp t : ℂ) • x.2)) = fun _ => (0 : F) := by
    funext t
    rw [heq, hx, map_zero]
  change HasDerivAt (fun t : ℝ => f (x.1,(Circle.exp t : ℂ) • x.2)) _ _ at hcomp
  rw [he] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 (0 : F))

/-- The actual real phase functional on connection-spinor configurations. -/
def phaseFunctional (ℓ : E →L[ℂ] ℂ) : (A × E) →L[ℝ] ℝ :=
  (imaginaryFunctional ℓ).comp (ContinuousLinearMap.snd ℝ A E)

@[simp] theorem phaseFunctional_apply (ℓ : E →L[ℂ] ℂ) (x : A × E) :
    phaseFunctional ℓ x = (ℓ x.2).im := rfl

theorem phaseFunctional_orbitVector (ℓ : E →L[ℂ] ℂ) (x : A × E) :
    phaseFunctional ℓ (orbitVector x) = (ℓ x.2).re :=
  imaginaryFunctional_orbit_direction ℓ x.2

/-- The actual equation together with the real phase constraint. -/
def phaseEquation (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (x : A × E) : F × ℝ :=
  (f x, phaseFunctional ℓ x)

theorem phaseEquation_fderiv {f : A × E → F} (ℓ : E →L[ℂ] ℂ) {x : A × E}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (phaseEquation f ℓ) x = (fderiv ℝ f x).prod (phaseFunctional ℓ) :=
  (hf.hasFDerivAt.prodMk (phaseFunctional ℓ).hasFDerivAt).fderiv

/-- Actual equivariance and a positive phase value construct the joint
split derivative from a right inverse of the original equation derivative. -/
theorem phaseEquation_split {f : A × E → F} (ℓ : E →L[ℂ] ℂ) {x : A × E}
    (hf : DifferentiableAt ℝ f x) (hx : f x = 0) (hpos : 0 < (ℓ x.2).re)
    (R : F →L[ℝ] A × E) (hR : (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : A × E), f (y.1, (z : ℂ) • y.2) = V z (f y)) :
    (fderiv ℝ (phaseEquation f ℓ) x).comp
      (jointRightInverse R (phaseFunctional ℓ) (orbitVector x)) =
      ContinuousLinearMap.id ℝ (F × ℝ) := by
  rw [phaseEquation_fderiv ℓ hf]
  apply joint_comp_rightInverse _ R hR
  · exact orbitVector_mem_derivative_kernel hf hx V heq
  · rw [phaseFunctional_orbitVector]
    exact ne_of_gt hpos

/-- The equation restricted to the actual phase hyperplane has a bounded
right inverse derived from the given equation right inverse and orbit tangency. -/
theorem phase_restricted_split {f : A × E → F} (ℓ : E →L[ℂ] ℂ) {x : A × E}
    (hf : DifferentiableAt ℝ f x) (hx : f x = 0) (hpos : 0 < (ℓ x.2).re)
    (R : F →L[ℝ] A × E) (hR : (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : A × E), f (y.1, (z : ℂ) • y.2) = V z (f y)) :
    ∃ S : F →L[ℝ] (phaseFunctional (A := A) ℓ).ker,
      ((fderiv ℝ f x).comp (phaseFunctional ℓ).ker.subtypeL).comp S =
        ContinuousLinearMap.id ℝ F ∧
      ∀ y, (S y : A × E) = R y -
        ((ℓ (R y).2).im / (ℓ x.2).re) • orbitVector x := by
  have h := exists_restricted_rightInverse (fderiv ℝ f x) R hR (phaseFunctional ℓ)
      (orbitVector x) (orbitVector_mem_derivative_kernel hf hx V heq)
      (by rw [phaseFunctional_orbitVector]; exact ne_of_gt hpos)
  simp only [phaseFunctional_orbitVector] at h
  simpa only [phaseFunctional_apply] using h

/-- A genuine smooth local chart on the positive phase slice of the actual
zero locus. The right inverse of the joint equation is constructed internally;
its fixed-kernel coordinates and both inverse identities are actual IFT output.
This theorem does not assert a smooth quotient or any SW specialization. -/
theorem exists_regular_phase_chart [CompleteSpace A] [CompleteSpace E]
    {f : A × E → F} {s : Set (A × E)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (ℓ : E →L[ℂ] ℂ) {x : A × E}
    (hxs : x ∈ s) (hx : f x = 0) (hphase : (ℓ x.2).im = 0)
    (hpos : 0 < (ℓ x.2).re)
    (R : F →L[ℝ] A × E) (hR : (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : A × E), f (y.1, (z : ℂ) • y.2) = V z (f y)) :
    let G := phaseEquation f ℓ
    let D := fderiv ℝ G x
    let B := jointRightInverse R (phaseFunctional ℓ) (orbitVector x)
    ∃ hB : D.comp B = ContinuousLinearMap.id ℝ (F × ℝ),
      ∃ e : OpenPartialHomeomorph (A × E) (D.ker × (F × ℝ)),
        (e : (A × E) → D.ker × (F × ℝ)) = coordinateMap D B hB G ∧
        x ∈ e.source ∧ e.source ⊆ {y ∈ s | 0 < (ℓ y.2).re} ∧
        ContDiffOn ℝ ∞ e.symm e.target ∧
        ContDiffOn ℝ ∞ (parametrization e 0) (parameterDomain e 0) ∧
        kernelProjection D B hB x ∈ parameterDomain e 0 ∧
        parametrization e 0 (kernelProjection D B hB x) = x ∧
        (∀ v ∈ parameterDomain e 0,
          f (parametrization e 0 v) = 0 ∧
          (ℓ (parametrization e 0 v).2).im = 0 ∧
          0 < (ℓ (parametrization e 0 v).2).re) ∧
        (∀ y ∈ e.source, f y = 0 → (ℓ y.2).im = 0 →
          parametrization e 0 (kernelProjection D B hB y) = y) := by
  dsimp only
  have hfd : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hs.mem_nhds hxs)).differentiableAt (by simp)
  have hB := phaseEquation_split ℓ hfd hx hpos R hR V heq
  let t : Set (A × E) := {y ∈ s | 0 < (ℓ y.2).re}
  have ht : IsOpen t := hs.inter (isOpen_lt continuous_const
    (Complex.continuous_re.comp (ℓ.continuous.comp continuous_snd)))
  have hL : ContDiffOn ℝ ∞ (phaseFunctional (A := A) ℓ) t :=
    (phaseFunctional (A := A) ℓ).contDiff.contDiffOn
  have hG : ContDiffOn ℝ ∞ (phaseEquation f ℓ) t :=
    (hf.mono (fun _ hy => hy.1)).prodMk hL
  obtain ⟨e,he,hxe,hes,hei⟩ :=
    exists_smooth_coordinateChart ht hG (show x ∈ t from ⟨hxs,hpos⟩) _ hB
  have hxG : phaseEquation f ℓ x = 0 := Prod.ext hx hphase
  refine ⟨hB,e,he,hxe,hes,hei,contDiffOn_parametrization e hei 0,?_,?_,?_,?_⟩
  · simpa only [hxG] using basePoint_mem_parameterDomain e he hxe
  · exact parametrization_kernelProjection e he hxe hxG
  · intro v hv
    have hval := parametrization_equation e he 0 hv
    exact ⟨congrArg Prod.fst hval,congrArg Prod.snd hval,(hes (e.map_target hv)).2⟩
  · intro y hy hfy hly
    exact parametrization_kernelProjection e he hy (Prod.ext hfy hly)

end Phase
end IndexTheory.Index.RegularPhaseSlice
#lint- only unusedArguments simpNF synTaut
