import IndexTheory.FredholmOrientation.S06Neighborhood
import Mathlib.Tactic.Linter

/-! R5 on the generic SW-shaped maps used by Pro. Algebraic shape supplies
the slice identity, curvature smoothness and circle identities. The genuine
analytic Fredholm, splitting and compactness producers remain explicit. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.SWShapeNeighborhood

open Set Topology IndexTheory.Index LevelSetFredholmCriticalValues S06FieldInterface
open scoped ContDiff

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem dirac_slice
    (G : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (hG : G = fun x => D x.1 (u + x.2))
    (hg : ContDiff ℝ ∞ G) (x : P × E) :
    (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x.1).restrictScalars ℝ := by
  have hpair : HasFDerivAt (fun v : E => (x.1, v)) (ContinuousLinearMap.inr ℝ P E) x.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2)
  have hp : HasFDerivAt (fun v : E => G (x.1, v))
      ((fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E)) x.2 :=
    (hg.differentiable (by simp) x).hasFDerivAt.comp x.2 hpair
  have hq : HasFDerivAt (fun v => D x.1 (u + v)) ((D x.1).restrictScalars ℝ) x.2 := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def,
      ContinuousLinearMap.coe_restrictScalars', id_eq] using
      ((D x.1).restrictScalars ℝ).hasFDerivAt.comp x.2
      ((hasFDerivAt_id x.2).const_add u)
  have he : (fun v : E => G (x.1, v)) = fun v => D x.1 (u + v) := by rw [hG]
  rw [he] at hp
  exact hp.unique hq

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem dirac_circle
    (G : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (hG : G = fun x => D x.1 (u + x.2)) (z : Circle) (x : P × E) :
    G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x := by
  rw [hG]
  have hp : u + (UniversalCircle4.shiftCircle u z x).2 = (z : ℂ) • (u + x.2) := by
    simp only [UniversalCircle4.shiftCircle]
    abel
  change D x.1 (u + (UniversalCircle4.shiftCircle u z x).2) = _
  rw [hp, map_smul]

theorem curvature_smooth
    (f : P × E → Z) (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hf : f = fun x => B (u + x.2) (u + x.2) - (c + L x.1)) : ContDiff ℝ ∞ f := by
  rw [hf]
  fun_prop

theorem curvature_circle
    (f : P × E → Z) (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hf : f = fun x => B (u + x.2) (u + x.2) - (c + L x.1))
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v) = B v v)
    (z : Circle) (x : P × E) : f (UniversalCircle4.shiftCircle u z x) = f x := by
  rw [hf]
  have hp : u + (UniversalCircle4.shiftCircle u z x).2 = (z : ℂ) • (u + x.2) := by
    simp only [UniversalCircle4.shiftCircle]
    abel
  change B (u + (UniversalCircle4.shiftCircle u z x).2)
    (u + (UniversalCircle4.shiftCircle u z x).2) - (c + L x.1) = _
  rw [hp, hinv]

/-- Generic SW-shaped handoff, with no literal carriers and no regular-value
assumption. The conclusion is uniform in η and every supplied Coulomb inverse. -/
theorem kernelOrientationNear [CompleteSpace P] [CompleteSpace E]
    (G : P × E → F) (f₁ f₂ : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G = fun x => D x.1 (u + x.2))
    (hf₁ : f₁ = fun x => B (u + x.2) (u + x.2) - (c + L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v) = B v v)
    (hsplit : ∀ x : P × E, u + x.2 ≠ 0 → G x = 0 →
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ a, (D a).IsFredholm)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (h₂ : ContDiff ℝ ∞ f₂)
    (k : ℤ) (hindex : ∀ a, (D a).toLinearMap.index = k)
    (hcompact : ∀ x, IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x))
    (hcurv : ∀ T3 : Z →L[ℝ] P,
      L.comp T3 = ContinuousLinearMap.id ℝ Z →
      T3.comp L = ContinuousLinearMap.id ℝ P →
      ∀ x, u + x.2 ≠ 0 → G x = 0 →
        (restrictedDerivative G f₂ x).IsFredholm ∧
        (restrictedDerivative G f₂ x).toLinearMap.index = 2 * (D x.1).toLinearMap.index) :
    ∀ T3 : Z →L[ℝ] P,
      L.comp T3 = ContinuousLinearMap.id ℝ Z →
      T3.comp L = ContinuousLinearMap.id ℝ P →
      ∀ η : Z, KernelOrientationNear G f₁ u η := by
  intro T3 hr hl η
  refine S06Neighborhood.kernelOrientationNear G (fun x => D x.1) u f₁ f₂ L hg
    (fun x hn hz => ⟨hg, dirac_slice G D u hG hg x, hsplit x hn hz⟩)
    (fun x => hD x.1) hsecond k (fun x => hindex x.1) T3 hr hl
    (curvature_smooth f₁ L B c u hf₁) h₂ ?_ hcompact
    (dirac_circle G D u hG) (curvature_circle f₁ L B c u hf₁ hinv) η
  intro x hn hz
  obtain ⟨hf, hi⟩ := hcurv T3 hr hl x hn hz
  exact ⟨hf, by simpa only [hindex] using hi⟩

end IndexTheory.FredholmOrientation.SWShapeNeighborhood

#lint- only unusedArguments simpNF checkType synTaut
