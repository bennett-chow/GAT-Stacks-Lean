import IndexTheory.Index.LevelSetFredholmCriticalValues
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CurvatureAffineReducible
variable {P Z E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The literal affine curvature fiber is one actual Coulomb parameter.
Both inverse identities are retained explicitly. -/
theorem affine_fiber_iff (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P) (c z : Z) (p : P) :
    -(c+L p)=z ↔ p=T3 (-z-c) := by
  constructor
  · intro h
    have hsum : c+L p = -z := neg_eq_iff_eq_neg.mp h
    have hv : L p = -z-c := by
      calc
        L p = (c+L p)-c := by abel
        _ = -z-c := congrArg (fun y => y-c) hsum
    exact (DFunLike.congr_fun hl p).symm.trans (congrArg T3 hv)
  · intro h
    rw [h]
    have hv := DFunLike.congr_fun hr (-z-c)
    change L (T3 (-z-c)) = -z-c at hv
    rw [hv]
    abel

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The actual affine-quadratic system has exactly one physical-zero solution.
The source maps and their genuine formulas are kept explicit, so an actual
consumer can identify these with the stored original-carrier operators. -/
theorem unique_reducible (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (B : E →L[ℝ] E →L[ℝ] Z) (D : P → E →L[ℂ] F) (c : Z) (u : E)
    (f1 f2 : P × E → Z) (G : P × E → F)
    (h1 : f1 = fun x => B (u+x.2) (u+x.2) - (c+L x.1))
    (h2 : f2 = fun x => -(c+L x.1))
    (hG : G = fun x => D x.1 (u+x.2)) (z : Z) :
    (∀ x : P × E, f2 x=z ↔ x.1=T3 (-z-c)) ∧
      (u+(T3 (-z-c),-u).2=0 ∧ G (T3 (-z-c),-u)=0 ∧
        f1 (T3 (-z-c),-u)=z) ∧
      (∀ x : P × E, u+x.2=0 → G x=0 → f1 x=z → x=(T3 (-z-c),-u)) := by
  have hf2 (x : P × E) : f2 x=z ↔ x.1=T3 (-z-c) := by
    rw [h2]
    exact affine_fiber_iff L T3 hr hl c z x.1
  have same {x : P × E} (hx : u+x.2=0) : f1 x=f2 x := by
    rw [h1,h2]
    change B (u+x.2) (u+x.2) - (c+L x.1) = -(c+L x.1)
    rw [hx,map_zero,zero_sub]
  have hz : u+(T3 (-z-c),-u).2=0 := add_neg_cancel u
  refine ⟨hf2,⟨hz,?_,?_⟩,?_⟩
  · rw [hG]
    change D _ (u+(-u))=0
    rw [add_neg_cancel,map_zero]
  · exact (same hz).trans ((hf2 _).mpr rfl)
  · intro x hx _ hf
    apply Prod.ext
    · exact (hf2 x).mp ((same hx).symm.trans hf)
    · exact eq_neg_of_add_eq_zero_right hx

end IndexTheory.Index.CurvatureAffineReducible
#lint- only unusedArguments simpNF synTaut
