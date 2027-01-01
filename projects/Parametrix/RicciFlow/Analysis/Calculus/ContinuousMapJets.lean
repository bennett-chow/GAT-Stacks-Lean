/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ContinuousMapSmoothFamily

/-!
# Continuous families of actual Banach-valued spatial jets

Compact pointwise spatial jets assemble into actual continuous-map-valued
multilinear derivatives. Continuity in another arbitrary topological parameter
is preserved, without assuming derivatives in either auxiliary parameter.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ContinuousMap
variable {P E F : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous compact family of multilinear maps gives the actual
multilinear map into the original continuous-function space. -/
def flipMultilinear (m : ℕ) (f : C(P, E [×m]→L[ℝ] F)) : E [×m]→L[ℝ] C(P, F) :=
  MultilinearMap.mkContinuous
    { toFun := fun v => ⟨fun p => f p v, continuous_eval_const v |>.comp f.continuous⟩
      map_update_add' := fun v i u w => by ext p; exact (f p).map_update_add v i u w
      map_update_smul' := fun v i c u => by ext p; exact (f p).map_update_smul v i c u }
    ‖f‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).mpr
      (fun p => ((f p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_coe_le_norm f p) (by positivity))))

/-- Evaluation agrees with the original multilinear action. -/
theorem flipMultilinear_apply (m : ℕ) (f : C(P, E [×m]→L[ℝ] F))
    (v : Fin m → E) (p : P) : flipMultilinear m f v p = f p v := rfl

/-- Compact multilinear assembly is an actual bounded linear operation. -/
def flipMultilinearCLM (m : ℕ) : C(P, E [×m]→L[ℝ] F) →L[ℝ] E [×m]→L[ℝ] C(P, F) :=
  LinearMap.mkContinuous
    { toFun := flipMultilinear m
      map_add' := fun f g => by ext v p; rfl
      map_smul' := fun c f => by ext v p; rfl }
    1 (fun f => by
      simp only [one_mul]
      apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
      intro v
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro p
      exact ((f p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_coe_le_norm f p) (by positivity)))

/-- The actual Banach-valued spatial jet is the compact assembly of its
actual pointwise jets. This identifies derivatives, rather than prescribing them. -/
theorem iteratedFDeriv_eq_flipMultilinear
    (m : ℕ) {f : E → C(P, F)} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hjet : Continuous (fun p => iteratedFDeriv ℝ m (fun y => f y p) x)) :
    iteratedFDeriv ℝ m f x = flipMultilinear m ⟨_, hjet⟩ := by
  ext v p
  have hh := (evalCLM ℝ p).iteratedFDeriv_comp_left hf (i := m) (by simp)
  exact (congrArg (fun L : E [×m]→L[ℝ] F => L v) hh).symm

/-- Evaluation commutes with every actual spatial derivative of a smooth
continuous-map-valued function. -/
theorem eval_iteratedFDeriv (m : ℕ) {f : E → C(P, F)} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (p : P) (v : Fin m → E) :
    (iteratedFDeriv ℝ m f x v) p = iteratedFDeriv ℝ m (fun y => f y p) x v := by
  have hh := (evalCLM ℝ p).iteratedFDeriv_comp_left hf (i := m) (by simp)
  exact (congrArg (fun L : E [×m]→L[ℝ] F => L v) hh).symm

/-- Evaluation of the genuine first Banach derivative. -/
theorem eval_fderiv {f : E → C(P, F)} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (p : P) (v : E) :
    (fderiv ℝ f x v) p = fderiv ℝ (fun y => f y p) x v := by
  simpa only [iteratedFDeriv_one_apply] using eval_iteratedFDeriv 1 hf p (fun _ => v)

/-- Evaluation of the genuine second Banach derivative. -/
theorem eval_fderiv_fderiv {f : E → C(P, F)} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (p : P) (v w : E) :
    (fderiv ℝ (fderiv ℝ f) x v w) p = fderiv ℝ (fderiv ℝ (fun y => f y p)) x v w := by
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using eval_iteratedFDeriv 2 hf p ![v, w]

/-- Jointly continuous pointwise spatial jets are jointly continuous as
actual Banach-valued spatial jets. The other parameter has only a topology. -/
theorem continuousOn_iteratedFDeriv_family
    {T : Type*} [TopologicalSpace T] {S : Set T} {U : Set E} (hU : IsOpen U)
    (f : T → E → C(P, F))
    (hs : ∀ t ∈ S, ContDiffOn ℝ ∞ (f t) U) (m : ℕ)
    (hc : ContinuousOn
      (fun q : (T × E) × P => iteratedFDeriv ℝ m (fun x => f q.1.1 x q.2) q.1.2)
      ((S ×ˢ U) ×ˢ univ)) :
    ContinuousOn (fun q : T × E => iteratedFDeriv ℝ m (f q.1) q.2) (S ×ˢ U) := by
  classical
  have hslice (q : T × E) (hq : q ∈ S ×ˢ U) :
      Continuous (fun p => iteratedFDeriv ℝ m (fun x => f q.1 x p) q.2) :=
    hc.comp_continuous (f := fun p : P => (q, p)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hq, mem_univ _⟩)
  let G : T × E → C(P, E [×m]→L[ℝ] F) := fun q =>
    if hq : q ∈ S ×ˢ U then ⟨_, hslice q hq⟩ else 0
  have hg : ContinuousOn G (S ×ˢ U) := by
    apply continuousOn_of_continuousOn_uncurry G
    apply hc.congr
    intro q hq
    change G q.1 q.2 = _
    simp only [G, dite_eq_left hq.1, ContinuousMap.coe_mk]
  apply ((flipMultilinearCLM (P := P) (E := E) (F := F) m).continuous.comp_continuousOn hg).congr
  intro q hq
  change iteratedFDeriv ℝ m (f q.1) q.2 = flipMultilinear m (G q)
  dsimp only [G]
  rw [dite_eq_left hq]
  exact iteratedFDeriv_eq_flipMultilinear m ((hs q.1 hq.1).contDiffAt (hU.mem_nhds hq.2))
    (hslice q hq)

end ContinuousMap
