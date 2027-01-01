import IndexTheory.Index.ReducibleBlockSplitting
import IndexTheory.Index.QuadraticBilinearCalculus
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleEquationRecenter
open Set Filter Topology Metric
open OriginalProductCircleAction ReducibleBlockSplitting
open scoped ContDiff
/-- Differentiability and the two actual linear slices determine the derivative
on the unchanged product norm; no operator-norm regularity is presumed. -/
theorem derivative_from_slices {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × E → F) (D : E →L[ℝ] F)
    (hf : DifferentiableAt ℝ f 0)
    (hP : ∀ p, f (p,0)=0) (hE : ∀ v, f (0,v)=D v) :
    fderiv ℝ f 0=D.comp (ContinuousLinearMap.snd ℝ P E) := by
  have hiP := hf.hasFDerivAt.comp (0 : P) (ContinuousLinearMap.inl ℝ P E).hasFDerivAt
  have hiE := hf.hasFDerivAt.comp (0 : E) (ContinuousLinearMap.inr ℝ P E).hasFDerivAt
  have hp : f ∘ ContinuousLinearMap.inl ℝ P E = fun _ => 0 := funext hP
  have he : f ∘ ContinuousLinearMap.inr ℝ P E = D := funext hE
  rw [hp] at hiP
  change HasFDerivAt (f ∘ ContinuousLinearMap.inr ℝ P E) _ _ at hiE
  rw [he] at hiE
  have ep := hiP.unique (hasFDerivAt_const (0 : F) (0 : P))
  have ee := hiE.unique D.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro x
  have hx : x=(x.1,0)+(0,x.2) := by simp
  rw [hx,map_add]
  have hpx := congrArg (fun A : P →L[ℝ] F => A x.1) ep
  have hex := congrArg (fun A : E →L[ℝ] F => A x.2) ee
  change fderiv ℝ f 0 (x.1,0)=0 at hpx
  change fderiv ℝ f 0 (0,x.2)=D x.2 at hex
  rw [hpx,hex,zero_add]
  change D x.2=D (0+x.2)
  rw [zero_add]

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Translation from actual physical spinor and Coulomb increments back to the
original shifted coordinates, centered at the genuine reducible (p,-u). -/
def recenter (p : P) (u : E) (x : P × E) : P × E := (p+x.1,x.2-u)

/-- The actual perturbed joint SW equation, recentered at that reducible. -/
def equation (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (x : P × E) : F × Z := (G (recenter p u x),f1 (recenter p u x)-η)

/-- Recenter the genuine signed equations. The physical-zero identities imply
the exact block derivative; the genuine Circle invariance gives equivariance. -/
theorem equation_analysis
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (p : P) (η : Z) (hη : -(c+L p)=η) :
    ContDiff ℝ ∞ (equation G f1 p u η) ∧ equation G f1 p u η 0=0 ∧
      fderiv ℝ (equation G f1 p u η) 0=block (D p) L ∧
      (∀ (z : Circle) x, equation G f1 p u η (fixedFirst P E z x)=
        fixedSecond F Z z (equation G f1 p u η x)) := by
  let G0 : P × E → F := G ∘ recenter p u
  have hphys (x : P × E) : u+(recenter p u x).2=x.2 := by
    change u+(x.2-u)=x.2
    abel
  have hG0 (x : P × E) : G0 x=D (p+x.1) x.2 := by
    change G (recenter p u x)=_
    rw [hG]
    change D (p+x.1) (u+(recenter p u x).2)=_
    rw [hphys]
  have hF0 (x : P × E) : f1 (recenter p u x)-η=B x.2 x.2-L x.1 := by
    rw [hf1]
    change (B (u+(recenter p u x).2) (u+(recenter p u x).2)-
      (c+L (p+x.1)))-η=_
    rw [hphys,map_add,← hη]
    abel
  have htr : ContDiff ℝ ∞ (recenter p u) :=
    (contDiff_const.add contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)
  have hgs : ContDiff ℝ ∞ G0 := hg.comp htr
  have hds : fderiv ℝ G0 0=((D p).restrictScalars ℝ).comp
      (ContinuousLinearMap.snd ℝ P E) := by
    apply derivative_from_slices G0 ((D p).restrictScalars ℝ)
      (hgs.differentiable (by simp) 0)
    · intro a
      rw [hG0,map_zero]
    · intro v
      rw [hG0,add_zero]
      rfl
  let F0 : P × E → Z := fun x => B x.2 x.2-L x.1
  have hfs : ContDiff ℝ ∞ F0 :=
    ((QuadraticBilinearCalculus.contDiff_diagonal B).comp contDiff_snd).sub
      (L.contDiff.comp contDiff_fst)
  have hfd : HasFDerivAt F0 (-L.comp (ContinuousLinearMap.fst ℝ P E)) 0 := by
    have hq := (QuadraticBilinearCalculus.hasFDerivAt_diagonal B hB (0 : E)).comp
      (0 : P × E) (ContinuousLinearMap.snd ℝ P E).hasFDerivAt
    have hl := L.hasFDerivAt.comp (0 : P × E) (ContinuousLinearMap.fst ℝ P E).hasFDerivAt
    have hd := hq.sub hl
    change HasFDerivAt F0
      (((2 : ℝ) • B 0).comp (ContinuousLinearMap.snd ℝ P E)-
        L.comp (ContinuousLinearMap.fst ℝ P E)) 0 at hd
    simpa only [map_zero,smul_zero,ContinuousLinearMap.zero_comp,zero_sub] using hd
  have he : equation G f1 p u η = fun x => (G0 x,F0 x) := by
    funext x
    exact Prod.ext rfl (hF0 x)
  rw [he]
  refine ⟨hgs.prodMk hfs,?_,?_,?_⟩
  · apply Prod.ext
    · change G0 0=0
      rw [hG0]
      exact (D (p+0)).map_zero
    · change B 0 0-L 0=0
      simp
  · have hd := ((hgs.differentiable (by simp) 0).hasFDerivAt).prodMk hfd
    rw [hds] at hd
    exact hd.fderiv
  · intro z x
    apply Prod.ext
    · change G0 (fixedFirst P E z x)=(z : ℂ) • G0 x
      rw [hG0]
      change D (p+x.1) ((z : ℂ) • x.2)=(z : ℂ) • G0 x
      rw [map_smul,hG0]
    · change B ((z : ℂ) • x.2) ((z : ℂ) • x.2)-L x.1=B x.2 x.2-L x.1
      rw [hinv]
end IndexTheory.Index.ReducibleEquationRecenter
#lint- only unusedArguments simpNF synTaut
