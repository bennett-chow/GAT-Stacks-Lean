import IndexTheory.Index.OriginalImageBoundaryData
import IndexTheory.Index.PhysicalPhaseKernelEquiv
import IndexTheory.Index.PhaseKernelFixedModel
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RecenteredPhaseKernel
open ReducibleEquationRecenter UniversalPhaseSplit4 RegularPhaseSlice
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- The actual affine recentering has the identity derivative on the original
maximum product norm, without a new coordinate space. -/
theorem hasFDerivAt_recenter (p : P) (u : E) (x : P × E) :
    HasFDerivAt (recenter p u) (ContinuousLinearMap.id ℝ (P × E)) x := by
  have h₁ : HasFDerivAt (fun y : P × E => p+y.1) (ContinuousLinearMap.fst ℝ P E) x :=
    hasFDerivAt_fst.const_add p
  have h₂ : HasFDerivAt (fun y : P × E => y.2-u) (ContinuousLinearMap.snd ℝ P E) x :=
    hasFDerivAt_snd.sub_const u
  have hd := h₁.prodMk h₂
  have he : (ContinuousLinearMap.fst ℝ P E).prod (ContinuousLinearMap.snd ℝ P E)=
      ContinuousLinearMap.id ℝ (P × E) := by ext w <;> rfl
  rw [he] at hd
  exact hd

omit [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Derivative of the actual recentered two-equation map at every point. -/
theorem equation_fderiv (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (x : P × E) (hG : DifferentiableAt ℝ G (recenter p u x))
    (hf : DifferentiableAt ℝ f1 (recenter p u x)) :
    fderiv ℝ (equation G f1 p u η) x=
      (fderiv ℝ G (recenter p u x)).prod (fderiv ℝ f1 (recenter p u x)) := by
  change fderiv ℝ (fun y => (G (recenter p u y),f1 (recenter p u y)-η)) x=_
  have ht := hasFDerivAt_recenter p u x
  have hd := (hG.hasFDerivAt.comp x ht).prodMk ((hf.hasFDerivAt.comp x ht).sub_const η)
  simpa only [equation,Function.comp_def,ContinuousLinearMap.comp_id] using hd.fderiv

/-- The genuine physical phase derivative, retaining the original equation
and the actual shifted spinor. -/
theorem joint_fderiv (G : P × E → F) (u ψ : E) (x : P × E)
    (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (jointEquation G u ψ) x=(fderiv ℝ G x).prod (phaseFunctional (innerSL ℂ ψ)) := by
  let L := phaseFunctional (A := P) (innerSL ℂ ψ)
  have he : (fun y : P × E => (Inner.inner ℂ ψ (u+y.2)).im)=
      fun y => (Inner.inner ℂ ψ u).im+L y := by
    funext y
    simp only [inner_add_right,Complex.add_im]
    rfl
  have hp : HasFDerivAt (fun y : P × E => (Inner.inner ℂ ψ (u+y.2)).im) L x := by
    rw [he]
    exact L.hasFDerivAt.const_add _
  exact (hG.hasFDerivAt.prodMk hp).fderiv

/-- The original phase-and-curvature derivative and the recentered full
phase derivative have literally equal kernels. Only output coordinates reorder. -/
theorem kernel_eq (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (x : P × E) (hG : DifferentiableAt ℝ G (recenter p u x))
    (hf : DifferentiableAt ℝ f1 (recenter p u x)) :
    ((fderiv ℝ (equation G f1 p u η) x).prod (phaseFunctional (innerSL ℂ x.2))).ker=
      (fderiv ℝ (fun y => (jointEquation G u (u+(recenter p u x).2) y,f1 y))
        (recenter p u x)).ker := by
  have hphys : u+(recenter p u x).2=x.2 := by
    change u+(x.2-u)=x.2
    abel
  rw [hphys,equation_fderiv G f1 p u η x hG hf]
  have hJ : DifferentiableAt ℝ (jointEquation G u x.2) (recenter p u x) := by
    let L := phaseFunctional (A := P) (innerSL ℂ x.2)
    have he : (fun y : P × E => (Inner.inner ℂ x.2 (u+y.2)).im)=
        fun y => (Inner.inner ℂ x.2 u).im+L y := by
      funext y
      simp only [inner_add_right,Complex.add_im]
      rfl
    have hp : HasFDerivAt (fun y : P × E => (Inner.inner ℂ x.2 (u+y.2)).im) L (recenter p u x) := by
      rw [he]
      exact L.hasFDerivAt.const_add _
    exact (hG.hasFDerivAt.prodMk hp).differentiableAt
  rw [hJ.fderiv_prodMk hf,joint_fderiv G u x.2 _ hG]
  ext v
  change (((fderiv ℝ G (recenter p u x)) v,(fderiv ℝ f1 (recenter p u x)) v),
    (phaseFunctional (innerSL ℂ x.2)) v)=((0,0),0) ↔
    (((fderiv ℝ G (recenter p u x)) v,(phaseFunctional (innerSL ℂ x.2)) v),
      (fderiv ℝ f1 (recenter p u x)) v)=((0,0),0)
  simp only [Prod.mk.injEq]
  tauto

/-- Transfer the already proved original physical-phase dimension to the
SAME actual recentered full equation, with its inherited original kernel norm. -/
theorem finite_dimension_from_original (G : P × E → F) (f1 : P × E → Z)
    (p : P) (u : E) (η : Z) (x : P × E)
    (hG : DifferentiableAt ℝ G (recenter p u x))
    (hf : DifferentiableAt ℝ f1 (recenter p u x))
    [FiniteDimensional ℝ (fderiv ℝ
      (fun y => (jointEquation G u (u+(recenter p u x).2) y,f1 y)) (recenter p u x)).ker]
    (k : ℤ) (hk : (Module.finrank ℝ (fderiv ℝ
      (fun y => (jointEquation G u (u+(recenter p u x).2) y,f1 y)) (recenter p u x)).ker : ℤ)=2*k-1) :
    FiniteDimensional ℝ
      ((fderiv ℝ (equation G f1 p u η) x).prod (phaseFunctional (innerSL ℂ x.2))).ker ∧
    (Module.finrank ℝ
      ((fderiv ℝ (equation G f1 p u η) x).prod (phaseFunctional (innerSL ℂ x.2))).ker : ℤ)=2*k-1 := by
  rw [kernel_eq G f1 p u η x hG hf]
  exact ⟨inferInstance,hk⟩
end IndexTheory.Index.RecenteredPhaseKernel
#lint- only unusedArguments simpNF synTaut
