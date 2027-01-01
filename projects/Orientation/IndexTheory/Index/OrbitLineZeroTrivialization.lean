import IndexTheory.Index.OrbitLineMultiplication

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineZeroTrivialization
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
variable {X : Type*} [MulAction Circle X] [IsCancelSMul Circle X]

/-- An actual zero-character equivariant function is constant on its original
orbit fiber; no global principal section is involved. -/
theorem evaluation_independent (q : QuotientBase (X := X)) (x y : Fiber q) (s : Line 0 q) :
    s x=s y := by
  have h := map_smulₛₗ s (x /ₛ y : Circle) y
  change s ((x /ₛ y : Circle) • y)=((↑(x /ₛ y : Circle):ℂ)^(0:ℤ))*s y at h
  simpa only [sdiv_smul,zpow_zero,one_mul] using h

/-- Canonical zero-character fiber equivalence, independent of its representative. -/
def zeroEquiv (q : QuotientBase (X := X)) : Line 0 q ≃L[ℂ] ℂ :=
  evaluation 0 q ⟨q.out,Quotient.out_eq q⟩

theorem zeroEquiv_apply (q : QuotientBase (X := X)) (s : Line 0 q) (x : Fiber q) :
    zeroEquiv q s=s x := evaluation_independent q _ x s

/-- The literal zero-character total space is canonically trivial. -/
def totalEquiv : TotalSpace ℂ (Line (X := X) 0) ≃ QuotientBase (X := X) × ℂ where
  toFun p := (p.proj,zeroEquiv p.proj p.snd)
  invFun p := ⟨p.1,(zeroEquiv p.1).symm p.2⟩
  left_inv p := by cases p; simp only [ContinuousLinearEquiv.symm_apply_apply]
  right_inv p := by simp only [ContinuousLinearEquiv.apply_symm_apply]

variable [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Every actual principal trivialization gives this very same global map. -/
theorem chart_formula (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] (p : TotalSpace ℂ (Line (X := X) 0)) :
    totalEquiv p=trivialization 0 e p := by
  apply Prod.ext
  · rfl
  · exact zeroEquiv_apply p.proj p.snd (e.principalSection p.proj)

theorem continuous_totalEquiv : Continuous (totalEquiv (X := X)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt Circle (Fiber (X := X)) p.proj
  have he : (totalEquiv (X := X) : _ → _)=trivialization 0 e := funext (chart_formula e)
  rw [he]
  exact (trivialization 0 e).continuousAt ((trivialization 0 e).mem_source.mpr
    (mem_baseSet_trivializationAt Circle (Fiber (X := X)) p.proj))

theorem continuous_totalEquiv_symm : Continuous (totalEquiv (X := X)).symm := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt Circle (Fiber (X := X)) p.1
  let l := trivialization 0 e
  apply l.continuousAt_of_comp_left (f := (totalEquiv (X := X)).symm) continuous_fst.continuousAt
    (mem_baseSet_trivializationAt Circle (Fiber (X := X)) p.1)
  have he : (fun q => l ((totalEquiv (X := X)).symm q))=id := by
    funext q
    rw [← chart_formula e]
    exact totalEquiv.apply_symm_apply q
  change ContinuousAt (fun q => l ((totalEquiv (X := X)).symm q)) p
  rw [he]
  exact continuousAt_id

/-- Whole native zero-character associated bundle trivialization, with both
continuities proved in the original topologies. -/
def homeomorph : TotalSpace ℂ (Line (X := X) 0) ≃ₜ QuotientBase (X := X) × ℂ where
  toEquiv := totalEquiv
  continuous_toFun := continuous_totalEquiv
  continuous_invFun := continuous_totalEquiv_symm

end IndexTheory.Index.OrbitLineZeroTrivialization
#lint- only unusedArguments simpNF synTaut
