import IndexTheory.Index.OrbitAssociatedLine
import IndexTheory.Index.CircleCoordinateBundle

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CircleCoordinateLine
open Set Topology Bundle
open OrbitPrincipalFiber CircleCoordinatePrincipal
variable {X ι : Type*} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (coordinate : ι → C(X,ℂ))
  (heq : ∀ i (z : Circle) x, coordinate i (z • x)=(z:ℂ)*coordinate i x)
  (hcover : ∀ x : X, ∃ i, coordinate i x≠0)

/-- The original normalized phase chart, now a native principal-bundle chart. -/
def principalChart (i : ι) : Bundle.Trivialization Circle (π Circle (Fiber (X := X))) :=
  bundleTrivialization (trivialization coordinate heq i)

theorem principalChart_memAtlas (i : ι) :
    let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
    MemTrivializationAtlas (principalChart coordinate heq i) := by
  let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
  exact ⟨⟨i,rfl⟩⟩

@[simp] theorem principalChart_baseSet (i : ι) :
    (principalChart coordinate heq i).baseSet=chartDomain coordinate i := rfl

theorem principalChart_inverse (i : ι) (q : QuotientBase (X := X)) (z : Circle) :
    totalHomeomorph ((principalChart coordinate heq i).toOpenPartialHomeomorph.symm (q,z))=
      z • localSection coordinate i q := rfl

/-- Sections are the actual phase-normalized original points. -/
theorem principalSection_eq (i : ι) (q : QuotientBase (X := X)) (hq : q ∈ chartDomain coordinate i) :
    (principalChart coordinate heq i).principalSection q=
      ⟨localSection coordinate i q,projection_localSection coordinate i q⟩ := by
  apply Subtype.ext
  have h := congrArg totalHomeomorph ((principalChart coordinate heq i).mk_symm hq (1:Circle))
  rw [principalChart_inverse,one_smul] at h
  simpa [Bundle.Trivialization.principalSection] using h

variable [IsCancelSMul Circle X] [FiberBundle Circle (Fiber (X := X))]
  [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [hmem : ∀ i, MemTrivializationAtlas (principalChart coordinate heq i)]

theorem principalSection_sdiv (i j : ι) (q : QuotientBase (X := X))
    (hi : q ∈ chartDomain coordinate i) (hj : q ∈ chartDomain coordinate j) :
    (principalChart coordinate heq j).principalSection q /ₛ
      (principalChart coordinate heq i).principalSection q=CircleCoordinateBundle.transition coordinate i j q := by
  rw [(principalChart coordinate heq i).sdiv_principalSection hi]
  rw [principalSection_eq coordinate heq j q hj]
  rfl

/-- The weight-n line is constructed on the actual orbit quotient and actual
orbit fibers, using the produced principal bundle, not a bundle-existence premise. -/
abbrev Line (n : ℤ) (q : QuotientBase (X := X)) := OrbitAssociatedLine.Line n q

/-- The actual normalized sections induce complex-linear local charts. -/
def lineChart (n : ℤ) (i : ι) : Bundle.Trivialization ℂ (π ℂ (Line (X := X) n)) :=
  OrbitAssociatedLine.trivialization n (principalChart coordinate heq i)

instance lineChart_isLinear (n : ℤ) (i : ι) : (lineChart coordinate heq n i).IsLinear ℂ :=
  OrbitAssociatedLine.trivialization_isLinear _ _

/-- Exact actual phase transition; n=1 is the requested weight-one line. -/
theorem coordChange (n : ℤ) (i j : ι) (q : QuotientBase (X := X))
    (hq : q ∈ chartDomain coordinate i ∩ chartDomain coordinate j) (a : ℂ) :
    (Bundle.Trivialization.coordChangeL ℂ (lineChart coordinate heq n i)
      (lineChart coordinate heq n j) q) a=
      ((CircleCoordinateBundle.transition coordinate i j q:Circle):ℂ)^n*a := by
  have h := OrbitAssociatedLine.coordChange n (principalChart coordinate heq i)
    (principalChart coordinate heq j) q hq a
  rw [principalSection_sdiv coordinate heq i j q hq.1 hq.2] at h
  exact h

end IndexTheory.Index.CircleCoordinateLine
#lint- only unusedArguments simpNF synTaut
