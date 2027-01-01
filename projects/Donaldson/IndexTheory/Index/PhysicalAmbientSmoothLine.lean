import IndexTheory.Index.PhysicalAmbientLineTransition
import IndexTheory.Index.CircleLineSmoothBundle

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.PhysicalAmbientSmoothLine
open Set Topology RegularPhaseSlice PhysicalAmbientQuotientManifold
open scoped ContDiff Manifold
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (S : Set (P × E)) (u : E)
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
  [a : MulAction Circle S] (hc : ContinuousSMul Circle S)
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hopen : IsOpen S) (hn : ∀ x:S, u+x.val.2≠0)

/-- Smoothness of the SAME physical associated line, with its original fiber
and diagonal-quotient bundle topology, over the constructed ambient atlas. -/
def SmoothLine (l₀ : E →L[ℂ] ℂ) (h₀ : Nonempty S → l₀≠0)
    (w : ∀ q : UniversalCircleQuotient4.orbitQuotient a, Witness S u hS hc ha hopen q) : Prop :=
  let := hc
  let := chartedSpace S u hS hc ha hopen l₀ h₀ w
  let coordinate := PhysicalPrincipalBundle.coordinate S u
  let heq := PhysicalPrincipalBundle.coordinate_equivariant S u ha
  let hcover := PhysicalPrincipalBundle.coordinate_cover S u hn
  let := CircleCoordinateBundle.freeAction coordinate heq hcover
  let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
  let := CircleCoordinateBundle.principalBundle coordinate heq hcover
  let := fun q => RealComplexBundleRestrict.realModule (OrbitAssociatedLine.Line (X:=S) 1) q
  let := fun q => RealComplexBundleRestrict.realTower (OrbitAssociatedLine.Line (X:=S) 1) q
  let := RealComplexBundleRestrict.realVectorBundle (OrbitAssociatedLine.Line (X:=S) 1)
  ContMDiffVectorBundle ∞ ℂ (OrbitAssociatedLine.Line (X:=S) 1)
    𝓘(ℝ,(phaseFunctional (A := P) l₀).ker)

theorem smoothLine (l₀ : E →L[ℂ] ℂ) (h₀ : Nonempty S → l₀≠0)
    (w : ∀ q : UniversalCircleQuotient4.orbitQuotient a, Witness S u hS hc ha hopen q) :
    SmoothLine S u hS hc ha hopen hn l₀ h₀ w := by
  let := hc
  let := chartedSpace S u hS hc ha hopen l₀ h₀ w
  exact CircleLineSmoothBundle.contMDiffVectorBundle
    (PhysicalPrincipalBundle.coordinate S u)
    (PhysicalPrincipalBundle.coordinate_equivariant S u ha)
    (PhysicalPrincipalBundle.coordinate_cover S u hn)
    𝓘(ℝ,(phaseFunctional (A := P) l₀).ker)
    (PhysicalAmbientLineTransition.transition_contMDiffOn S u hS hc ha hopen l₀ h₀ w)

/-- The full pre-excision ambient construction: actual reference model,
covering atlas, smooth quotient and the smooth original weight-one line.
All choices are outputs; the empty locus is allowed. -/
theorem exists_manifold_and_line :
    ∃ (l₀ : E →L[ℂ] ℂ) (h₀ : Nonempty S → l₀≠0)
      (w : ∀ q : UniversalCircleQuotient4.orbitQuotient a, Witness S u hS hc ha hopen q),
      (let := chartedSpace S u hS hc ha hopen l₀ h₀ w;
        IsManifold 𝓘(ℝ,(phaseFunctional (A := P) l₀).ker) ∞
          (UniversalCircleQuotient4.orbitQuotient a)) ∧
      SmoothLine S u hS hc ha hopen hn l₀ h₀ w := by
  obtain ⟨l₀,h₀⟩ := exists_reference S u hn
  let w := fun q => Classical.choice (nonempty_witness S u hS hc ha hopen hn q)
  exact ⟨l₀,h₀,w,isManifold S u hS hc ha hopen l₀ h₀ w,
    smoothLine S u hS hc ha hopen hn l₀ h₀ w⟩

end IndexTheory.Index.PhysicalAmbientSmoothLine
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalAmbientSmoothLine.exists_manifold_and_line
#print axioms IndexTheory.Index.PhysicalAmbientSmoothLine.exists_manifold_and_line
#lint- only unusedArguments simpNF synTaut
