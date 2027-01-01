import IndexTheory.Index.OrbitLinePullback
import IndexTheory.Index.PhysicalLineTransitionSmooth

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalLineInclusionTransition
open Set Topology OrbitPrincipalFiber
variable {A E : Type*} [NormedAddCommGroup A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S T : Set (A × E)) (u : E) [MulAction Circle S] [MulAction Circle T]
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hb : ∀ (z : Circle) (x : T), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (j : S → T) (hv : ∀ x, (j x).val=x.val)
  (hj : ∀ (z : Circle) x, j (z • x)=z • j x)

include ha hb hv in
/-- Literal physical inclusions preserve every full functional chart domain. -/
theorem chartDomain_map_iff (l : E →L[ℂ] ℂ) (q : QuotientBase (X := S)) :
    OrbitLinePullback.baseMap j hj q ∈ CircleCoordinatePrincipal.chartDomain
      (PhysicalPrincipalBundle.coordinate T u) l ↔
    q ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) l := by
  induction q using Quotient.inductionOn with
  | h x =>
    change projection (j x) ∈ _ ↔ projection x ∈ _
    rw [CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant T u hb),
      CircleCoordinatePrincipal.projection_mem_chartDomain _
        (PhysicalPrincipalBundle.coordinate_equivariant S u ha)]
    change l (u+(j x).val.2)≠0 ↔ l (u+x.val.2)≠0
    rw [hv]

include ha hb hv in
/-- On the whole genuine overlap the actual weight-one principal cocycles
agree under the original quotient map. No freeness or smoothness is assumed. -/
theorem transition_map (l m : E →L[ℂ] ℂ) (q : QuotientBase (X := S))
    (hl : q ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) l)
    (hm : q ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) m) :
    ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate T u) l m
      (OrbitLinePullback.baseMap j hj q) : Circle) : ℂ)=
      ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S u) l m q : Circle) : ℂ) := by
  induction q using Quotient.inductionOn with
  | h x =>
    have hl' : l (u+x.val.2)≠0 :=
      (CircleCoordinatePrincipal.projection_mem_chartDomain _
        (PhysicalPrincipalBundle.coordinate_equivariant S u ha) l x).mp hl
    have hm' : m (u+x.val.2)≠0 :=
      (CircleCoordinatePrincipal.projection_mem_chartDomain _
        (PhysicalPrincipalBundle.coordinate_equivariant S u ha) m x).mp hm
    have ht := PhysicalLineTransitionSmooth.transition_projection T u hb l m (j x)
      (by simpa only [hv] using hl') (by simpa only [hv] using hm')
    have hs := PhysicalLineTransitionSmooth.transition_projection S u ha l m x hl' hm'
    change ((CircleCoordinateBundle.transition _ l m (projection (j x)) : Circle) : ℂ)=_
    rw [ht,hs,hv]

end IndexTheory.Index.PhysicalLineInclusionTransition
#lint- only unusedArguments simpNF synTaut
