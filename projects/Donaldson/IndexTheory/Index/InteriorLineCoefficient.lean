import IndexTheory.Index.PhysicalLineCoordinateChange
import IndexTheory.Index.InteriorRetainedChartData

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.InteriorLineCoefficient
open Set Topology Bundle
open scoped ContDiff
open InteriorRetainedChartData SplitSubmersionLevelSet
variable {A E F : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : A × E → F} {ℓ : E →L[ℂ] ℂ}
  {S : Set (A × E)} {D : (A × E) →L[ℝ] (F × ℝ)}

/-- Line coefficient in the genuine original interior phase coordinates. -/
def coefficient (C : Data f ℓ S D) (l m : E →L[ℂ] ℂ) (p : D.ker) : ℂ :=
  PhysicalLineTransitionSmooth.coefficient (0:E) l m (parametrization C.chart (0,0) p)

def domain (C : Data f ℓ S D) (l m : E →L[ℂ] ℂ) : Set (D.ker) :=
  {p | p ∈ C.parameterDomain ∧
    l (parametrization C.chart (0,0) p).2≠0 ∧ m (parametrization C.chart (0,0) p).2≠0}

/-- A genuine smooth ambient extension of the physical weight-one transition
on every actual interior coordinate patch. No quotient smoothness is assumed. -/
theorem coefficient_contDiffOn (C : Data f ℓ S D) (l m : E →L[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (coefficient C l m) (domain C l m) := by
  intro p hp
  have hs := (contDiffOn_parametrization C.chart C.inverse_smooth (0,0)).contDiffAt
    ((isOpen_parameterDomain C.chart (0,0)).mem_nhds hp.1)
  exact ((PhysicalLineTransitionSmooth.coefficient_contDiffAt (0:E) l m
    (by simpa only [zero_add] using hp.2.1) (by simpa only [zero_add] using hp.2.2)).comp p hs).contDiffWithinAt

/-- Exact compatibility with the native principal transition on the literal
quotient chart; the entire functional-nonzero chart overlap is retained. -/
theorem transition_chart (C : Data f ℓ S D)
    [act : MulAction Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      D.ker) (hq : C.Spec act q)
    (l m : E →L[ℂ] ℂ) (p : D.ker)
    (hp : p ∈ C.parameterDomain)
    (hl : l (parametrization C.chart (0,0) p).2≠0)
    (hm : m (parametrization C.chart (0,0) p).2≠0) :
    ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S (0:E)) l m
      (q.symm p) : Circle) : ℂ)=coefficient C l m p := by
  rw [hq.2.2.2 ⟨p,hp⟩]
  have h := PhysicalLineTransitionSmooth.transition_projection S (0:E) ha l m
    (C.representative ⟨p,hp⟩)
    (by simpa only [zero_add,C.representative_val] using hl)
    (by simpa only [zero_add,C.representative_val] using hm)
  simpa only [C.representative_val,coefficient] using h

/-- Smooth scalar action on the complex fiber over the entire ambient
functional-nonzero patch, ready for the native line atlas compatibility proof. -/
theorem fiberMap_contDiffOn (C : Data f ℓ S D) (l m : E →L[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (fun z : (D.ker) × ℂ => coefficient C l m z.1*z.2)
      (Prod.fst ⁻¹' domain C l m) :=
  ((coefficient_contDiffOn C l m).comp contDiffOn_fst (fun _ h => h)).mul contDiffOn_snd

/-- Exact native weight-one linear coordinate change in an actual retained
interior chart, with all principal/line instances constructed from physical
nonzero spinors. -/
theorem line_coordChange (C : Data f ℓ S D)
    [act : MulAction Circle S] [ContinuousSMul Circle S]
    (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (hn : ∀ x : S, (0:E)+x.val.2≠0)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      D.ker) (hq : C.Spec act q)
    (l m : E →L[ℂ] ℂ) (p : D.ker)
    (hp : p ∈ C.parameterDomain)
    (hl : l (parametrization C.chart (0,0) p).2≠0)
    (hm : m (parametrization C.chart (0,0) p).2≠0) (a : ℂ) :
    let := PhysicalPrincipalBundle.freeAction S (0:E) ha hn
    let := PhysicalPrincipalBundle.fiberBundle S (0:E) ha hn
    let := PhysicalPrincipalBundle.principalBundle S (0:E) ha hn
    let := fun i => PhysicalLineCoordinateChange.chart_mem S (0:E) ha hn i
    (Bundle.Trivialization.coordChangeL ℂ
      (CircleCoordinateLine.lineChart (PhysicalPrincipalBundle.coordinate S (0:E))
        (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) 1 l)
      (CircleCoordinateLine.lineChart (PhysicalPrincipalBundle.coordinate S (0:E))
        (PhysicalPrincipalBundle.coordinate_equivariant S (0:E) ha) 1 m)
      (q.symm p)) a=coefficient C l m p*a := by
  dsimp only
  rw [hq.2.2.2 ⟨p,hp⟩]
  have h := PhysicalLineCoordinateChange.actual_coordChange S (0:E) ha hn l m
    (C.representative ⟨p,hp⟩)
    (by simpa only [zero_add,C.representative_val] using hl)
    (by simpa only [zero_add,C.representative_val] using hm) a
  simpa only [C.representative_val,coefficient] using h

end IndexTheory.Index.InteriorLineCoefficient
#lint- only unusedArguments simpNF synTaut
