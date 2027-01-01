import IndexTheory.Index.PhysicalOpenPhaseChange
import IndexTheory.Index.PhysicalOpenPhaseChart
import IndexTheory.Index.PhysicalPrincipalBundle

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.PhysicalOpenPhaseTransition
open Set Topology RegularPhaseSlice PhysicalOpenPhaseDomain PhysicalOpenPhaseChart OrbitPrincipalFiber
open scoped ContDiff
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (S : Set (P × E)) (u : E)
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
  [a : MulAction Circle S] (hc : ContinuousSMul Circle S)
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hopen : IsOpen S)

/-- The actual ambient chart source tests the physical functional on every
original representative, without choosing or assuming a smooth representative. -/
theorem projection_mem_source (l : E →L[ℂ] ℂ) [Nonempty (domain S u l)] (x : S) :
    projection x ∈ (chart S u hS a hc ha l hopen).source ↔ l (u+x.val.2)≠0 := by
  rw [chart_source]
  constructor
  · rintro ⟨y,hy,h⟩
    have hd := (CircleCoordinatePrincipal.projection_mem_chartDomain
      (PhysicalPrincipalBundle.coordinate S u)
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) l y).mpr hy
    change projection y=projection x at h
    rw [h] at hd
    exact (CircleCoordinatePrincipal.projection_mem_chartDomain
      (PhysicalPrincipalBundle.coordinate S u)
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) l x).mp hd
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem overlap_nonzero (l m : E →L[ℂ] ℂ)
    [Nonempty (domain S u l)] [Nonempty (domain S u m)]
    (x : (phaseFunctional (A := P) l).ker)
    (hx : x ∈ ((chart S u hS a hc ha l hopen).symm.trans
      (chart S u hS a hc ha m hopen)).source) : m x.val.2≠0 := by
  have hd : x ∈ domain S u l := by
    rw [← chart_target S u hS a hc ha l hopen]
    exact hx.1
  have hs := hx.2
  change (chart S u hS a hc ha l hopen).symm x ∈
    (chart S u hS a hc ha m hopen).source at hs
  rw [chart_inverse_original S u hS a hc ha l hopen x hd] at hs
  have h := (projection_mem_source S u hS hc ha hopen m ⟨realization u l x,hd.1⟩).mp hs
  change m (u+(x.val.2-u))≠0 at h
  have he : u+(x.val.2-u)=x.val.2 := by abel
  rwa [he] at h

/-- The whole actual quotient chart change equals physical phase normalization
as a function on the complete overlap. It is not merely a center derivative. -/
theorem transition_formula (l m : E →L[ℂ] ℂ) (hm : m≠0)
    [Nonempty (domain S u l)] [Nonempty (domain S u m)]
    (x : (phaseFunctional (A := P) l).ker)
    (hx : x ∈ ((chart S u hS a hc ha l hopen).symm.trans
      (chart S u hS a hc ha m hopen)).source) :
    (chart S u hS a hc ha m hopen) ((chart S u hS a hc ha l hopen).symm x)=
      PhysicalPhaseNormalization.normalize m hm x.val := by
  have hd : x ∈ domain S u l := by
    rw [← chart_target S u hS a hc ha l hopen]
    exact hx.1
  have hn := overlap_nonzero S u hS hc ha hopen l m x hx
  have ht := PhysicalOpenPhaseChange.normalize_mem_domain S u hS l m hm ⟨x,hd⟩ hn
  have hp := PhysicalOpenPhaseChange.normalize_projection S u hS ha l m hm ⟨x,hd⟩ hn
  calc
    (chart S u hS a hc ha m hopen) ((chart S u hS a hc ha l hopen).symm x)
        = (chart S u hS a hc ha m hopen)
          (projection (X := S) ⟨realization u l x,hd.1⟩) :=
      congrArg (chart S u hS a hc ha m hopen)
        (chart_inverse_original S u hS a hc ha l hopen x hd)
    _ = (chart S u hS a hc ha m hopen)
          (projection (X := S) ⟨realization u m
            (PhysicalPhaseNormalization.normalize m hm x.val),ht.1⟩) :=
      congrArg (chart S u hS a hc ha m hopen) hp.symm
    _ = PhysicalPhaseNormalization.normalize m hm x.val :=
      chart_apply S u hS a hc ha m hopen ⟨PhysicalPhaseNormalization.normalize m hm x.val,ht⟩

/-- Genuine smooth compatibility of the original ambient quotient charts in
their actual Banach hyperplanes, on every complete chart overlap. -/
theorem transition_contDiffOn (l m : E →L[ℂ] ℂ) (hm : m≠0)
    [Nonempty (domain S u l)] [Nonempty (domain S u m)] :
    ContDiffOn ℝ ∞ ((chart S u hS a hc ha l hopen).symm.trans
      (chart S u hS a hc ha m hopen))
      ((chart S u hS a hc ha l hopen).symm.trans
        (chart S u hS a hc ha m hopen)).source := by
  apply ((PhysicalPhaseNormalization.between_contDiffOn (P := P) l m hm).mono
    (fun x hx => overlap_nonzero S u hS hc ha hopen l m x hx)).congr
  intro x hx
  exact transition_formula S u hS hc ha hopen l m hm x hx

end IndexTheory.Index.PhysicalOpenPhaseTransition
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalOpenPhaseTransition.transition_contDiffOn
#print axioms IndexTheory.Index.PhysicalOpenPhaseTransition.transition_contDiffOn
#lint- only unusedArguments simpNF synTaut
