import IndexTheory.Index.SphereOrbitPrincipalBundle
import IndexTheory.Index.OrbitLineGlobalThomNaturality
import IndexTheory.Index.HopfRestriction
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalHopfConstructedClass
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere)
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [MulAction Circle Y] [IsCancelSMul Circle Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  (h : C(UnitSphere E,Y)) (heq : ∀ (z : Circle) x, h (z • x)=z • h x)
  (n : ℤ)

def punctured : Set (TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine (E := E) n)) :=
  {p | p.snd ≠ 0}

def totalMap : C(TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine (E := E) n),
    TotalSpace ℂ (Line (X := Y) n)) :=
  ⟨HopfRestriction.totalMap h heq n,HopfRestriction.continuous_totalMap h heq n⟩

theorem totalMap_mapsTo : MapsTo (totalMap h heq n) (punctured (E := E) n)
    (OrbitLineEulerPullback.puncturedTotal (X := Y) n) := by
  intro p hp hz
  apply hp
  change (HopfRestriction.totalMap h heq n ⟨p.proj,p.snd⟩).snd=0 at hz
  rw [HopfRestriction.totalMap_fiber] at hz
  exact (HopfRestriction.linePullback h heq n p.proj).symm.injective
    (hz.trans (map_zero _).symm)

def zeroMap : C(Projectivization ℂ E,TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine (E := E) n)) :=
  ⟨Bundle.zeroSection ℂ (ComplexHopfAtlas.AssociatedLine n),Bundle.Trivialization.continuous_zeroSection ℂ⟩

def baseMap : C(Projectivization ℂ E,QuotientBase (X := Y)) :=
  ⟨HopfRestriction.baseMap h heq,HopfRestriction.continuous_baseMap h heq⟩

theorem totalMap_zero : (totalMap h heq n).comp (zeroMap (E := E) n)=
    (OrbitLineEulerPullback.zeroSectionMap n).comp (baseMap h heq) := by
  apply ContinuousMap.ext
  intro q
  change HopfRestriction.totalMap h heq n ⟨q,0⟩=⟨HopfRestriction.baseMap h heq q,0⟩
  rw [HopfRestriction.totalMap_fiber,map_zero]

variable [CompactSpace (QuotientBase (X := Y))]

/-- The genuine original Hopf total space receives a constructed relative
class through the actual retained equivariant sphere map. -/
def thomClass : integralRelativeCohomology 2 (punctured (E := E) n) :=
  integralRelativeCohomologyMap 2 (totalMap h heq n) (totalMap_mapsTo h heq n)
    (OrbitLineGlobalThomConstruction.thomClass (X := Y) n)

/-- Its zero-section image uses the original projective carrier and actual
Hopf line. No abstract replacement line or supplied relative class occurs. -/
def integralClass : integralSingularCohomology 2 (Projectivization ℂ E) :=
  integralSingularCohomologyMap 2 (zeroMap n)
    (integralRelativeToAbsoluteCohomology 2 (punctured n) (thomClass h heq n))

theorem integralClass_eq_pullback : integralClass h heq n=
    integralSingularCohomologyMap 2 (baseMap h heq)
      (OrbitLineConstructedEulerClass.eulerClass (X := Y) n) := by
  have hn := LinearMap.congr_fun (integralRelativeToAbsoluteCohomology_natural 2
    (totalMap h heq n) (totalMap_mapsTo h heq n))
    (OrbitLineGlobalThomConstruction.thomClass (X := Y) n)
  simp only [LinearMap.comp_apply] at hn
  unfold integralClass thomClass
  rw [hn,← LinearMap.comp_apply,← integralSingularCohomologyMap_comp,totalMap_zero,
    integralSingularCohomologyMap_comp,LinearMap.comp_apply]
  rfl

end IndexTheory.Index.OriginalHopfConstructedClass
#lint- only unusedArguments simpNF checkType synTaut
