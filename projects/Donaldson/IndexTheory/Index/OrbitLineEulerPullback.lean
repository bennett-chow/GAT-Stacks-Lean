import IndexTheory.Index.OrbitLineZeroThom
import IndexTheory.Index.OrbitLineTotalMap

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineEulerPullback
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open DifferentialGeometry.Topology
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Actual complement of the zero section on the entire native associated line. -/
def puncturedTotal (n : ℤ) : Set (TotalSpace ℂ (Line (X := X) n)) := {p | p.snd≠0}

/-- The actual continuous zero section of the original native complex line. -/
def zeroSectionMap (n : ℤ) : C(QuotientBase (X := X),TotalSpace ℂ (Line (X := X) n)) :=
  ⟨Bundle.zeroSection ℂ (Line n),Bundle.Trivialization.continuous_zeroSection ℂ⟩

/-- Genuine zero-section pullback after forgetting relative support. This is an
operation on a SUPPLIED integral relative class, not an asserted construction
of a normalized global Thom class or a choice-independent first Chern class. -/
def eulerMap (n : ℤ) : integralRelativeCohomology 2 (puncturedTotal (X := X) n) →ₗ[ℤ]
    integralSingularCohomology 2 (QuotientBase (X := X)) :=
  (integralSingularCohomologyMap 2 (zeroSectionMap n)).comp
    (integralRelativeToAbsoluteCohomology 2 (puncturedTotal n))

/-- The genuinely constructed global zero-character class has zero zero-section
image in the original integral cohomology of the actual quotient. -/
theorem eulerMap_zeroThom : eulerMap (X := X) 0 OrbitLineZeroThom.thomClass=0 := by
  change integralSingularCohomologyMap 2 (zeroSectionMap 0)
    (integralRelativeToAbsoluteCohomology 2 (OrbitLineZeroThom.puncturedTotal (X := X))
      OrbitLineZeroThom.thomClass)=0
  rw [OrbitLineZeroThom.thomClass_absolute_zero,map_zero]

variable {Y : Type} [MulAction Circle Y] [IsCancelSMul Circle Y] [TopologicalSpace Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y) (hc : Continuous j)

/-- The SAME actual equivariant inclusion induces a continuous quotient map. -/
def baseMap : C(QuotientBase (X := Y),QuotientBase (X := X)) :=
  ⟨OrbitLinePullback.baseMap j hj,OrbitLinePullback.continuous_baseMap j hj hc⟩

/-- The SAME native total-space map uses the inverse of actual function restriction. -/
def totalMap (n : ℤ) :
    C(TotalSpace ℂ (Line (X := Y) n),TotalSpace ℂ (Line (X := X) n)) :=
  ⟨OrbitLineTotalMap.totalMap j hj n,OrbitLineTotalMap.continuous_totalMap j hj hc n⟩

theorem totalMap_mapsTo (n : ℤ) :
    MapsTo (totalMap j hj hc n) (puncturedTotal (X := Y) n) (puncturedTotal (X := X) n) := by
  intro p hp h
  apply hp
  exact (OrbitLinePullback.fiberEquiv j hj n p.proj).symm.injective
    (h.trans (map_zero (OrbitLinePullback.fiberEquiv j hj n p.proj).symm).symm)

/-- The native total map commutes with the actual zero sections, as functions. -/
theorem totalMap_zeroSection (n : ℤ) :
    (totalMap j hj hc n).comp (zeroSectionMap (X := Y) n)=
      (zeroSectionMap (X := X) n).comp (baseMap j hj hc) := by
  apply ContinuousMap.ext
  intro q
  change (⟨OrbitLinePullback.baseMap j hj q,
    (OrbitLinePullback.fiberEquiv j hj n q).symm 0⟩ : TotalSpace ℂ (Line (X := X) n))=
    ⟨OrbitLinePullback.baseMap j hj q,0⟩
  rw [map_zero]

/-- Exact original-cohomology naturality for ANY supplied relative class, proved
from the genuine total-space/zero-section square. No global Thom existence,
normalization, independence or Chern tensor identity is assumed or inferred. -/
theorem eulerMap_naturality (n : ℤ)
    (τ : integralRelativeCohomology 2 (puncturedTotal (X := X) n)) :
    eulerMap (X := Y) n (integralRelativeCohomologyMap 2 (totalMap j hj hc n)
      (totalMap_mapsTo j hj hc n) τ)=
    integralSingularCohomologyMap 2 (baseMap j hj hc) (eulerMap (X := X) n τ) := by
  have hn := LinearMap.congr_fun (integralRelativeToAbsoluteCohomology_natural 2
    (totalMap j hj hc n) (totalMap_mapsTo j hj hc n)) τ
  simp only [LinearMap.comp_apply] at hn
  change integralSingularCohomologyMap 2 (zeroSectionMap (X := Y) n)
    (integralRelativeToAbsoluteCohomology 2 (puncturedTotal (X := Y) n)
      (integralRelativeCohomologyMap 2 (totalMap j hj hc n) (totalMap_mapsTo j hj hc n) τ))=_
  rw [hn,← LinearMap.comp_apply,← integralSingularCohomologyMap_comp,
    totalMap_zeroSection,integralSingularCohomologyMap_comp,LinearMap.comp_apply]
  rfl

end IndexTheory.Index.OrbitLineEulerPullback
#lint- only unusedArguments simpNF synTaut
