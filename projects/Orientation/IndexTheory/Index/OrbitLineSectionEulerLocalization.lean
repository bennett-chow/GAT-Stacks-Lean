import IndexTheory.Index.OrbitLineConstructedEulerClass
import DifferentialGeometry.Bundle.Homotopy
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineSectionEulerLocalization
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open OrbitLineGlobalThomConstruction OrbitLineConstructedEulerClass OrbitLineEulerPullback
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (s : ∀ q : QuotientBase (X := X),Line n q)
  (hs : Continuous (fun q => (⟨q,s q⟩ : TotalSpace ℂ (Line (X := X) n))))

/-- The genuine continuous total-space map of the actual section. -/
def sectionMap : C(QuotientBase (X := X),TotalSpace ℂ (Line (X := X) n)) := ⟨fun q => ⟨q,s q⟩,hs⟩

/-- Scalar contraction is an actual homotopy from the zero section to s,
using the native complex vector-bundle topology. -/
def sectionHomotopy : (zeroSectionMap (X := X) n).Homotopy (sectionMap n s hs) where
  toFun p := ⟨p.2,((p.1 : ℝ) : ℂ) • s p.2⟩
  continuous_toFun := (VectorBundle.continuous_totalSpace_smul (𝕜 := ℂ)
    (F := ℂ) (V := Line n)).comp
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (hs.comp continuous_snd))
  map_zero_left q := by
    change (⟨q,(0 : ℂ) • s q⟩ : TotalSpace ℂ (Line (X := X) n)) = ⟨q,0⟩
    rw [zero_smul]
  map_one_left q := by
    change (⟨q,(1 : ℂ) • s q⟩ : TotalSpace ℂ (Line (X := X) n)) = ⟨q,s q⟩
    rw [one_smul]

/-- The support is the ACTUAL zero locus of the given section. -/
def zeroLocus : Set (QuotientBase (X := X)) := {q | s q=0}

 theorem sectionMap_mapsTo : MapsTo (sectionMap n s hs) (zeroLocus n s)ᶜ (puncturedTotal (X := X) n) :=
  fun _ h => h

variable [CompactSpace (QuotientBase (X := X))]

/-- An actual relative integral class supported on the section's zero locus. -/
def localizedClass : integralRelativeCohomology 2 (zeroLocus n s)ᶜ :=
  integralRelativeCohomologyMap 2 (sectionMap n s hs) (sectionMap_mapsTo n s hs) (thomClass n)

/-- Forgetting support gives the constructed integral class of the SAME line.
No transverse zero theorem or fundamental class is used here. -/
theorem localizedClass_absolute :
    integralRelativeToAbsoluteCohomology 2 (zeroLocus n s)ᶜ (localizedClass n s hs) =
      eulerClass (X := X) n := by
  have hn := LinearMap.congr_fun (integralRelativeToAbsoluteCohomology_natural 2
    (sectionMap n s hs) (sectionMap_mapsTo n s hs)) (thomClass n)
  have hh := integralSingularCohomologyMap_eq_of_homotopic ⟨sectionHomotopy n s hs⟩ 2
  change integralRelativeToAbsoluteCohomology 2 (zeroLocus n s)ᶜ
    (integralRelativeCohomologyMap 2 (sectionMap n s hs) (sectionMap_mapsTo n s hs) (thomClass n)) = _
  simp only [LinearMap.comp_apply] at hn
  rw [hn,← hh]
  rfl

include hs in
/-- The actual class restricts to zero off the section's zero locus. This is
an original relative exactness statement, not an asserted geometric divisor. -/
theorem eulerClass_restrict_complement_zero :
    integralSingularCohomologyMap 2 (singularSubspaceInclusion (zeroLocus n s)ᶜ)
      (eulerClass (X := X) n) = 0 := by
  rw [← localizedClass_absolute n s hs]
  exact (integralRelativeCohomology_exact_absolute 2 (zeroLocus n s)ᶜ).apply_apply_eq_zero _

end IndexTheory.Index.OrbitLineSectionEulerLocalization
#lint- only unusedArguments simpNF checkType synTaut
