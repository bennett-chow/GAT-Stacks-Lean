import IndexTheory.Index.IntegralSmallRelativeCochains
import IndexTheory.Index.OrbitAssociatedLine
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineSmallPair
open CategoryTheory Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open DifferentialGeometry.Topology IntegralSmallRelativeCochains
universe u v
variable {X : Type u} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  {ι : Type v}

/-- The SAME native PC/GC associated-line total space, for arbitrary weight. -/
abbrev NativeTotal (n : ℤ) := TotalSpace ℂ (Line (X := X) n)

/-- The actual complement of the zero section, with no replacement by a
chosen trivial line or a determinant weight-two carrier. -/
def puncturedTotal (n : ℤ) : Set (NativeTotal (X := X) n) := {p | p.snd ≠ 0}

/-- The pulled-back base cover on the original native total space. -/
def totalCover (n : ℤ) (U : ι → Set (QuotientBase (X := X))) :
    ι → Set (NativeTotal (X := X) n) := fun i => (fun p => p.proj) ⁻¹' U i

theorem totalCover_open (n : ℤ) (U : ι → Set (QuotientBase (X := X)))
    (hU : ∀ i, IsOpen (U i)) : ∀ i, IsOpen (totalCover n U i) :=
  fun i => (hU i).preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))

omit [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))] in
theorem totalCover_covers (n : ℤ) (U : ι → Set (QuotientBase (X := X)))
    (hU : ∀ q, ∃ i, q ∈ U i) : ∀ p, ∃ i, p ∈ totalCover n U i := fun p => hU p.proj

/-- The literal native punctured-line pair has the genuine integral
open-cover comparison. This is a cochain comparison, not a global Thom class. -/
theorem comparison_quasiIso (n : ℤ) (U : ι → Set (QuotientBase (X := X)))
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ q, ∃ i, q ∈ U i) :
    QuasiIso (IntegralSmallRelativeCochains.comparison (puncturedTotal (X := X) n) (totalCover n U)) :=
  IntegralSmallRelativeCochains.comparison_quasiIso (puncturedTotal (X := X) n) (totalCover n U)
    (totalCover_open n U hU) (totalCover_covers n U hcover)

/-- The actual relative integral cohomology in every degree, including
Thom degree two, is identified with the induced-cover small-pair cohomology. -/
def cohomologyIso (k : ℕ) (n : ℤ) (U : ι → Set (QuotientBase (X := X)))
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ q, ∃ i, q ∈ U i) :
    integralRelativeCohomology k (puncturedTotal (X := X) n) ≅
      (IntegralSmallRelativeCochains.relative (puncturedTotal (X := X) n) (totalCover n U)).homology k :=
  IntegralSmallRelativeCochains.cohomologyIso k (puncturedTotal (X := X) n) (totalCover n U)
    (totalCover_open n U hU) (totalCover_covers n U hcover)

end IndexTheory.Index.OrbitLineSmallPair
#lint- only unusedArguments simpNF checkType synTaut
