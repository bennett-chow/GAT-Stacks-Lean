import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.MetricCotangentCoulombH4
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.CoulombBanach4
private theorem closed_complete {X : Type*} [UniformSpace X]
    (hX : CompleteSpace X) (S : Set X) (hS : IsClosed S) : CompleteSpace S := by
  let := hX
  exact hS.isComplete.completeSpace_coe

private theorem product_complete {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    (hX : CompleteSpace X) (hY : CompleteSpace Y) : CompleteSpace (X × Y) := by
  let := hX
  let := hY
  infer_instance

/- Assemble the ordinary closed-subspace proof using the exact uniform
structure already stored in the accepted ambient completeness proof. -/
open Lean Meta Elab Term in
elab "storedClosedComplete% " ht:term " using " ct:term : term => do
  let h ← elabTerm ht none
  let c ← elabTerm ct none
  let hty ← inferType h
  let cty ← inferType c
  unless hty.isAppOfArity ``CompleteSpace 2 do
    throwError "Expected actual ambient completeness"
  unless cty.isAppOfArity ``IsClosed 3 do
    throwError "Expected actual closed kernel"
  let ha := hty.getAppArgs
  let ca := cty.getAppArgs
  let u ← getDecLevel ha[0]!
  return mkAppN (mkConst ``closed_complete [u]) #[ha[0]!, ha[1]!, h, ca[2]!, c]

/- Assemble product completeness with the original stored uniform structures. -/
open Lean Meta Elab Term in
elab "storedProductComplete% " xt:term " and " yt:term : term => do
  let x ← elabTerm xt none
  let y ← elabTerm yt none
  let tx ← inferType x
  let ty ← inferType y
  unless tx.isAppOfArity ``CompleteSpace 2 && ty.isAppOfArity ``CompleteSpace 2 do
    throwError "Expected actual completeness proofs"
  let xa := tx.getAppArgs
  let ya := ty.getAppArgs
  let u ← getDecLevel xa[0]!
  let v ← getDecLevel ya[0]!
  return mkAppN (mkConst ``product_complete [u,v])
    #[xa[0]!, ya[0]!, xa[1]!, ya[1]!, x, y]

open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4
open MetricCotangentCodifferentialH1 SmoothRealCodifferential4 CodifferentialPairing
open MetricCotangentL2Real MetricCotangentImaginaryLow
open Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
variable    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
    [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Completeness of the literal closed Coulomb kernel, with its unchanged
inherited original imaginary-H4 uniform structure and norm. -/
abbrev K4CompleteSpace :=
  storedClosedComplete% (MetricCotangentImaginaryH4.imaginaryH4CompleteSpace Q ρ a b ha hb)
    using (ProCoulomb4.isClosed_K4 Q ρ a b ha hb)

variable {κ : Type*} (C : SpinCCocycle4 I M κ)
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))

/-- The actual Coulomb-direction/original-positive-H4 product is complete in its
inherited product norm. No PDE or inverse operator is required. -/
abbrev K4PositiveH4ProductCompleteSpace :=
  storedProductComplete% (K4CompleteSpace Q ρ a b ha hb)
    and (HermitianSectionH4.h4Complete (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g η c d hc hd)
end IndexTheory.Index.CoulombBanach4
