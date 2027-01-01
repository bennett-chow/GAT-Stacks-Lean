import Continuation.KirbySiebenmannRealProjectiveBundle.Bundle
import Continuation.KirbySiebenmannRealProjectiveBundle.Compact
import Smoothability.Topology.CompactFiberBundle
import TauCeti.Topology.FiberBundle.Separation

/-! Compactness of the actual real projective bundle over a compact Hausdorff base. -/
noncomputable section
open Bundle
open scoped Bundle LinearAlgebra.Projectivization
namespace Smoothability.RealProjectiveBundle
variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (E : B → Type*) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ b, ContinuousConstSMul ℝ (E b)]

/-- The ordinary projective bundle on the actual vector fibers of the supplied vector bundle
has compact total space. The Hausdorff structure is inherited from the original base and model. -/
instance instCompactTotalSpace : CompactSpace (TotalSpace (ℙ ℝ F) (fun b => ℙ ℝ (E b))) :=
  compactSpace_bundle_totalSpace (F := ℙ ℝ F) (E := fun b => ℙ ℝ (E b))

end Smoothability.RealProjectiveBundle
