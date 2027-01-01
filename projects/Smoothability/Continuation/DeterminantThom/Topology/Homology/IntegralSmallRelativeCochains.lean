/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralSmallCochainComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainExcision

/-! # IntegralSmallRelativeCochains
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralSmallRelativeCochains
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallCochainComparison IntegralSmallChainNaturality
universe u v
variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- Relative integral cochains on the actual small complex, for an arbitrary
subspace A and its induced cover. A need not be a member of the cover. -/
def relative (A : Set X) (U : ι → Set X) : CochainComplex (ModuleCat.{u} ℤ) ℕ :=
  kernel (restriction A U)

/-- The actual relative-small / small-X / small-A kernel sequence. -/
def sequence (A : Set X) (U : ι → Set X) :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (kernel.ι (restriction A U)) (restriction A U) (kernel.condition _)

/-- Exactness uses the explicitly proved degreewise integral extensions. -/
theorem sequence_shortExact (A : Set X) (U : ι → Set X) : (sequence A U).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let S := sequence A U
  let F := HomologicalComplex.eval (ModuleCat.{u} ℤ) (.up ℕ) n
  have hker : IsLimit (KernelFork.ofι S.f S.zero) := kernelIsKernel _
  refine
    { exact := (S.map F).exact_of_f_is_kernel (KernelFork.mapIsLimit _ hker F)
      mono_f := ?_
      epi_g := ?_ }
  · change Mono (F.map (kernel.ι (restriction A U)))
    infer_instance
  · exact (ModuleCat.epi_iff_surjective _).mpr (restriction_surjective A U n)

/-- The comparison starts at the literal original integral relative
cochain complex and restricts its actual cochains to actual small chains. -/
def comparison (A : Set X) (U : ι → Set X) :
    integralRelativeCochains A ⟶ relative A U :=
  kernel.map _ _ (IntegralSmallCochainComparison.comparison U)
    (IntegralSmallCochainComparison.comparison (subspaceCover A U)) (comparison_square A U)

/-- The actual full-to-small comparison is a morphism of the short exact
pair sequences, with the original subspace restriction on the full side. -/
def sequenceMap (A : Set X) (U : ι → Set X) :
    integralRelativeCochainSequence A ⟶ sequence A U where
  τ₁ := comparison A U
  τ₂ := IntegralSmallCochainComparison.comparison U
  τ₃ := IntegralSmallCochainComparison.comparison (subspaceCover A U)
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := (comparison_square A U).symm

/-- A short-exact comparison with quasi-isomorphisms in positions two and
three also has a quasi-isomorphism in position one. This is the actual
opposite-complex homology-sequence argument used by pinned excision. -/
theorem quasiIso_first {c : ComplexShape ℕ}
    {S T : ShortComplex (HomologicalComplex (ModuleCat.{u} ℤ) c)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₁ := by
  let F := HomologicalComplex.opFunctor (ModuleCat.{u} ℤ) c
  have h := HomologicalComplex.HomologySequence.quasiIso_τ₃
    (F.mapShortComplex.map (ShortComplex.opMap φ))
    (hT.op.map_of_exact F) (hS.op.map_of_exact F)
    (inferInstanceAs (QuasiIso (F.map φ.τ₃.op)))
    (inferInstanceAs (QuasiIso (F.map φ.τ₂.op)))
  exact (HomologicalComplex.quasiIso_opFunctor_map_iff φ.τ₁).mp h

/-- Genuine arbitrary-subspace relative open-cover comparison over Z.
Both X and A are compared using their actual small chain complexes. -/
theorem comparison_quasiIso (A : Set X) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    QuasiIso (comparison A U) := by
  exact quasiIso_first (sequenceMap A U) (integralRelativeCochainSequence_shortExact A)
    (sequence_shortExact A U)
    (IntegralSmallCochainComparison.comparison_quasiIso U hU hcover)
    (IntegralSmallCochainComparison.comparison_quasiIso (subspaceCover A U)
      (subspaceCover_open A U hU) (subspaceCover_covers A U hcover))

/-- The comparison identifies original relative integral cohomology in all
degrees with the actual induced-cover small-pair cohomology. -/
def cohomologyIso (n : ℕ) (A : Set X) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    integralRelativeCohomology n A ≅ (relative A U).homology n := by
  letI : QuasiIso (comparison A U) := comparison_quasiIso A U hU hcover
  exact asIso (HomologicalComplex.homologyMap (comparison A U) n)

end IndexTheory.Index.IntegralSmallRelativeCochains
