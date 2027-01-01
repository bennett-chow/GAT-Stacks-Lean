/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralSmallRelativeCochains

/-! # IntegralCompatibleRelativeCochains
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralCompatibleRelativeCochains
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallCochainComparison
universe u v w
variable {X : Type u} [TopologicalSpace X] {ι : Type v} {κ : Type w}

/-- The actual restriction for compatible covers on X and its original
subspace A. The cover on A need not be definitionally the induced cover. -/
def restriction (A : Set X) (U : ι → Set X) (V : κ → Set A)
    (hVU : ∀ i, ∃ j, MapsTo (singularSubspaceInclusion A) (V i) (U j)) :
    smallCochains U ⟶ smallCochains V :=
  dualMap (IntegralSmallChainNaturality.map (singularSubspaceInclusion A) V U hVU)

/-- Genuine degreewise surjectivity by actual integral functional extension. -/
theorem restriction_surjective (A : Set X) (U : ι → Set X) (V : κ → Set A)
    (hVU : ∀ i, ∃ j, MapsTo (singularSubspaceInclusion A) (V i) (U j)) (n : ℕ) :
    Function.Surjective ((restriction A U V hVU).f n) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := IntegralSmallChainSplitting.extend_functional n V φ.hom
  obtain ⟨χ, hχ⟩ := integralSingularCochainPullback_subspace_surjective n A ψ
  refine ⟨ModuleCat.ofHom (χ.comp (integralSingularSmallChains n U).subtype), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change χ ((integralSingularChainMap (singularSubspaceInclusion A)).f n c.val) = φ.hom c
  exact (LinearMap.congr_fun hχ c.val).trans (LinearMap.congr_fun hψ c)

/-- The relative small-pair complex for these actual compatible covers. -/
def relative (A : Set X) (U : ι → Set X) (V : κ → Set A)
    (hVU : ∀ i, ∃ j, MapsTo (singularSubspaceInclusion A) (V i) (U j)) :
    CochainComplex (ModuleCat.{u} ℤ) ℕ := kernel (restriction A U V hVU)

def sequence (A : Set X) (U : ι → Set X) (V : κ → Set A)
    (hVU : ∀ i, ∃ j, MapsTo (singularSubspaceInclusion A) (V i) (U j)) :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (kernel.ι (restriction A U V hVU)) (restriction A U V hVU) (kernel.condition _)

theorem sequence_shortExact (A : Set X) (U : ι → Set X) (V : κ → Set A)
    (hVU : ∀ i, ∃ j, MapsTo (singularSubspaceInclusion A) (V i) (U j)) :
    (sequence A U V hVU).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let S := sequence A U V hVU
  let F := HomologicalComplex.eval (ModuleCat.{u} ℤ) (.up ℕ) n
  have hker : IsLimit (KernelFork.ofι S.f S.zero) := kernelIsKernel _
  refine
    { exact := (S.map F).exact_of_f_is_kernel (KernelFork.mapIsLimit _ hker F)
      mono_f := ?_
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (restriction_surjective A U V hVU n) }
  change Mono (F.map (kernel.ι (restriction A U V hVU)))
  infer_instance

theorem comparison_square (A : Set X) (U : ι → Set X) (V : κ → Set A)
    (hVU : ∀ i, ∃ j, MapsTo (singularSubspaceInclusion A) (V i) (U j)) :
    integralSingularCochainMap (singularSubspaceInclusion A) ≫
        IntegralSmallCochainComparison.comparison V =
      IntegralSmallCochainComparison.comparison U ≫ restriction A U V hVU := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

/-- Comparison from the original relative integral cochains, preserving
the original full restriction and the two specified small-chain covers. -/
def comparison (A : Set X) (U : ι → Set X) (V : κ → Set A)
    (hVU : ∀ i, ∃ j, MapsTo (singularSubspaceInclusion A) (V i) (U j)) :
    integralRelativeCochains A ⟶ relative A U V hVU :=
  kernel.map _ _ (IntegralSmallCochainComparison.comparison U)
    (IntegralSmallCochainComparison.comparison V) (comparison_square A U V hVU)

def sequenceMap (A : Set X) (U : ι → Set X) (V : κ → Set A)
    (hVU : ∀ i, ∃ j, MapsTo (singularSubspaceInclusion A) (V i) (U j)) :
    integralRelativeCochainSequence A ⟶ sequence A U V hVU where
  τ₁ := comparison A U V hVU
  τ₂ := IntegralSmallCochainComparison.comparison U
  τ₃ := IntegralSmallCochainComparison.comparison V
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := (comparison_square A U V hVU).symm

/-- Actual relative open-cover comparison for independently specified
compatible open covers of X and A. -/
theorem comparison_quasiIso (A : Set X) (U : ι → Set X) (V : κ → Set A)
    (hVU : ∀ i, ∃ j, MapsTo (singularSubspaceInclusion A) (V i) (U j))
    (hU : ∀ i, IsOpen (U i)) (hcU : ∀ x, ∃ i, x ∈ U i)
    (hV : ∀ i, IsOpen (V i)) (hcV : ∀ x, ∃ i, x ∈ V i) :
    QuasiIso (comparison A U V hVU) :=
  IntegralSmallRelativeCochains.quasiIso_first (sequenceMap A U V hVU)
    (integralRelativeCochainSequence_shortExact A) (sequence_shortExact A U V hVU)
    (IntegralSmallCochainComparison.comparison_quasiIso U hU hcU)
    (IntegralSmallCochainComparison.comparison_quasiIso V hV hcV)

end IndexTheory.Index.IntegralCompatibleRelativeCochains
