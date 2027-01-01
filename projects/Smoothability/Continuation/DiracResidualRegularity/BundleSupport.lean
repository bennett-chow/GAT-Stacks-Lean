import Continuation.DiracGaussianCutoff.BundleSupport
import Continuation.DiracPartialConnection.BundleOperations

/-! Smooth cutoffs within an arbitrary parameter domain. -/

open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : ℕ∞ω}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A cutoff extends local bundle regularity within a parameter domain when its closed
support inside that domain lies in the open regularity region. The base map need only be
regular on the parameter domain; neither the parameter domain nor its support is assumed compact. -/
theorem ContMDiffOn.smul_totalSpace_of_tsupport_inter
    {a : M → 𝕜} {b : M → B} {v : ∀ x, V (b x)} {U D : Set M}
    (ha : ContMDiffOn J 𝓘(𝕜) n a D) (hv : ContMDiffOn J (I.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (v x)) U)
    (hU : IsOpen U) (hs : tsupport a ∩ D ⊆ U) (hb : ContMDiffOn J I n b D) :
    ContMDiffOn J (I.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (a x • v x)) D := by
  intro x hx
  by_cases hxa : x ∈ tsupport a
  · exact (ha x hx).smul_totalSpace
      ((hv.contMDiffAt (hU.mem_nhds (hs ⟨hxa, hx⟩))).contMDiffWithinAt)
  · apply (hb x hx).zero_bundle.congr_of_eventuallyEq
    · filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hxa).filter_mono nhdsWithin_le_nhds]
        with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hxa, zero_smul]
