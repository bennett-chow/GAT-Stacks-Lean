import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-! Smooth cutoffs for bundle-valued maps over varying base points. -/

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

/-- A cutoff extends local regularity of a bundle-valued map globally when its
closed support lies in the regularity domain and the base map is globally regular. -/
theorem ContMDiffOn.smul_totalSpace_of_tsupport
    {a : M → 𝕜} {b : M → B} {v : ∀ x, V (b x)} {U : Set M}
    (ha : ContMDiffOn J 𝓘(𝕜) n a U) (hv : ContMDiffOn J (I.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (v x)) U)
    (hU : IsOpen U) (hs : tsupport a ⊆ U) (hb : ContMDiff J I n b) :
    ContMDiff J (I.prod 𝓘(𝕜, F)) n
      (fun x => TotalSpace.mk' F (b x) (a x • v x)) := by
  intro x
  by_cases hx : x ∈ tsupport a
  · exact (ha.smul_totalSpace hv).contMDiffAt (hU.mem_nhds (hs hx))
  · apply ((contMDiff_zeroSection 𝕜 V).comp hb).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Function.comp_apply, zeroSection, Pi.zero_apply] at hy ⊢
    rw [hy, zero_smul]
