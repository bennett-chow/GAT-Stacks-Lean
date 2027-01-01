import IndexTheory.Index.IntegralFiniteCoverLowVanishing
import IndexTheory.Index.OrbitLineRestrictedChartLowVanishing
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineCompactLowVanishing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitLineSmallPair OrbitLineMayerVietoris
open IntegralRelativeMayerVietoris IntegralFiniteCoverLowVanishing
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- A finite cover by actual principal charts supplies original relative
H⁰/H¹ vanishing for the WHOLE native line pair. Every required overlap is
an actual preimage of a base set, contained in one genuine chart. -/
theorem finite_cover {ι : Type*} (n : ℤ)
    (e : ι → Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [∀ i, MemTrivializationAtlas (e i)] (t : Finset ι)
    (hcover : (⋃ i ∈ t, (e i).baseSet) = univ) :
    Subsingleton (integralRelativeCohomology 0 (puncturedTotal (X := X) n)) ∧
      Subsingleton (integralRelativeCohomology 1 (puncturedTotal (X := X) n)) := by
  let U : ι → Set (NativeTotal (X := X) n) := fun i => totalSet n (e i).baseSet
  have hU (i : ι) : IsOpen (U i) :=
    (e i).open_baseSet.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))
  have hlow (i : ι) : Low (puncturedTotal n) (U i) :=
    OrbitLineRestrictedChartLowVanishing.zero_and_one n (e i) (e i).baseSet Subset.rfl
  have hoverlap (i : ι) (s : Finset ι) :
      Subsingleton (integralRelativeCohomology 0
        (onSubspace (U i ∩ ⋃ j ∈ s, U j) (puncturedTotal n))) := by
    let V := (e i).baseSet ∩ ⋃ j ∈ s, (e j).baseSet
    have heq : (U i ∩ ⋃ j ∈ s, U j) = totalSet n V := by
      ext p
      simp only [U,V,totalSet,mem_inter_iff,mem_preimage,mem_iUnion]
    rw [heq]
    exact (OrbitLineRestrictedChartLowVanishing.zero_and_one n (e i) V inter_subset_left).1
  have hc : (⋃ i ∈ t, U i) = univ := by
    have heq : (⋃ i ∈ t, U i) =
        (fun p : NativeTotal (X := X) n => p.proj) ⁻¹' (⋃ i ∈ t, (e i).baseSet) := by
      ext p
      simp only [U,totalSet,mem_iUnion,mem_preimage]
    rw [heq,hcover,preimage_univ]
  exact IntegralFiniteCoverLowVanishing.global (puncturedTotal n) U hU hlow hoverlap t hc

/-- Compactness selects a genuine finite subcover of the actual native
principal charts. The whole punctured-line pair then has vanishing original
relative H⁰/H¹, including empty bases and all integer weights. -/
theorem compact_zero_and_one [CompactSpace (QuotientBase (X := X))] (n : ℤ) :
    Subsingleton (integralRelativeCohomology 0 (puncturedTotal (X := X) n)) ∧
      Subsingleton (integralRelativeCohomology 1 (puncturedTotal (X := X) n)) := by
  let e := fun q : QuotientBase (X := X) => trivializationAt Circle (Fiber (X := X)) q
  have hU : ∀ q, IsOpen (e q).baseSet := fun q => (e q).open_baseSet
  have hc : (univ : Set (QuotientBase (X := X))) ⊆ ⋃ q, (e q).baseSet := by
    intro q _
    exact mem_iUnion.mpr ⟨q,FiberBundle.mem_baseSet_trivializationAt Circle (Fiber (X := X)) q⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun q => (e q).baseSet) hU hc
  have hcover : (⋃ q ∈ t, (e q).baseSet) = univ := Subset.antisymm (subset_univ _) ht
  exact finite_cover n e t hcover

end IndexTheory.Index.OrbitLineCompactLowVanishing
#lint- only unusedArguments simpNF checkType synTaut
