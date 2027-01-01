import Continuation.KirbySiebenmannProjectiveFrames.Bundle
import Continuation.KirbySiebenmannSplitVanishing.Generators

/-! The characteristic pullback vanishes for a genuinely continuous ordered orthogonal splitting. -/
noncomputable section
open CategoryTheory Bundle TopologicalSpace Set Submodule
open scoped Bundle LinearAlgebra.Projectivization
namespace Smoothability
open RealProjectiveBundle TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
variable {B : TopCat.{0}} [T2Space B] [CompactSpace B] {F J : Type} [Finite J]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]

/-- A continuous ordered family of mutually orthogonal lines spanning each original fiber
suffices to kill every class vanishing on the PL bar, without trivializing the individual lines. -/
theorem vectorBundleClassifierPullback_zero_of_projective_lines
    (L : J → (x : B) → ℙ ℝ (E x))
    (hc : ∀ j, Continuous (fun x => TotalSpace.mk' (ℙ ℝ F) x (L j x)))
    (ho : ∀ x i j, i ≠ j → ∀ a ∈ (L i x).submodule, ∀ b ∈ (L j x).submodule,
      inner ℝ a b = 0) (hsp : ∀ x, (⨆ i, (L i x).submodule) = ⊤)
    (m : F ≃L[ℝ] (J → ℝ)) (d : ℕ)
    (β : (SSet.toTop.obj (topBar F)).singularCohomology R₂ F₂ R₂ d)
    (hβ : TopCat.singularCohomologyMap (SSet.toTop.map (plBarInclusion F)) d β = 0) :
    vectorBundleClassifierPullback F E d β = 0 := by
  classical
  choose W hW t ht hv using fun (p : B) (j : J) =>
    exists_local_line_generator (F := F) E (L j) (hc j) p
  let U (p : B) := ⨅ j, W p j
  have hp (p : B) : p ∈ U p := by
    change p ∈ ((⨅ j, W p j : Opens B) : Set B)
    rw [Opens.coe_iInf, mem_iInter]
    exact hW p
  let r (p : B) (j : J) : U p → W p j := Set.inclusion (iInf_le (W p) j)
  let s (p : B) (x : U p) (j : J) : E x.val := t p j (r p j x)
  have h (p : B) (x : U p) (j : J) := hv p j (r p j x)
  have he (p : B) (x : U p) (j : J) : span ℝ {s p x j} = (L j x.val).submodule :=
    (congrArg Projectivization.submodule (h p x j).choose_spec)
  have hs (p : B) (x : U p) (j : J) : s p x j ∈ (L j x.val).submodule :=
    (he p x j) ▸ mem_span_singleton_self _
  refine vectorBundleClassifierPullback_zero_of_line_generators U (fun p => ⟨p, hp p⟩)
    (fun x j => (L j x).submodule) s (fun p j => (ht p j).comp (continuous_inclusion _))
    (fun p x j => (h p x j).choose) he (fun p x i j hij =>
      ho x.val i j hij _ (hs p x i) _ (hs p x j)) ?_ m d β hβ
  intro p x
  apply top_unique
  rw [← hsp x.val]
  apply iSup_le
  intro j
  rw [← he p x j]
  exact (span_singleton_le_iff_mem _ _).mpr (subset_span (mem_range_self j))

end Smoothability
