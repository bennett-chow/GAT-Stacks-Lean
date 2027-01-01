import Continuation.SignatureSmoothMayerVietoris.All
import Continuation.SignatureSmoothContractible.StarConvex

/-! The actual comparison on a union of two open convex sets, including disjoint sets. -/
noncomputable section
open Set TopologicalSpace IndexTheory.DeRham
open scoped Manifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem on_convex_open (U : Opens E) (hU : Convex ℝ (U : Set E)) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := 𝓘(ℝ, E)) (M := U) k) := by
  by_cases h : (U : Set E).Nonempty
  · obtain ⟨x, hx⟩ := h
    exact smoothToSingularHomologyMap_bijective_of_starConvex (hU.starConvex hx) hx k
  · let _ : IsEmpty U := ⟨fun x => h ⟨x.val, x.property⟩⟩
    exact smoothToSingularHomologyMap_bijective_of_totallyDisconnected k

example (U V : Opens E) (hU : Convex ℝ (U : Set E)) (hV : Convex ℝ (V : Set E)) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := 𝓘(ℝ, E)) (M := (U ⊔ V : Opens E)) k) :=
  smoothToSingularHomologyMap_bijective_sup U V (on_convex_open U hU) (on_convex_open V hV)
    (on_convex_open (U ⊓ V) (hU.inter hV)) k
