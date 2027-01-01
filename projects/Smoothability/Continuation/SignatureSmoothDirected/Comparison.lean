import Continuation.SignatureSmoothDirected.SmoothStage
import Continuation.SignatureSmoothDirected.OrdinaryStage
import Continuation.SignatureSmoothNaturality.ForgetfulMap

/-! The canonical homology comparison on a directed open union. -/

noncomputable section
open Manifold CategoryTheory TopologicalSpace AlgebraicTopology
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Comparison in a fixed degree on every stage of an increasing open cover implies comparison in
that degree on its union. All vertical maps forget smoothness on the original homology groups. -/
theorem smoothToSingularHomologyMap_bijective_of_directed_open_cover
    {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J] (U : J → Opens M) (V : Opens M)
    (hU : Monotone U) (hUV : ∀ i, U i ≤ V) (hcov : ∀ x : V, ∃ i, (x : M) ∈ U i)
    (k : ℕ) (hstage : ∀ i, Function.Bijective
      (smoothToSingularHomologyMap (I := I) (M := U i) k)) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := V) k) := by
  have hK (K : Set V) (h : IsCompact K) : ∃ i, Set.MapsTo (Subtype.val : V → M) K (U i) := by
    apply h.elim_directed_cover (fun i => Subtype.val ⁻¹' (U i : Set M))
      (fun i => (U i).isOpen.preimage continuous_subtype_val)
    · intro x _
      exact Set.mem_iUnion.mpr (hcov x)
    · exact Monotone.directed_le fun _ _ hij => Set.preimage_mono (hU hij)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨i, a, rfl⟩ :=
      exists_smoothHomologyMap_inclusion_eq_of_compact_absorption U V hUV hK k x
    have ha := (smoothToSingularHomologyMap_natural (Opens.inclusion (hUV i))
      (contMDiff_inclusion (I := I) (hUV i)) k a).symm.trans hx
    have hcov' : (V : Set M) ⊆ ⋃ j, (U j : Set M) :=
      fun x hx => Set.mem_iUnion.mpr (hcov ⟨x, hx⟩)
    obtain ⟨j, hij, hj⟩ := TauCeti.exists_singularHomologyMap_inclusion_eq_zero
      (ModuleCat.of ℝ (ULift.{0} ℝ)) k (Y := TopCat.of M) (U := fun i => (U i : Set M))
      (V := (V : Set M)) (fun _ _ h => hU h) hUV
      (fun i => (U i).isOpen.preimage continuous_subtype_val) hcov' (i := i)
      (smoothToSingularHomologyMap (I := I) (M := U i) k a) ha
    have hz : smoothHomologyMap (Opens.inclusion (hU hij))
        (contMDiff_inclusion (hU hij)) k a = 0 := by
      apply (hstage j).1
      rw [map_zero, smoothToSingularHomologyMap_natural]
      exact hj
    calc
      smoothHomologyMap (Opens.inclusion (hUV i)) (contMDiff_inclusion (hUV i)) k a =
          smoothHomologyMap (Opens.inclusion (hUV j)) (contMDiff_inclusion (hUV j)) k
            (smoothHomologyMap (Opens.inclusion (hU hij)) (contMDiff_inclusion (hU hij)) k a) :=
        (smoothHomologyMap_comp (Opens.inclusion (hU hij)) (contMDiff_inclusion (hU hij))
          (Opens.inclusion (hUV j)) (contMDiff_inclusion (hUV j)) k a).symm
      _ = 0 := by rw [hz, map_zero]
  · intro y
    obtain ⟨i, b, hb⟩ :=
      exists_realSingularHomologyMap_inclusion_eq_of_compact_absorption U V hU hUV hK k y
    obtain ⟨a, ha⟩ := (hstage i).2 b
    refine ⟨smoothHomologyMap (Opens.inclusion (hUV i)) (contMDiff_inclusion (hUV i)) k a, ?_⟩
    rw [smoothToSingularHomologyMap_natural, ha]
    exact hb

end IndexTheory.DeRham
