import Continuation.SignatureSmoothDirected.Comparison
import Continuation.SignatureSmoothMayerVietoris.OpenUnion
import Continuation.SignatureSmoothContractible.StarConvex
import Mathlib.Data.Finset.Lattice.Prod
import Mathlib.Analysis.Normed.Module.Convex

/-! The homology comparison on finite unions of convex open sets and on their directed union. -/

noncomputable section
open Manifold Set TopologicalSpace Metric Function
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The canonical smooth-to-continuous homology comparison is bijective in every degree. -/
def IsSmoothToSingularIso (I : ModelWithCorners ℝ E H) (N : Type u) [TopologicalSpace N]
    [ChartedSpace H N] : Prop :=
  ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := N) k)

end Defs

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `U` is a finite union of convex open sets. -/
def IsFinConvexUnion (U : Opens E) : Prop :=
  ∃ s : Finset (Opens E), (∀ V ∈ s, Convex ℝ (V : Set E)) ∧ s.sup id = U

/-- Step one: by (a) and (b), `P` holds for finite unions of convex open sets. -/
theorem prop_finset_sup_of_convex (P : Opens E → Prop)
    (hconv : ∀ U : Opens E, Convex ℝ (U : Set E) → P U)
    (hunion : ∀ U V : Opens E, P U → P V → P (U ⊓ V) → P (U ⊔ V)) :
    ∀ (n : ℕ) (s : Finset (Opens E)), s.card ≤ n → (∀ V ∈ s, Convex ℝ (V : Set E)) →
      P (s.sup id) := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs), Finset.sup_empty]
    exact hconv ⊥ (by rw [Opens.coe_bot]; exact convex_empty)
  | succ n ih =>
    intro s hs hs'
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ih ∅ (by simp) (by simp)
    · have hcard : (s.erase a).card ≤ n := by
        rw [Finset.card_erase_of_mem ha]
        omega
      have hconv' : ∀ V ∈ s.erase a, Convex ℝ (V : Set E) :=
        fun V hV => hs' V (Finset.mem_of_mem_erase hV)
      rw [← Finset.insert_erase ha, Finset.sup_insert]
      refine hunion _ _ (hconv a (hs' a ha)) (ih _ hcard hconv') ?_
      have heq : a ⊓ (s.erase a).sup id = ((s.erase a).image (fun b => a ⊓ b)).sup id := by
        rw [Finset.sup_image, Finset.sup_inf_distrib_left]
        rfl
      rw [id, heq]
      refine ih _ (Finset.card_image_le.trans hcard) ?_
      intro V hV
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hV
      rw [Opens.coe_inf]
      exact (hs' a ha).inter (hconv' b hb)

theorem prop_of_isFinConvexUnion (P : Opens E → Prop)
    (hconv : ∀ U : Opens E, Convex ℝ (U : Set E) → P U)
    (hunion : ∀ U V : Opens E, P U → P V → P (U ⊓ V) → P (U ⊔ V)) {U : Opens E}
    (hU : IsFinConvexUnion U) : P U := by
  obtain ⟨s, hs, rfl⟩ := hU
  exact prop_finset_sup_of_convex P hconv hunion s.card s le_rfl hs

end Convex

section ConvexComparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual comparison is bijective in every degree on a convex open set. -/
theorem isSmoothToSingularIso_of_convex (U : Opens E) (hU : Convex ℝ (U : Set E)) :
    IsSmoothToSingularIso 𝓘(ℝ, E) U := by
  rcases (U : Set E).eq_empty_or_nonempty with h | ⟨c, hc⟩
  · let _ : IsEmpty U := ⟨fun p => (Set.eq_empty_iff_forall_notMem.mp h) p.1 p.2⟩
    exact fun k => smoothToSingularHomologyMap_bijective_of_totallyDisconnected k
  · exact fun k => smoothToSingularHomologyMap_bijective_of_starConvex (hU.starConvex hc) hc k

/-- The canonical map is bijective on every finite union of convex open subsets. -/
theorem isSmoothToSingularIso_of_isFinConvexUnion {V : Opens E} (hV : IsFinConvexUnion V) :
    IsSmoothToSingularIso 𝓘(ℝ, E) V :=
  prop_of_isFinConvexUnion (fun U => IsSmoothToSingularIso 𝓘(ℝ, E) U)
    isSmoothToSingularIso_of_convex
    (fun U W hU hW hUW => smoothToSingularHomologyMap_bijective_sup U W hU hW hUW) hV

/-- Every open subset of a real normed space is the directed union of the finite unions of
convex open subsets that it contains. Its canonical smooth-to-continuous homology map is bijective
in each degree. -/
theorem smoothToSingularHomologyMap_bijective_open_normedSpace (V : Opens E) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := 𝓘(ℝ, E)) (M := V) k) := by
  classical
  let B := {W : Opens E // Convex ℝ (W : Set E) ∧ W ≤ V}
  let U (s : Finset B) : Opens E := s.sup Subtype.val
  have hUV (s : Finset B) : U s ≤ V := Finset.sup_le fun i _ => i.property.2
  have hcov (x : V) : ∃ s : Finset B, (x : E) ∈ U s := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp V.isOpen (x : E) x.property
    let W : B := ⟨⟨Metric.ball (x : E) ε, Metric.isOpen_ball⟩, convex_ball _ _, hball⟩
    have hx : (x : E) ∈ W.val := Metric.mem_ball_self hε
    exact ⟨{W}, (Finset.le_sup (f := Subtype.val) (Finset.mem_singleton_self W)) hx⟩
  refine smoothToSingularHomologyMap_bijective_of_directed_open_cover U V
    (Finset.monotone_sup Subtype.val) hUV hcov k (fun s => ?_)
  refine isSmoothToSingularIso_of_isFinConvexUnion (V := U s) ?_ k
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro W hW
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
    exact i.property.1
  · rw [Finset.sup_image]
    rfl

end ConvexComparison

end IndexTheory.DeRham
