/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Topology.Homology.ManifoldHomologyVanishing
import Mathlib.Topology.Homotopy.Lifting

/-!
# Local fillings of a two-cycle

We compare lifts across a row of squares and prove a gluing criterion for abelian groups.
It assumes detection by local restrictions and the comparison with small
chains. We then compute an explicit filling for caps with one-cocycles
on a simply connected space. The final theorem uses the separate cap-product proof of the
vanishing of singular homology in degree two.
-/

open Set Topology
open scoped Manifold
open DifferentialGeometry.Topology

noncomputable section

namespace RicciFlow.Poincare.CycleFilling

variable {M C D : Type*} [TopologicalSpace M] [AddCommGroup C] [AddCommGroup D]

/-- Think of C and D as three-chains and two-chains. The subgroup B consists
of boundaries of four-chains. A chain in off K misses K. -/
structure Data (M C D : Type*) [TopologicalSpace M] [AddCommGroup C] [AddCommGroup D] where
  boundary : C →+ D
  B : AddSubgroup C
  off : Set M → AddSubgroup C
  away : Set M → AddSubgroup D
  z : D
  boundary_boundary : ∀ b ∈ B, boundary b = 0
  preserves : ∀ K, ∀ a ∈ off K, boundary a ∈ away K
  shrinks : Antitone off
  union_away : ∀ A K, away (A ∪ K) = away A ⊓ away K
  all : away univ = ⊥
  detect : ∀ K, IsCompact K → ∀ a, boundary a ∈ away K →
    (∀ x ∈ K, a ∈ B ⊔ off {x}) → a ∈ B ⊔ off K
  small : ∀ A K, IsCompact A → IsCompact K → ∀ a,
    boundary a ∈ away A ⊔ away K → a ∈ B ⊔ off (A ∩ K) → a ∈ B ⊔ (off A ⊔ off K)

variable (d : Data M C D)

/-- The chain a fills z over K and has the chosen class r at each point. -/
def Matches (r : M → C) (K : Set M) (a : C) : Prop :=
  d.boundary a - d.z ∈ d.away K ∧ ∀ x ∈ K, a - r x ∈ d.B ⊔ d.off {x}

/-- Start in the left fiber of row j. Walk along n horizontal edges. -/
def across {E : ℕ → ℕ → Type*}
    (step : ∀ i j, E i j → E (i + 1) j) (j : ℕ) (seed : E 0 j) :
    (n : ℕ) → E n j
  | 0 => seed
  | i + 1 => step i j (across step j seed i)

-- BEGIN READER strip
/-- Moving the vertical step across a row of commuting squares preserves the result. -/
theorem strip {E : ℕ → ℕ → Type*}
    (step : ∀ i j, E i j → E (i + 1) j) (up : ∀ i j, E i j → E i (j + 1))
    (row n : ℕ) (cell : ∀ i < n, ∀ x : E i row,
      up (i + 1) row (step i row x) = step i (row + 1) (up i row x))
    (seed : E 0 row) :
    up n row (across step row seed n) = across step (row + 1) (up 0 row seed) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [across, across, cell i (by omega), ih (fun j hj => cell j (by omega))]
-- END READER strip

-- BEGIN READER change_filling
theorem change_filling {r : M → C} {A : Set M} {a c : C}
    (ha : Matches d r A a) (hc : a - c ∈ d.B ⊔ d.off A) : Matches d r A c := by
  have hdiff : d.boundary (a - c) ∈ d.away A := by
    obtain ⟨b, hb, w, hw, he⟩ := AddSubgroup.mem_sup.mp hc
    rw [← he, map_add, d.boundary_boundary _ hb, zero_add]
    exact d.preserves _ _ hw
  constructor
  · rw [map_sub] at hdiff
    have h := (d.away A).sub_mem ha.1 hdiff
    rwa [sub_sub_sub_cancel_left] at h
  · intro x hx
    have hle : d.B ⊔ d.off A ≤ d.B ⊔ d.off {x} :=
      sup_le_sup_left (d.shrinks (singleton_subset_iff.mpr hx)) _
    have h := (d.B ⊔ d.off {x}).sub_mem (ha.2 x hx) (hle hc)
    rwa [sub_sub_sub_cancel_left] at h
-- END READER change_filling

-- BEGIN READER glue
theorem glue [T2Space M] {r : M → C} {A K : Set M} (hA : IsCompact A)
    (hK : IsCompact K) {a b : C} (ha : Matches d r A a) (hb : Matches d r K b) :
    ∃ c, Matches d r (A ∪ K) c := by
  have hdiff : d.boundary (a - b) ∈ d.away A ⊔ d.away K := by
    rw [map_sub, ← sub_sub_sub_cancel_right _ _ d.z]
    exact (d.away A ⊔ d.away K).sub_mem
      ((show d.away A ≤ d.away A ⊔ d.away K from le_sup_left) ha.1)
      ((show d.away K ≤ d.away A ⊔ d.away K from le_sup_right) hb.1)
  have hleft : d.away A ≤ d.away (A ∩ K) := by
    have h := d.union_away A (A ∩ K)
    rw [union_eq_left.mpr inter_subset_left] at h
    exact le_inf_iff.mp (le_of_eq h) |>.2
  have hright : d.away K ≤ d.away (A ∩ K) := by
    have h := d.union_away K (A ∩ K)
    rw [inter_comm, union_eq_left.mpr inter_subset_left] at h
    rw [inter_comm]
    exact le_inf_iff.mp (le_of_eq h) |>.2
  have hzero := d.detect (A ∩ K) (hA.inter hK) (a - b)
    ((sup_le hleft hright) hdiff) (by
      intro x hx
      have h := (d.B ⊔ d.off {x}).sub_mem (ha.2 x hx.1) (hb.2 x hx.2)
      rwa [sub_sub_sub_cancel_right] at h)
  obtain ⟨w, hw, e, he, hwe⟩ := AddSubgroup.mem_sup.mp (d.small A K hA hK _ hdiff hzero)
  obtain ⟨u, hu, v, hv, huv⟩ := AddSubgroup.mem_sup.mp he
  let c := b + v
  have hcA : Matches d r A c := by
    apply change_filling d ha
    have eq : a - c = w + u := by
      rw [← huv] at hwe
      dsimp [c]
      rw [← sub_sub, ← hwe, ← add_assoc, add_sub_cancel_right]
    rw [eq]
    exact AddSubgroup.mem_sup.mpr ⟨_, hw, _, hu, rfl⟩
  have hcK : Matches d r K c := by
    apply change_filling d hb
    dsimp [c]
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]
    exact (show d.off K ≤ d.B ⊔ d.off K from le_sup_right) ((d.off K).neg_mem hv)
  refine ⟨c, ?_, ?_⟩
  · rw [d.union_away]
    exact ⟨hcA.1, hcK.1⟩
  · intro x hx
    exact hx.elim (hcA.2 x) (hcK.2 x)
-- END READER glue

-- BEGIN READER assemble
theorem assemble [T2Space M] [CompactSpace M] [Nonempty M] {r : M → C}
    (h : ∀ x, ∃ K ∈ 𝓝 x, IsCompact K ∧ ∃ a, Matches d r K a) :
    ∃ a, d.boundary a = d.z ∧ ∀ x, a - r x ∈ d.B ⊔ d.off {x} := by
  let P (S : Set M) := ∃ K, S ⊆ K ∧ IsCompact K ∧ ∃ a, Matches d r K a
  have hp : P univ := by
    refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
    · obtain ⟨K, _, hK⟩ := h (Classical.arbitrary M)
      exact ⟨K, empty_subset K, hK⟩
    · rintro S T hST ⟨K, hTK, hK⟩
      exact ⟨K, hST.trans hTK, hK⟩
    · rintro S T ⟨A, hSA, hA, a, ha⟩ ⟨K, hTK, hK, b, hb⟩
      exact ⟨A ∪ K, union_subset_union hSA hTK, hA.union hK, glue d hA hK ha hb⟩
    · intro x _
      obtain ⟨K, hKx, hK⟩ := h x
      exact ⟨K, mem_nhdsWithin_of_mem_nhds hKx, K, Subset.rfl, hK⟩
  obtain ⟨K, hK, _, a, ha, hr⟩ := hp
  have heq : K = univ := eq_univ_of_univ_subset hK
  subst K
  rw [d.all, AddSubgroup.mem_bot, sub_eq_zero] at ha
  exact ⟨a, ha, fun x => hr x (mem_univ x)⟩
-- END READER assemble

-- BEGIN READER fill
theorem fill [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] {E : Type*} [TopologicalSpace E] {p : E → M}
    (hp : IsCoveringMap p) (seed : E) (rep : E → C)
    (hloc : ∀ s : C(M, E), p ∘ s = id →
      ∀ x, ∃ K ∈ 𝓝 x, IsCompact K ∧ ∃ a, Matches d (rep ∘ s) K a) :
    ∃ a, d.boundary a = d.z ∧ a - rep seed ∈ d.B ⊔ d.off {p seed} := by
  obtain ⟨s, ⟨hseed, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id M) (p seed) seed rfl
  obtain ⟨a, ha, hr⟩ := assemble d (hloc s hs)
  refine ⟨a, ha, ?_⟩
  simpa only [Function.comp_apply, hseed] using hr (p seed)
-- END READER fill

-- BEGIN READER cap_boundary
/-- Capping a cycle with a coboundary gives an explicit filling with a minus sign. -/
theorem cap_boundary {X : Type*} [TopologicalSpace X]
    (g : integralSingularCochain 0 X) (u : (integralSingularChains X).X 3)
    (hu : (integralSingularChains X).d 3 2 u = 0) :
    (integralSingularChains X).d 3 2 (-(integralSingularCapProduct 0 3 g u)) =
      integralSingularCapProduct 1 2 (integralSingularCoboundary X 0 1 g) u := by
  have h := congrArg (fun f : (integralSingularChains X).X 3 →ₗ[ℤ]
    (integralSingularChains X).X 2 => f u) (integralSingularCapProduct_boundary 0 2 g)
  have he : integralSingularCapProduct 0 2 g ((integralSingularChains X).d 3 2 u) =
      integralSingularCapProduct 1 2 (integralSingularCoboundary X 0 1 g) u +
        (integralSingularChains X).d 3 2 (integralSingularCapProduct 0 3 g u) := by
    rw [pow_zero, one_smul] at h
    exact h
  rw [hu, map_zero] at he
  rw [map_neg]
  exact (eq_neg_iff_add_eq_zero.mpr he.symm).symm
-- END READER cap_boundary

-- BEGIN READER cone_filling
/-- The primitive of a one-cocycle evaluates it on the chosen path to each vertex. -/
theorem cone_filling {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) (φ : integralSingularCochain 1 X) (hφ : integralSingularCoboundary X 1 2 φ = 0)
    (u : (integralSingularChains X).X 3) (hu : (integralSingularChains X).d 3 2 u = 0) :
    (integralSingularChains X).d 3 2
        (-(integralSingularCapProduct 0 3 (φ.comp (integralSingularConeZero x)) u)) =
      integralSingularCapProduct 1 2 φ u := by
  rw [cap_boundary _ u hu, integralSingularCocycle_one_primitive x φ hφ]
-- END READER cone_filling

-- BEGIN READER via_cap
theorem via_cap {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) 1 X] [SimplyConnectedSpace X] (hV : Module.finrank ℝ V = 3)
    (b : integralSingularHomology 2 X) : b = 0 := by
  let _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨a, _, ha⟩ := exists_integralSingularHomology_generator_of_simplyConnected
    (E := V) (M := X)
  have hex : ∃ u : integralSingularHomology 3 X, ∀ x : X,
      Function.Bijective (fun k : ℤ =>
        k • integralAbsoluteToRelative 3 ({x}ᶜ : Set X) u) := by
    rw [← hV]
    exact ⟨a, ha⟩
  obtain ⟨u, hu⟩ := hex
  have hcap := integralSingularCohomologyCapProduct_bijective_of_chartedSpace_of_local_generators
    (E := V) (X := X) 1 2 hV.symm u hu
  obtain ⟨α, hα⟩ := hcap.surjective b
  obtain ⟨β, hβ⟩ := hcap.surjective 0
  have hzero := integralSingularCohomology_one_subsingleton (X := X)
  rw [← hα, ← hβ, hzero.elim α β]
-- END READER via_cap

end RicciFlow.Poincare.CycleFilling
