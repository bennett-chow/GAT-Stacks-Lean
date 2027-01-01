/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Fold

/-! # Compact stability of finite multiplication relations

For a fixed finite multiplication table and a compact metric target with
continuous multiplication, sufficiently small defects imply proximity to an
exact solution. This qualitative assertion makes no claim of a linear modulus
of stability. It is useful when all smallness constants are existential.
-/

noncomputable section
open Set Metric

namespace FiniteMap
variable {ι K : Type*} [Fintype ι] [MetricSpace K] [Mul K]

/-- The largest multiplication defect, represented by the finite product norm. -/
def multiplicativeDefect (m : ι → ι → ι) (f : ι → K) : ℝ :=
  ‖fun p : ι × ι => dist (f (m p.1 p.2)) (f p.1 * f p.2)‖

theorem multiplicativeDefect_nonneg (m : ι → ι → ι) (f : ι → K) :
    0 ≤ multiplicativeDefect m f := norm_nonneg _

/-- Zero defect means that every multiplication relation is exact. -/
theorem multiplicativeDefect_eq_zero_iff (m : ι → ι → ι) (f : ι → K) :
    multiplicativeDefect m f = 0 ↔ ∀ a b, f (m a b) = f a * f b := by
  rw [multiplicativeDefect, norm_eq_zero]
  constructor
  · intro h a b
    exact dist_eq_zero.mp (congrFun h (a, b))
  · intro h
    funext p
    exact dist_eq_zero.mpr (h p.1 p.2)

/-- A strict common bound on the relations bounds the maximum defect. -/
theorem multiplicativeDefect_lt_iff (m : ι → ι → ι) (f : ι → K)
    {ε : ℝ} (hε : 0 < ε) :
    multiplicativeDefect m f < ε ↔ ∀ a b, dist (f (m a b)) (f a * f b) < ε := by
  rw [multiplicativeDefect, pi_norm_lt_iff hε]
  simp only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Prod.forall]

/-- The maximum defect depends continuously on the finitely many values. -/
theorem continuous_multiplicativeDefect [ContinuousMul K] (m : ι → ι → ι) :
    Continuous (multiplicativeDefect (K := K) m) := by
  apply Continuous.norm
  exact continuous_pi fun p => (continuous_apply (m p.1 p.2)).dist
    ((continuous_apply p.1).mul (continuous_apply p.2))

omit [Fintype ι] in
/-- Compactness gives qualitative stability of all relations of a finite table. -/
theorem exists_near_multiplicative [Finite ι] [ContinuousMul K] [CompactSpace K]
    (m : ι → ι → ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ f : ι → K,
      (∀ a b, dist (f (m a b)) (f a * f b) < ε) →
      ∃ j : ι → K, (∀ a b, j (m a b) = j a * j b) ∧ ∀ a, dist (f a) (j a) < δ := by
  let := Fintype.ofFinite ι
  let U : Set (ι → K) := ⋃ j ∈ {j : ι → K | ∀ a b, j (m a b) = j a * j b}, ball j δ
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  obtain ⟨ε, hε, hlower⟩ := hU.isClosed_compl.isCompact.exists_forall_le'
    (continuous_multiplicativeDefect m).continuousOn (a := (0 : ℝ)) (by
      intro f hf
      apply lt_of_le_of_ne (multiplicativeDefect_nonneg m f)
      intro heq
      apply hf
      exact mem_iUnion₂.mpr ⟨f, (multiplicativeDefect_eq_zero_iff m f).mp heq.symm,
        mem_ball_self hδ⟩)
  refine ⟨ε, hε, fun f hf => ?_⟩
  have hfin : f ∈ U := by
    by_contra hnot
    exact (not_le_of_gt ((multiplicativeDefect_lt_iff m f hε).mpr hf)) (hlower f hnot)
  obtain ⟨j, hj, hfj⟩ := mem_iUnion₂.mp hfin
  refine ⟨j, hj, fun a => ?_⟩
  exact (dist_le_pi_dist f j a).trans_lt hfj

omit [Fintype ι] in
/-- A single stability threshold works for every multiplication table on a
fixed finite set. No group-structure classification is needed. -/
theorem exists_uniform_near_multiplicative [Finite ι] [ContinuousMul K] [CompactSpace K]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (m : ι → ι → ι) (f : ι → K),
      (∀ a b, dist (f (m a b)) (f a * f b) < ε) →
      ∃ j : ι → K, (∀ a b, j (m a b) = j a * j b) ∧ ∀ a, dist (f a) (j a) < δ := by
  classical
  let := Fintype.ofFinite ι
  let : Nonempty (ι → ι → ι) := ⟨fun a _ => a⟩
  choose ε hε hspec using fun m : ι → ι → ι => exists_near_multiplicative (K := K) m hδ
  refine ⟨Finset.univ.inf' Finset.univ_nonempty ε, ?_, fun m f hf => ?_⟩
  · exact (Finset.lt_inf'_iff _).mpr fun m _ => hε m
  · apply hspec m f
    intro a b
    exact (hf a b).trans_le (Finset.inf'_le ε (Finset.mem_univ m))

end FiniteMap

namespace MonoidHom
universe u
variable (K : Type*) [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]

/-- Finite-group almost homomorphisms into a compact metric group are uniformly
close to actual homomorphisms when their group orders have a fixed bound.
The threshold is chosen before the group, its multiplication and the map. -/
theorem exists_uniform_near_hom (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ N →
      ∀ f : G → K, (∀ a b, dist (f (a * b)) (f a * f b) < ε) →
      ∃ j : G →* K, ∀ a, dist (f a) (j a) < δ := by
  classical
  obtain ⟨ε, hε, hspec⟩ :=
    FiniteMap.exists_uniform_near_multiplicative (ι := Fin N) (K := K) hδ
  refine ⟨ε, hε, fun G _ _ hcard f hf => ?_⟩
  let := Fintype.ofFinite G
  obtain ⟨e⟩ : Nonempty (G ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Nat.card_eq_fintype_card,
      Fintype.card_fin] using hcard)
  let r : Fin N → G := Function.invFun e
  have hre : ∀ a : G, r (e a) = a := Function.leftInverse_invFun e.injective
  let m : Fin N → Fin N → Fin N := fun a b => e (r a * r b)
  obtain ⟨j, hj, hnear⟩ := hspec m (f ∘ r) (fun a b => by
    simpa only [Function.comp_apply, m, hre] using hf (r a) (r b))
  have hmul : ∀ a b : G, j (e (a * b)) = j (e a) * j (e b) := by
    intro a b
    simpa only [m, hre] using hj (e a) (e b)
  let φ : G →* K :=
    { toFun := fun a => j (e a)
      map_one' := by
        apply mul_left_cancel (a := j (e 1))
        calc
          j (e 1) * j (e 1) = j (e ((1 : G) * 1)) := (hmul 1 1).symm
          _ = j (e 1) * 1 := by rw [one_mul, mul_one]
      map_mul' := hmul }
  refine ⟨φ, fun a => ?_⟩
  change dist (f a) (j (e a)) < δ
  simpa only [Function.comp_apply, hre] using hnear (e a)

/-- A separated approximate representation is close to an injective genuine
representation. The threshold depends only on the order bound, target group,
desired accuracy and separation, all chosen before the finite source group. -/
theorem exists_uniform_near_injective_hom (N : ℕ) {δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) :
    ∃ ε > 0, ∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ N →
      ∀ f : G → K, (∀ a b, a ≠ b → σ ≤ dist (f a) (f b)) →
      (∀ a b, dist (f (a * b)) (f a * f b) < ε) →
      ∃ j : G →* K, Function.Injective j ∧ ∀ a, dist (f a) (j a) < δ := by
  obtain ⟨ε, hε, hspec⟩ := exists_uniform_near_hom K N
    (lt_min hδ (div_pos hσ (by norm_num : (0 : ℝ) < 3)))
  refine ⟨ε, hε, fun G _ _ hcard f hsep hdef => ?_⟩
  obtain ⟨j, hj⟩ := hspec G hcard f hdef
  refine ⟨j, ?_, fun a => (hj a).trans_le (min_le_left _ _)⟩
  intro a b hab
  by_contra hne
  have ha := (hj a).trans_le (min_le_right _ _)
  have hb := (hj b).trans_le (min_le_right _ _)
  have ht := dist_triangle (f a) (j a) (f b)
  rw [hab, dist_comm (j b) (f b)] at ht
  rw [hab] at ha
  have hs := hsep a b hne
  linarith

end MonoidHom
