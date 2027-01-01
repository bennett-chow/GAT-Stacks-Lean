/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExactGrid
import RicciFlow.Analysis.Elliptic.ShortClassStep

/-! # One family of implicit problems for all the parameters -/

open Real Set

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ}

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SigmaFinite τ]
  {T d : ℝ} {g : X → ℝ → ℝ}

/-- Construct a profile on each node. The offset equations use
the original time, class and measure, including at the zero parameter.
The short regular equations needed for the two-sided estimates follow
from convexity of the moving family. -/
theorem HasInteriorSteps.profiles (data : C.HasInteriorSteps B b E A τ μ R P m)
    (classes : Convex ℝ {p : ℝ × (X → ℝ) | p.1 ∈ Icc 0 T ∧ p.2 ∈ P p.1})
    (flat : ∀ t ∈ Ioc 0 T, (0 : X → ℝ) ∈ P t)
    (initial : ∀ s ∈ Icc (-d) d, Measurable (fun x => g x s) ∧ (fun x => g x s) ∈ P 0)
    (ht : 0 < T) (stop : T < b) {N : ℕ} {t : ℕ → ℝ}
    (zero : t 0 = 0) (last : t N ≤ T) (inc : ∀ j < N, t j < t (j + 1)) :
    ∃ u : ℕ → X → ℝ → ℝ, IsProfileMesh Y n d g (u N) ∧
      ∀ s ∈ Icc (-d) d, IsImplicitGrid μ (fun x => g x s) T P m N t (fun j x => u j x s) ∧
        ∀ v, IsImplicitGrid μ (fun x => g x s) T P m N t v →
          EqOn v (fun j x => u j x s) (Iic N) := by
  have path (s : Icc (-d) d) (a : ℝ) (ha : a ∈ Ioc 0 T) :
      (fun x => g x s + a * (-(g x s) / T)) ∈ P a := by
    have lo := div_nonneg ha.1.le ht.le
    have hi := sub_nonneg.mpr ((div_le_one ht).mpr ha.2)
    have h := (classes (x := (0, fun x => g x s)) (y := (T, 0))
      ⟨⟨le_rfl, ht.le⟩, (initial _ s.property).2⟩
      ⟨⟨ht.le, le_rfl⟩, flat T ⟨ht, le_rfl⟩⟩ hi lo (by ring)).2
    change (1 - a / T) • (fun x => g x s) + (a / T) • (0 : X → ℝ) ∈
      P ((1 - a / T) * 0 + a / T * T) at h
    rw [smul_zero, add_zero, mul_zero, zero_add, div_mul_cancel₀ _ ht.ne'] at h
    convert h using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  choose W hw using fun s : Icc (-d) d => data.grid (initial _ s.property).1 (path s)
    stop zero last inc
  let u (j : ℕ) (x : X) (s : ℝ) := if hs : s ∈ Icc (-d) d then W ⟨s, hs⟩ j x else g x s
  have same (s) (hs : s ∈ Icc (-d) d) : (fun j x => u j x s) = W ⟨s, hs⟩ := by
    funext j x
    exact dite_eq_left hs
  have init : u 0 = g := by
    funext x s
    by_cases hs : s ∈ Icc (-d) d
    · exact (congrFun (congrFun (same s hs) 0) x).trans (congrFun (hw ⟨s, hs⟩).1.init x)
    exact dite_eq_right hs
  refine ⟨u, ⟨u, N, init, rfl, ?_⟩, fun s hs => ?_⟩
  · intro j hj
    have mono := strictMonoOn_Iic_of_lt_succ inc
    have time : t (j + 1) ∈ Ioc 0 T :=
      ⟨zero ▸ mono (Nat.zero_le N) hj (Nat.succ_pos _),
        (mono.monotoneOn hj (mem_Iic.mpr le_rfl) hj).trans last⟩
    have model := data.model _ ⟨time.1, time.2.trans_lt stop⟩
    have mom := model.disks.moments
    refine ⟨C.atTime B (t (j + 1)), _, _, _, τ, μ, t (j + 1) - t j, inferInstance,
      inferInstance, sub_pos.mpr (inc _ hj), mom.fixed, boundedClass_of_meanClass model.admissible,
      mom.volumes, fun s hs => ?_⟩
    have grid : IsImplicitGrid μ (fun x => g x s) T P m N t (fun j x => u j x s) := by
      rw [same s hs]
      exact (hw ⟨s, hs⟩).1
    have old : Measurable (fun x => u j x s) ∧ (fun x => u j x s) ∈ P (t j) := by
      cases j with
      | zero => rw [zero, init]; exact initial _ hs
      | succ k =>
        have r := grid.time (Nat.lt_of_succ_lt hj)
        have mem := (grid.solve k (Nat.lt_of_succ_lt hj)).1
        have fixed := (data.model _ ⟨r.1, r.2.trans_lt stop⟩).disks.moments.fixed
        exact ⟨(fixed.continuous _ mem).measurable, mem⟩
    have pos := zero ▸ mono.monotoneOn (Nat.zero_le N) hj.le (Nat.zero_le j)
    exact ⟨old.1, grid.solve j hj, data.short classes pos (inc _ hj) time.2 stop old.2
      (flat _ time)⟩
  rw [same s hs]
  exact hw ⟨s, hs⟩

end MeasureTheory.RegularMassChart
