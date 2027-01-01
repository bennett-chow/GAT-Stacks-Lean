/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularTrajectory
import RicciFlow.Analysis.Elliptic.SegmentStep
import RicciFlow.Analysis.Elliptic.RegularClock

/-! # Exact weak nodes from strict positive-time approximations -/

open Real Set Filter

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ}

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [μ.IsOpenPosMeasure] [FiniteDimensional ℝ E] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] {g H : X → ℝ} {h r : ℝ}

/-- At a positive start, approximate in the old class. Weak continuity
and contraction for the new class give existence and uniqueness. -/
theorem HasInteriorSteps.positive (data : C.HasInteriorSteps B b E A τ μ R P m)
    (hr : 0 < r) (lt : r < h) (hb : h < b) (mem : g ∈ P r) :
    ∃! u, SolvesExponentialStep (P h) (m h) μ (h - r) g u := by
  have old := data.model r ⟨hr, lt.trans hb⟩
  have ht := show h ∈ Ioo 0 b from ⟨hr.trans lt, hb⟩
  have new := (data.model _ ht).disks.moments
  have hh := sub_pos.mpr lt
  suffices ∃ u, SolvesExponentialStep (P h) (m h) μ (h - r) g u by
    obtain ⟨u, sol⟩ := this
    have mg := (old.disks.moments.fixed.continuous _ mem).measurable
    exact ⟨u, sol, fun _ other => other.unique sol new.fixed hh mg⟩
  apply new.weak.solve_of_approximation new.fixed hh
  intro ε he
  obtain ⟨a, ⟨smooth, f, cf, rep, strict⟩, _, close⟩ := old.approximate_input mem he
  rw [rep] at smooth
  obtain ⟨u, sol, _⟩ := (data.approximate r h hr lt hb f cf strict smooth).regular_step
    (data.model _ ht) (data.frame _ ht) hh cf
  refine ⟨a, u, ?_, Eventually.of_forall (fun x => (abs_sub_comm _ _).trans_le (close x)), ?_⟩
  · rw [rep]
    exact (cf.comp old.inducing.continuous).measurable
  rwa [rep]

/-- Only membership of the lower affine path is needed to start
at zero. The measure inequalities for the path enter later estimates. -/
theorem HasInteriorSteps.first (data : C.HasInteriorSteps B b E A τ μ R P m)
    (hh : 0 < h) (hb : h < b) (mg : Measurable g)
    (adm : ∀ s ∈ Ioc 0 h, (fun x => g x + s * H x) ∈ P s) :
    ∃! u, SolvesExponentialStep (P h) (m h) μ h g u := by
  have model := data.model h ⟨hh, hb⟩
  have node := model.disks.moments
  let v := fun x => g x + h * H x
  have hv : v ∈ P h := adm h ⟨hh, le_rfl⟩
  have bd := boundedClass_of_meanClass model.admissible
  refine node.weak.solve_of_segment node.fixed hh mg (node.fixed.continuous _ hv).measurable ?_ ?_
  · intro w hw
    obtain ⟨L, hl, size⟩ := bd _ hw
    obtain ⟨K, hk, norm⟩ := bd _ hv
    exact ⟨L + K, add_nonneg hl hk, fun x => (abs_sub _ _).trans (add_le_add (size x) (norm x))⟩
  intro t ht half
  have pos := mul_pos ht hh
  have lt : t * h < h := mul_lt_of_lt_one_left hh (by linarith)
  obtain ⟨u, step, _⟩ := data.positive pos lt hb (adm _ ⟨pos, lt.le⟩)
  refine ⟨u, ?_⟩
  rw [show (1 - t) * h = h - t * h by ring,
    show (fun x => (1 - t) * g x + t * v x) = (fun x => g x + t * h * H x) by
      funext x; unfold v; ring]
  exact step

end MeasureTheory.RegularMassChart
