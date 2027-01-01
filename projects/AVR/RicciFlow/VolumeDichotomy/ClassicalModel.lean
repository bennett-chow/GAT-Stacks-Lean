/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Geometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Parabolic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Solution

/-! # Closed-source blow-up data and finite slabs

This is a partial boundary for `VolumeDichotomy02.tex`, lines 45–54. The source
flow, curvature divergence, scales, source times and finite-slab restrictions are
actual pinned-library objects. These structures DO NOT yet define a classical
singularity model: no common canonical-limit convergence witness is asserted.
In particular, their existence is not a replacement for that geometric hypothesis.
-/

noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]

/-- Squared full Riemann curvature norm in the actual source metric. Squaring
avoids choosing a square-root convention for the blow-up condition. -/
def sourceRmNormSq {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (t : ℝ) (x : N) : ℝ :=
  Tensor0SBundle.normSq0S (I := 𝓘(ℝ, E)) (S.family.metric t) x 4
    (S.base.rm04 t x)

/-- A single closed four-dimensional source with finite-time blow-up data.
This contains no curvature bound, Type I condition, curvature-scale equality,
or positive future-time window. It is NOT a convergence assertion. -/
structure ClosedBlowupSource where
  dimension : Module.finrank ℝ E = 4
  closed : IsCompact (Set.univ : Set N)
  T : ℝ
  T_pos : 0 < T
  flow : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (RealTimeInterval.closedOpen 0 T T_pos)
  isSolution : IsSolutionOn flow
  time : ℕ → ℝ
  time_mem : ∀ i, time i ∈ Set.Ico 0 T
  time_mono : Monotone time
  time_limit : Tendsto time atTop (𝓝 T)
  scale : ℕ → ℝ
  scale_pos : ∀ i, 0 < scale i
  scale_limit : Tendsto scale atTop atTop
  point : ℕ → N
  curvature_blowup : Tendsto (fun i => sourceRmNormSq flow (time i) (point i)) atTop atTop

/-- Nondegenerate closed slabs exhausting the ancient portion through zero. -/
def classicalSlab (n : ℕ) : RealTimeInterval :=
  RealTimeInterval.closed (-((n : ℝ) + 1)) 0 (by have h := Nat.cast_nonneg (α := ℝ) n; linarith)

@[simp] theorem classicalSlab_carrier (n : ℕ) :
    (classicalSlab n).carrier = Set.Icc (-((n : ℝ) + 1)) 0 := rfl

@[simp] theorem classicalSlab_regular (n : ℕ) :
    (classicalSlab n).regular = Set.Ioo (-((n : ℝ) + 1)) 0 := rfl

/-- An explicitly chosen source tail admitting one finite slab. -/
structure BlowupSlabTail (B : ClosedBlowupSource (E := E) (N := N)) (n : ℕ) where
  offset : ℕ
  carrier : ∀ i,
    (classicalSlab n).carrier ⊆
      (parabolicInterval (RealTimeInterval.closedOpen 0 B.T B.T_pos)
        (B.time (offset + i)) (B.scale (offset + i)) (B.time_mem (offset + i))).carrier
  regular : ∀ i,
    (classicalSlab n).regular ⊆
      (parabolicInterval (RealTimeInterval.closedOpen 0 B.T B.T_pos)
        (B.time (offset + i)) (B.scale (offset + i)) (B.time_mem (offset + i))).regular

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Diverging scales and source times approaching the positive singular time
supply every finite ancient slab after discarding a finite source prefix. -/
theorem exists_blowupSlabTail (B : ClosedBlowupSource (E := E) (N := N)) (n : ℕ) :
    Nonempty (BlowupSlabTail B n) := by
  have hp := B.scale_limit.atTop_mul_pos B.T_pos B.time_limit
  have he : ∀ᶠ i in atTop, (n : ℝ) + 1 < B.scale i * B.time i :=
    hp.eventually_gt_atTop _
  obtain ⟨j, hj⟩ := eventually_atTop.1 he
  have hm (i : ℕ) (s : ℝ) (hs : s ∈ (classicalSlab n).carrier) :
      0 < B.time (j + i) + s / B.scale (j + i) ∧
        B.time (j + i) + s / B.scale (j + i) < B.T := by
    have hprod := hj (j + i) (Nat.le_add_right j i)
    have hscale := B.scale_pos (j + i)
    have hlo : -(B.time (j + i)) < s / B.scale (j + i) := by
      apply (lt_div_iff₀ hscale).2
      have hslo : -((n : ℝ) + 1) ≤ s := hs.1
      nlinarith
    have hhi : s / B.scale (j + i) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hs.2 hscale.le
    constructor
    · linarith
    · linarith [(B.time_mem (j + i)).2]
  refine ⟨{ offset := j, carrier := ?_, regular := ?_ }⟩
  · intro i s hs
    exact ⟨(hm i s hs).1.le, (hm i s hs).2⟩
  · intro i s hs
    exact hm i s ⟨hs.1.le, hs.2.le⟩

namespace BlowupSlabTail

/-- The actual parabolically rescaled source flow sequence on this slab. -/
def pointedSeq {B : ClosedBlowupSource (E := E) (N := N)} {n : ℕ}
    (W : BlowupSlabTail B n) : PointedFlowSeq (I := 𝓘(ℝ, E)) :=
  parabolicPointedFlowSeq B.flow B.isSolution
    (fun i => B.time (W.offset + i)) (fun i => B.scale (W.offset + i))
    (fun i => B.scale_pos (W.offset + i)) (fun i => B.time_mem (W.offset + i))
    W.carrier W.regular (fun i => B.point (W.offset + i))

@[simp] theorem pointedSeq_interval {B : ClosedBlowupSource (E := E) (N := N)} {n : ℕ}
    (W : BlowupSlabTail B n) : W.pointedSeq.D = classicalSlab n := rfl

@[simp] theorem pointedSeq_basepoint {B : ClosedBlowupSource (E := E) (N := N)} {n : ℕ}
    (W : BlowupSlabTail B n) (i : ℕ) :
    (W.pointedSeq.term i).basepoint = B.point (W.offset + i) := rfl

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The source-time bounds are visible and use the actual source interval. -/
theorem source_time_mem {B : ClosedBlowupSource (E := E) (N := N)} {n : ℕ}
    (W : BlowupSlabTail B n) (i : ℕ) {s : ℝ} (hs : s ∈ (classicalSlab n).carrier) :
    B.time (W.offset + i) + s / B.scale (W.offset + i) ∈ Set.Ico 0 B.T :=
  W.carrier i hs

end BlowupSlabTail

/-- Named partial contract: one closed source and chosen finite-slab tails.
It deliberately does not assert that their limits are a specified shrinker. -/
structure ClosedBlowupSlabSystem where
  source : ClosedBlowupSource (E := E) (N := N)
  tail : ∀ n : ℕ, BlowupSlabTail source n

/-- A source alone canonically admits a chosen finite-slab system. This still
produces no limit and makes no assertion about a shrinker. -/
def ClosedBlowupSource.slabSystem (B : ClosedBlowupSource (E := E) (N := N)) :
    ClosedBlowupSlabSystem (E := E) (N := N) where
  source := B
  tail n := Classical.choice (exists_blowupSlabTail B n)

end RicciFlow.VolumeDichotomy
