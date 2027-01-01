/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentFrameConnectionSmooth

/-! # The original metric frame change and its connection gauge equation -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Matrix

namespace Smoothability.TangentSpinLift.SmoothFrameLiftCover

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Every original tangent vector expands in the actual original frame using
its original metric coordinates. No identification of model norms is used. -/
theorem frameColumn_expansion (a x : M) (hx : x ∈ c.cover a) (v : TangentSpace I x) :
    v = ∑ i : Fin 4, s.metric.inner x (c.frameColumn a i x) v • c.frameColumn a i x := by
  let e := s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x
    (c.localSection_proj a ⟨x, hx⟩)
  have hc (i : Fin 4) : c.frameColumn a i x = e (Pi.single i 1) :=
    c.frameColumn_on a i x hx
  have h := congrArg e.toLinearEquiv (pi_eq_sum_univ' (e.symm v))
  have he : v = ∑ i : Fin 4, e.symm v i • e (Pi.single i 1) := by
    simp only [map_sum, map_smul] at h
    change e (e.symm v) = ∑ i : Fin 4, e.symm v i • e (Pi.single i 1) at h
    simpa only [e.apply_symm_apply] using h
  apply he.trans
  apply Finset.sum_congr rfl
  intro i _
  rw [bilin_positiveCliffordFrame_inverse_coordinate
    (s.metric.inner x).toBilinForm (s.metric.symm x) e v i, ← hc i]
  rfl

/-- The coordinate change from frame a to frame b, computed with the original metric. -/
@[expose] def frameChangeMatrix (a b x : M) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => s.metric.inner x (c.frameColumn b i x) (c.frameColumn a j x)

/-- The differentiated original cross-frame metric pairing obeys the actual
connection gauge equation, entry by entry, in every original tangent direction. -/
theorem frameConnectionMatrix_gauge (a b x : M)
    (ha : x ∈ c.cover a) (hb : x ∈ c.cover b) (v : TangentSpace I x) (i j : Fin 4) :
    mvfderiv I (fun y => c.frameChangeMatrix a b y i j) x v +
        (c.frameConnectionMatrix b x v * c.frameChangeMatrix a b x) i j =
      (c.frameChangeMatrix a b x * c.frameConnectionMatrix a x v) i j := by
  have hi := ((c.contMDiffOn_frameColumn b i).contMDiffAt
    ((c.cover b).isOpen.mem_nhds hb)).mdifferentiableAt (by simp)
  have hj := ((c.contMDiffOn_frameColumn a j).contMDiffAt
    ((c.cover a).isOpen.mem_nhds ha)).mdifferentiableAt (by simp)
  have hfirst : s.metric.inner x
      (s.tangentMetricConnection (c.frameColumn b i) x v) (c.frameColumn a j x) =
        -(c.frameConnectionMatrix b x v * c.frameChangeMatrix a b x) i j := by
    have h := congrArg (fun w : TangentSpace I x => s.metric.inner x w (c.frameColumn a j x))
      (c.frameColumn_expansion b x hb (s.tangentMetricConnection (c.frameColumn b i) x v))
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul] at h
    apply h.trans
    change ∑ k, c.frameConnectionMatrix b x v k i * c.frameChangeMatrix a b x k j = _
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hs := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i k)
      (c.frameConnectionMatrix_transpose b x hb v)
    change c.frameConnectionMatrix b x v k i = -c.frameConnectionMatrix b x v i k at hs
    rw [hs, neg_mul]
  have hsecond : s.metric.inner x (c.frameColumn b i x)
      (s.tangentMetricConnection (c.frameColumn a j) x v) =
        (c.frameChangeMatrix a b x * c.frameConnectionMatrix a x v) i j := by
    have h := congrArg (s.metric.inner x (c.frameColumn b i x))
      (c.frameColumn_expansion a x ha (s.tangentMetricConnection (c.frameColumn a j) x v))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    apply h.trans
    change ∑ k, c.frameConnectionMatrix a x v k j * c.frameChangeMatrix a b x i k = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  have h := s.tangentMetricConnection_metric x (c.frameColumn b i) (c.frameColumn a j) hi hj v
  rw [hfirst, hsecond] at h
  change mvfderiv I (fun y => c.frameChangeMatrix a b y i j) x v = _ at h
  linarith

end Smoothability.TangentSpinLift.SmoothFrameLiftCover
