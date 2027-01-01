/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonCanonicalFlow

/-! # The moving chart and its inverse on one fixed time collar

The coordinate changes preserve the physical clock. Their open model domains,
actual inverse identities and joint smoothness use one LocalGradientPatch.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.LocalSoliton
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

namespace LocalGradientPatch
variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {p : M}
  (P : LocalGradientPatch g f p)

def movingCoordinates (q : ℝ × M) : ℝ × M := (q.1, P.flow q.1 q.2)

def fixedCoordinates (q : ℝ × M) : ℝ × M := (q.1, (P.flow q.1).symm q.2)

@[simp] theorem fixed_movingCoordinates (q : ℝ × M) :
    P.fixedCoordinates (P.movingCoordinates q) = q := by
  apply Prod.ext
  · rfl
  · exact (P.flow q.1).symm_apply_apply q.2

@[simp] theorem moving_fixedCoordinates (q : ℝ × M) :
    P.movingCoordinates (P.fixedCoordinates q) = q := by
  apply Prod.ext
  · rfl
  · exact (P.flow q.1).apply_symm_apply q.2

theorem movingCoordinates_joint {t : ℝ} (ht : t < 0) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ P.movingCoordinates (t, x) :=
  contMDiffAt_fst.prodMk (P.flow_joint ht x)

theorem fixedCoordinates_joint {t : ℝ} (ht : t < 0) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ P.fixedCoordinates (t, x) :=
  contMDiffAt_fst.prodMk (P.inverse_joint ht x)

/-- One fixed product neighborhood of the original model basepoint and time -1. -/
def collarSource : Set (ℝ × M) := Metric.ball (-1 : ℝ) P.δ ×ˢ (P.U : Set M)

/-- Its actual moving image, expressed using the inverse of the same flow. -/
def collarTarget : Set (ℝ × M) :=
  {q | q.1 ∈ Metric.ball (-1 : ℝ) P.δ ∧ (P.flow q.1).symm q.2 ∈ P.U}

theorem collarSource_isOpen : IsOpen P.collarSource := Metric.isOpen_ball.prod P.U.isOpen

theorem collarTarget_isOpen : IsOpen P.collarTarget := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have ht := (Metric.isOpen_ball.preimage continuous_fst).mem_nhds hq.1
  have hs := (P.inverse_joint (P.time_negative q.1 hq.1) q.2).continuousAt.preimage_mem_nhds
    (P.U.isOpen.mem_nhds hq.2)
  exact inter_mem ht hs

theorem mem_collarTarget_movingCoordinates (q : ℝ × M) :
    P.movingCoordinates q ∈ P.collarTarget ↔ q ∈ P.collarSource := by
  change (q.1 ∈ Metric.ball (-1 : ℝ) P.δ ∧
    (P.flow q.1).symm (P.flow q.1 q.2) ∈ P.U) ↔
      q.1 ∈ Metric.ball (-1 : ℝ) P.δ ∧ q.2 ∈ P.U
  rw [(P.flow q.1).symm_apply_apply]

/-- The actual model coordinate equivalence on the same open time collar. -/
def movingCollarHomeomorph : P.collarSource ≃ₜ P.collarTarget where
  toFun q := ⟨P.movingCoordinates q, (P.mem_collarTarget_movingCoordinates q).mpr q.property⟩
  invFun q := ⟨P.fixedCoordinates q, q.property.1, q.property.2⟩
  left_inv q := Subtype.ext (P.fixed_movingCoordinates q)
  right_inv q := Subtype.ext (P.moving_fixedCoordinates q)
  continuous_toFun := by
    have h : Continuous (fun q : P.collarSource => P.movingCoordinates q.val) := by
      apply continuous_iff_continuousAt.mpr
      intro q
      exact ContinuousAt.comp (x := q) (f := (Subtype.val : P.collarSource → ℝ × M))
        (g := P.movingCoordinates)
        (P.movingCoordinates_joint (P.time_negative q.val.1 q.property.1)
          q.val.2).continuousAt continuous_subtype_val.continuousAt
    exact h.subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun q : P.collarTarget => P.fixedCoordinates q.val) := by
      apply continuous_iff_continuousAt.mpr
      intro q
      exact ContinuousAt.comp (x := q) (f := (Subtype.val : P.collarTarget → ℝ × M))
        (g := P.fixedCoordinates)
        (P.fixedCoordinates_joint (P.time_negative q.val.1 q.property.1)
          q.val.2).continuousAt continuous_subtype_val.continuousAt
    exact h.subtype_mk _

end LocalGradientPatch
end RicciFlow.VolumeDichotomy.LocalSoliton
