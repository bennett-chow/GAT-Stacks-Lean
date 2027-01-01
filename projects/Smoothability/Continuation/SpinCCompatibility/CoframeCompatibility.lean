import Continuation.SpinCCompatibility.SmoothCocycle
import Continuation.SpinCCompatibility.Donor.MetricCoframe4

/-! # Actual metric coframes for the constructed genuine SpinC cocycle -/

noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility

local notation "Q" => TauCeti.realCliffordForm 4 0
local notation "V" => EuclideanSpace ℝ (Fin 4)

/-- The Euclidean norm is exactly the original positive quadratic form. -/
theorem coordinate_norm_sq (v : Fin 4 → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = Q v := by
  have h := negativeCoordinateIsometry.map_app v
  change negativeMetricQuadraticForm V (WithLp.toLp 2 v) = -Q v at h
  rw [negativeMetricQuadraticForm_apply] at h
  exact neg_injective h

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The inverse original quadratic frame, as an orthonormal coframe for the same metric. -/
def metricCoframeOn (a x : M) (hx : x ∈ c.cover a) : MetricTangentCoframe s.metric x := by
  letI : ∀ y : M, NormedAddCommGroup (TangentSpace I y) :=
    metricTangentNormedAddCommGroup s.metric
  letI : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    metricTangentInnerProductSpace s.metric
  let e := s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x (c.localSection_proj a ⟨x, hx⟩)
  let L := e.toLinearEquiv.symm.trans (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
  exact {
    toLinearEquiv := L
    norm_map' := fun v => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖WithLp.toLp 2 (e.symm v)‖ ^ 2 = ‖v‖ ^ 2
      rw [coordinate_norm_sq, ← real_inner_self_eq_norm_sq]
      exact e.symm.map_app v }

/-- A total actual coframe; outside a chart use the existing section based at the point. -/
def metricCoframe (a x : M) : MetricTangentCoframe s.metric x := by
  classical
  exact if hx : x ∈ c.cover a then metricCoframeOn c a x hx
    else metricCoframeOn c x x (c.mem_cover x)

theorem metricCoframe_on (a x : M) (hx : x ∈ c.cover a) :
    metricCoframe c a x = metricCoframeOn c a x hx := by
  simp only [metricCoframe, dite_eq_left hx]

/-- On its genuine domain, the coframe recovers the original quadratic frame coordinates. -/
theorem metricCoframe_apply (a x : M) (hx : x ∈ c.cover a) (v : TangentSpace I x) :
    metricCoframe c a x v = WithLp.toLp 2
      ((s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x
        (c.localSection_proj a ⟨x, hx⟩)).symm v) := by
  rw [metricCoframe_on c a x hx]
  rfl

/-- The original actual frame columns are precisely the coframe's orthonormal basis. -/
theorem metricCoframe_symm_single (a x : M) (hx : x ∈ c.cover a) (i : Fin 4) :
    ((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm
      (EuclideanSpace.single i 1) = c.frameColumn a i x := by
  rw [metricCoframe_on c a x hx, c.frameColumn_on a i x hx]
  change (s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x _)
    (WithLp.ofLp (EuclideanSpace.single i 1)) = _
  congr 1

private theorem projectedFrame_right (p : s.TotalSpace) (r : spinGroup Q)
    (x : M) (hp : p.proj = x) (v : Fin 4 → ℝ) :
    s.projectedFrameAt (s.rightTranslation r p) x hp v =
      s.projectedFrameAt p x hp (r • v) := by
  subst x
  exact s.frameProjection_rightTranslation p r v

/-- The cocycle's genuine tangent representation is the transition of these actual coframes. -/
theorem spinCCocycle_matchesCoframes :
    let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) :=
      metricTangentNormedAddCommGroup s.metric
    let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) :=
      metricTangentInnerProductSpace s.metric
    (spinCCocycle c).MatchesCoframes (metricCoframe c) := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) :=
    metricTangentNormedAddCommGroup s.metric
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) :=
    metricTangentInnerProductSpace s.metric
  change (spinCCocycle c).MatchesCoframes (metricCoframe c)
  intro a b x hx
  apply LinearIsometryEquiv.ext
  intro w
  change Spin4.spinCTangentIsometry (spinToSpinC (frameSpinTransitionTotal c a b x)) w = _
  rw [frameSpinTransitionTotal_on c a b x hx, metricCoframe_on c a x hx.1,
    metricCoframe_on c b x hx.2]
  let r := c.frameSpinTransition a b ⟨x, hx⟩
  let ea := s.projectedFrameAt (c.localSection a ⟨x, hx.1⟩) x (c.localSection_proj a _)
  let eb := s.projectedFrameAt (c.localSection b ⟨x, hx.2⟩) x (c.localSection_proj b _)
  have hframe (v : Fin 4 → ℝ) : ea v = eb (r • v) := by
    have h := projectedFrame_right (c.localSection b ⟨x, hx.2⟩) r x
      (c.localSection_proj b _) v
    simpa only [r, c.frameSpinTransition_action a b ⟨x, hx⟩] using h
  change Spin4.spinCTangentIsometry (spinToSpinC r) (WithLp.toLp 2 (WithLp.ofLp w)) =
    WithLp.toLp 2 (eb.symm (ea (WithLp.ofLp w)))
  rw [spinToSpinC_tangent, hframe, eb.symm_apply_apply]

end Smoothability.SpinSpinCCompatibility
