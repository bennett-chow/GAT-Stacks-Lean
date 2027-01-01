/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-! # Continuity of the literal time-dependent tensor pairing

Polarization of the actual metric norm supplies the continuity needed by
the source-row dual FTC. No bound or differentiability of the tensors is
required beyond their genuine bundle continuity.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual intrinsic pairing of two continuous tensor families is
jointly continuous on their physical time set, including its faces. -/
theorem closedTangent_tensor_inner_continuousOn
    {J : Set ℝ} {s : ℕ} (g : ℝ → SmoothRiemannianMetric I M)
    (A B : (t : ℝ) → (x : M) → Tensor0SSpace s I x)
    (hg : tensor0SFamilyContinuousOnSet 2 J (fun t x => metricTensorField (g t) x))
    (hA : tensor0SFamilyContinuousOnSet s J A)
    (hB : tensor0SFamilyContinuousOnSet s J B) :
    ContinuousOn (fun z : ℝ × M => inner0S (g z.1) z.2 s (A z.1 z.2) (B z.1 z.2))
      (J ×ˢ univ) := by
  have hsum := continuous_normSq0S_family g (fun t x => A t x+B t x) hg (hA.add hB)
  have ha := continuous_normSq0S_family g A hg hA
  have hb := continuous_normSq0S_family g B hg hB
  have hp : Continuous (fun q : {t : ℝ // t ∈ J} × M =>
      inner0S (g q.1.1) q.2 s (A q.1.1 q.2) (B q.1.1 q.2)) := by
    have hpol := ((hsum.sub ha).sub hb).div_const 2
    apply hpol.congr
    intro q
    change (normSq0S (g q.1.1) q.2 s (A q.1.1 q.2+B q.1.1 q.2)-
      normSq0S (g q.1.1) q.2 s (A q.1.1 q.2)-
        normSq0S (g q.1.1) q.2 s (B q.1.1 q.2))/2 = _
    rw [normSq0S_add]
    ring
  rw [continuousOn_iff_continuous_domRestrict]
  let pull : {z : ℝ × M // z ∈ J ×ˢ univ} → {t : ℝ // t ∈ J} × M :=
    fun z => (⟨z.1.1,z.2.1⟩,z.1.2)
  have hpull : Continuous pull :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.2.1)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hp.comp hpull

end RicciFlow.VolumeDichotomy
