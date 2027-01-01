import Continuation.SignatureNormalChart.All

/-! The original chosen normal chart inverts actual radial geodesics on the retained radius. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open Exponential NormalCoordinates Variation
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

example (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (hv : @norm E _ v < radialRadius g p) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
    normalChartAt g p (expMap g p (s • v)) = (s • v : E) := by
  have hnorm := norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv hs
  have htarget := ball_subset_normalChartAt_target g p hnorm
  have hsymm := normalChartAt_symm_apply g p htarget
  rw [← hsymm]
  exact normalChartAt_right_inv g p htarget

example (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (hv : @norm E _ v < radialRadius g p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun s : ℝ => expMap g p (s • v)) (Icc (-1 : ℝ) 2) ∧
      mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => expMap g p (s • v)) 0 (1 : ℝ) = v :=
  ⟨(radialCurve_contMDiffOn_two g p v).mono
    (fun _ hs => norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv hs),
    radialCurve_velocity g p v⟩

end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p : Fin 0 → ℝ) :
    0 < radialRadius g p ∧ normalChartAt g p p = (0 : Fin 0 → ℝ) :=
  ⟨radialRadius_pos g p, normalChartAt_centre g p⟩
