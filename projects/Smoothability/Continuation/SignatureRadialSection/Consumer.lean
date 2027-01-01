import Continuation.SignatureRadialSection.All
/-! Original spatial transport: inverse laws, reversed rays and the zero-dimensional case. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open Exponential Variation
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

example (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p) (u : TangentSpace I p) (w : TangentSpace I y) :
    radialTransportInverseAt g p y hy (radialTransportLinearMapAt g p y u) = u ∧
      radialTransportLinearMapAt g p y (radialTransportInverseAt g p y hy w) = w :=
  ⟨radialTransportInverseAt_left_inverse g p y hy u,
    radialTransportInverseAt_right_inverse g p y hy w⟩

example (g : SmoothRiemannianMetric I M) (p : M) (v η : TangentSpace I p)
    (hv : @norm E _ v < radialRadius g p)
    (hcv : @norm E _ ((-(1 / 2 : ℝ)) • v) < radialRadius g p) :
    radialParallelTransportSection g p hcv η 1 =
      radialParallelTransportSection g p hv η (-(1 / 2 : ℝ)) := by
  have h := radialParallelTransportSection_rescale g p hv η
      (hc := show -(1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (t := 1) ⟨by norm_num, le_rfl⟩
  have htime : (-(1 / 2 : ℝ)) • (1 : ℝ) = -(1 / 2 : ℝ) := by simp
  rw [htime] at h
  exact h

example (g : SmoothRiemannianMetric I M) (p : M) (η X : TangentSpace I p)
    (hη : MDiffAt (T% (radialTransportSection g p η)) p) :
    radialTransportSection g p η p = η ∧
      LeviCivita g (radialTransportSection g p η) p X = 0 :=
  ⟨radialTransportSection_center g p η, radialTransportSection_nabla_center_zero g p η X hη⟩

example (g : SmoothRiemannianMetric I M) (p y : M) (η : TangentSpace I p)
    (hy : y ∉ radialTransportSectionDomain g p) : radialTransportSection g p η y = 0 := by
  classical
  have hnot : ¬(y ∈ (NormalCoordinates.normalChartAt g p).source ∧
      ‖NormalCoordinates.normalChartAt g p y‖ < radialRadius g p) := hy
  simp only [radialTransportSection, dite_eq_right hnot]
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p : Fin 0 → ℝ) (η : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p) :
    radialTransportSection g p η p = η ∧ p ∈ radialTransportSectionDomain g p :=
  ⟨radialTransportSection_center g p η, mem_radialTransportSectionDomain_self g p⟩
