import Continuation.SignatureNormalDensity.Pullback
import Continuation.SignatureAlternatingHessian.Neighborhood

/-! The original weighted leading radial coefficient and its common smooth neighborhood. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- The leading radial section, with its canonical normal-Jacobian weight. -/
def radialHeatLeadingSection (g : SmoothRiemannianMetric I M) (p : M)
    {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ :=
  fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
    radialTransportAlternatingSection g p a y

@[simp] theorem radialHeatLeadingSection_center
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    radialHeatLeadingSection g p a p = a := by
  simp only [radialHeatLeadingSection, normalChartAt_centre,
    normalJacobian_inv_sqrt_zero, radialTransportAlternatingSection_center, one_smul]

/-- Local smoothness at the center; no smoothness of the zero extension at the
boundary of the radial domain is asserted. -/
theorem radialHeatLeadingSection_contMDiffAt
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, radialHeatLeadingSection g p a y⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p :=
  (contMDiffAt_normalJacobian_inv_sqrt_centre g p).smul_section
    (radialTransportAlternatingSection_contMDiffAt g p a)

/-- One open neighborhood supports smoothness of every initial leading radial
coefficient, in every form degree. No regularity of its zero extension across
the radial-domain boundary is asserted. -/
theorem radialHeatLeadingSection_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (k : ℕ) (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ),
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, radialHeatLeadingSection g p a y⟩ :
            TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) U := by
  obtain ⟨U, hUopen, hpU, hUD, hUs⟩ := radialTransportAlternatingSection_contMDiffOn g p
  let V := (normalChartAt g p).source ∩
    (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)
  have hVopen : IsOpen V :=
    (normalChartAt_contMDiffOn g p).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have hpV : p ∈ V := by
    refine ⟨normalChartAt_source g p, ?_⟩
    change normalChartAt g p p ∈ Metric.ball (0 : E) (expMapC2Radius g p)
    rw [normalChartAt_centre]
    exact Metric.mem_ball_self (expMapC2Radius_pos g p)
  refine ⟨U ∩ V, hUopen.inter hVopen, ⟨hpU, hpV⟩,
    fun y hy => hUD hy.1, ?_⟩
  intro k a
  exact ((contMDiffOn_normalJacobian_inv_sqrt g p).mono inter_subset_right).smul_section
    ((hUs k a).mono inter_subset_left)

end IndexTheory
