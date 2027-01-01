import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.Rigidity
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar

/-! The complete Ricci-flat two-dimensional transverse factor in the proof of Theorem 5.2. -/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Curvature Geometry.Connection Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Vanishing Ricci curvature on a smooth surface forces the entire curvature
operator to vanish. Diagonal evaluations of the Ricci tensor suffice. -/
theorem riemannOp_eq_zero_of_surface_ricci_zero (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 2)
    (hRic : ∀ x (v : TangentSpace I x), ricciTensor g x v v = 0)
    (x : M) (X Y Z : TangentSpace I x) : riemannOp (LeviCivita g) x X Y Z = 0 := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace I x)
  have h := ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two g hdim x w w
  rw [hRic x w] at h
  have hs := (mul_eq_zero.mp h.symm).resolve_right (g.pos x w hw).ne'
  rw [riemannOp_eq_scalar_div_two_of_finrank_eq_two g hdim, hs, zero_smul]

variable [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A complete connected Ricci-flat surface of at least quadratic area
growth is the Euclidean plane, including the possible nonorientable case. -/
theorem exists_plane_diffeomorph_of_complete_ricciFlat_surface_quadratic_growth
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hdim : Module.finrank ℝ E = 2)
    (hRic : ∀ x (v : TangentSpace I x), ricciTensor g x v v = 0) (p : M) {v : ℝ} (hv : 0 < v)
    (hvol : ∀ R : ℝ, 0 < R → ENNReal.ofReal (v * R ^ 2) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p R)) :
    ∃ J : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (EuclideanSpace ℝ (Fin 2)) M ∞,
      Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let P (m : ℕ) : Prop :=
    ∃ J : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (EuclideanSpace ℝ (Fin m)) M ∞,
      Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _
  apply (congrArg P hdim).mp
  exact exists_euclidean_diffeomorph_of_complete_flat_volume_growth g hg
    (riemannOp_eq_zero_of_surface_ricci_zero g hdim hRic) p hv (by simpa only [hdim] using hvol)

end DifferentialGeometry
