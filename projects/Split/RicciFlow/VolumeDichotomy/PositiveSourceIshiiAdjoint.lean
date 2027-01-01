/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceIshiiCoordinates
import RicciFlow.Analysis.Parabolic.ChartHeatAdjoint
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity

/-! # The density-weighted coordinate adjoint has the genuine Ricci-flow sign -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The coordinate formal adjoint has two negative spatial derivatives,
negative spatial drift divergence and negative time derivative. -/
def positiveSourceIshiiCoordinateAdjoint
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : M)
    (φ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  -(∑ i, ∑ j, fderiv ℝ (fderiv ℝ (fun q => positiveSourceIshiiPrincipal G a q i j * φ q))
    p (0,chartModelBasis E j) (0,chartModelBasis E i)) -
    (∑ k, fderiv ℝ (fun q => positiveSourceIshiiDrift G a q k * φ q)
      p (0,chartModelBasis E k)) - fderiv ℝ φ p (1,0)

omit [T2Space M] in
/-- The actual coordinate adjoint depends only on the test germ. -/
theorem positiveSourceIshiiCoordinateAdjoint_congr
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {φ ψ : ℝ × E → ℝ} {p : ℝ × E}
    (he : φ =ᶠ[𝓝 p] ψ) :
    positiveSourceIshiiCoordinateAdjoint G α φ p = positiveSourceIshiiCoordinateAdjoint G α ψ p
      := by
  have hA (i j : Fin (Module.finrank ℝ E)) :
      (fun q => positiveSourceIshiiPrincipal G α q i j*φ q) =ᶠ[𝓝 p]
        (fun q => positiveSourceIshiiPrincipal G α q i j*ψ q) := by
    filter_upwards [he] with q hq
    rw [hq]
  have hβ (k : Fin (Module.finrank ℝ E)) :
      (fun q => positiveSourceIshiiDrift G α q k*φ q) =ᶠ[𝓝 p]
        (fun q => positiveSourceIshiiDrift G α q k*ψ q) := by
    filter_upwards [he] with q hq
    rw [hq]
  have hAA (i j : Fin (Module.finrank ℝ E)) := ((hA i j).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have hBB (k : Fin (Module.finrank ℝ E)) := (hβ k).fderiv_eq (𝕜 := ℝ)
  unfold positiveSourceIshiiCoordinateAdjoint
  simp only [hAA, hBB, he.fderiv_eq]

omit [T2Space M] in
theorem positiveSourceIshiiCoordinateAdjoint_eq_zero
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {φ : ℝ × E → ℝ} {p : ℝ × E}
    (hp : p ∉ tsupport φ) : positiveSourceIshiiCoordinateAdjoint G α φ p = 0 := by
  rw [positiveSourceIshiiCoordinateAdjoint_congr G α (notMem_tsupport_iff_eventuallyEq.mp hp)]
  simp [positiveSourceIshiiCoordinateAdjoint]

theorem positiveSourceIshii_trace_time_derivative
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b t : ℝ}
    (hflow : IsRicciFlowOn G (Icc a b)) (ht : t ∈ Ioo a b) (x : M) :
    traceTimeDerivMetric 𝓘(ℝ, E) G t x = -2*metricScalarAt (G t) x := by
  apply DifferentialGeometry.PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
  intro y v w
  exact (hflow.equation t (Ioo_subset_Icc_self ht) y v w).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- The literal coordinate adjoint applied to the positive chart density
times a test equals minus that density times the weak supersolution test
operator `ψ_t+Δψ-Rψ`. Thus the density's time derivative is retained. -/
theorem positiveSourceIshii_density_adjoint_eq
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn G (Icc a b)) {ψ : ℝ → M → ℝ}
    (hψ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry ψ) (Ioo a b ×ˢ univ))
    (α : M) {p : ℝ × E} (hp : p ∈ Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).target) :
    let ρ := fun q : ℝ × E => chartDensityOnE (G q.1) α q.2
    let φ := fun q : ℝ × E => ψ q.1 ((extChartAt 𝓘(ℝ, E) α).symm q.2)
    positiveSourceIshiiCoordinateAdjoint G α (fun q => ρ q*φ q) p =
      -ρ p * (deriv (fun s => ψ s ((extChartAt 𝓘(ℝ, E) α).symm p.2)) p.1 +
        laplacian (LeviCivita (G p.1)) (G p.1) (ψ p.1)
          ((extChartAt 𝓘(ℝ, E) α).symm p.2) -
        metricScalarAt (G p.1) ((extChartAt 𝓘(ℝ, E) α).symm p.2)*φ p) := by
  intro ρ φ
  have hG := (hflow.locallySmooth a ⟨le_rfl,hab.le⟩ b ⟨hab.le,le_rfl⟩
    hab.le).metricFamilySmoothOn hab.le
  have hh := chart_heat_adjoint_eq hG isOpen_Ioo (fun _ ht => by
    exact ht) hψ α hp
  change positiveSourceIshiiCoordinateAdjoint G α (fun q => ρ q*φ q) p =
    ρ p * heatAdjoint G ψ p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2) at hh
  rw [hh]
  unfold heatAdjoint
  rw [positiveSourceIshii_trace_time_derivative hflow hp.1]
  dsimp only [φ]
  ring

end RicciFlow.VolumeDichotomy
