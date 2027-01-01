/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas

/-! # Shrinking a retained prototype parametrix into its unchanged core -/
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)] in
/-- Shrinking the outer cutoff inside the previous inner radius preserves
all zero germs, without changing the normal graph or transport coefficients. -/
theorem normalCutoff_eq_zero_of_smaller_radius
    (g : ℝ → SmoothRiemannianMetric I M) {D : Set (ℝ × (M × M))}
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : 2 * ρ ≤ R) {q : ℝ × (M × M)}
    (hz : normalCutoff g D R q = 0) : normalCutoff g D ρ q = 0 := by
  by_cases hq : q ∈ D
  · by_cases hd : 2 * ρ ≤ (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal
    · exact normalCutoff_eq_zero_of_two_mul_le_distance g hρ hd
    · have hone := normalCutoff_eq_one_of_distance_le g (by linarith : 0 < R) hq
        ((lt_of_not_ge hd).le.trans hρR)
      rw [hz] at hone
      exact (zero_ne_one hone).elim
  · exact normalCutoff_eq_zero_of_notMem g ρ hq

/-- Restrict only the actual cutoff radius of the same retained normal atlas.
All coefficients, normal geometry, charts, transport and diagonal laws are kept. -/
def NormalParametrixAtlas.withSmallerRadius
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) {ρ : ℝ} (hρ : 0 < ρ)
    (hρd : 2 * ρ ≤ d.radius) : NormalParametrixAtlas b g Q J₀ J where
  coefficients := d.coefficients
  domain := d.domain
  base := d.base
  radius := ρ
  isOpen_domain := d.isOpen_domain
  radius_pos := hρ
  domain_time := d.domain_time
  smooth_phase := d.smooth_phase
  smooth_coefficients := d.smooth_coefficients
  positive_leading := d.positive_leading
  diagonal := d.diagonal
  eikonal := d.eikonal
  transport_zero := d.transport_zero
  transport_succ := d.transport_succ
  cutoff_zero := fun q hqb hq => (d.cutoff_zero q hqb hq).mono
    (fun z hz => normalCutoff_eq_zero_of_smaller_radius g hρ hρd hz)
  finite_distance := d.finite_distance
  full_base := d.full_base
  indices := d.indices
  cores := d.cores
  cover := d.cover
  neighborhoods := d.neighborhoods
  open_neighborhoods := d.open_neighborhoods
  neighborhood_target := d.neighborhood_target
  core_subset := d.core_subset
  tubes := d.tubes
  tube_base := d.tube_base
  tube_radius := fun i => (by linarith : 3 * ρ ≤ 3 * d.radius).trans_lt (d.tube_radius i)

end HeatParametrix
