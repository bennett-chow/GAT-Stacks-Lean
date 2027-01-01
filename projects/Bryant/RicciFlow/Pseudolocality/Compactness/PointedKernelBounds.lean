/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedEuclideanBounds
import RicciFlow.Pseudolocality.Compactness.PointedKernelEquation
import RicciFlow.Pseudolocality.Compactness.PointedKernelMass
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformSliceMass

/-! # Common local bounds for the original pointed backward densities -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff ENNReal Topology BigOperators NNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

namespace ClosedPointedFlowLimit

/-- Original nonnegative backward densities of uniformly bounded global mass
have one eventual local scalar bound on each smaller pointed chart cylinder.
The equation, mass, geometry and density all use the same original pointed maps. -/
theorem exists_eventual_local_density_bound
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (hdim : 0 < Module.finrank ℝ E)
    (u : ∀ i, ℝ → (X.obj i).M → ℝ)
    {a a₁ b M₀ : ℝ} (ha : 0 < a) (haa : a < a₁) (hab : a₁ < b) (hbT : b < T)
    (hM₀ : 0 ≤ M₀)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Icc a b ×ˢ univ))
    (hPDE : ∀ i t, t ∈ Icc a b → ∀ x, HasDerivWithinAt (fun s => u i s x)
      (laplacian (LeviCivita (g i (-t))) (g i (-t)) (u i t) x -
        metricScalarAt (g i (-t)) x * u i t x) (Icc a b) t)
    (hu0 : ∀ i t, t ∈ Icc a b → ∀ x, 0 ≤ u i t x)
    (hmass : ∀ i t, t ∈ Icc a b →
      ∫⁻ x, ENNReal.ofReal (u i t x)
        ∂riemannianVolumeMeasure I (X.obj i).M (g i (-t)) ≤ ENNReal.ofReal M₀)
    (k : ℕ) (p : L.domain k) (x₀ : Ec (E := E))
    {R r : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hrR : r < R)
    (hball : Metric.closedBall x₀ R ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    ∃ M : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc a₁ b,
      ∀ x ∈ Metric.closedBall x₀ r,
        |parabolicEuclideanChartRepresentation I p
          (fun s y => u (L.subseq n) s (L.maps.map n y.val)) t x| ≤ M := by
  classical
  let σ := (b + T) / 2
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσT : σ < T := by dsimp [σ]; linarith
  have hJt : Icc a b ⊆ Ioo 0 σ := by
    intro t ht
    dsimp [σ]
    constructor <;> linarith [ht.1, ht.2]
  let U := (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target
  have hU : IsOpen U :=
    (isOpen_extChartAt_target p).preimage (toEuclidean (E := E)).symm.continuous
  have hsmall : Metric.ball x₀ R ⊆ U := Metric.ball_subset_closedBall.trans hball
  have hK := isCompact_closedBall x₀ R
  obtain ⟨ell, δ, hell, hδ, _, hgeom⟩ :=
    L.exists_eventual_backward_euclidean_bounds k p hσ hσT hK hball
  obtain ⟨C, hC, hcoeff⟩ := L.exists_eventual_backward_first_coefficient_bound hg k p
    hσ hσT (uniqueDiffOn_Icc (haa.trans hab)) isCompact_Icc hJt hK hball
  let A := fun n t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
    (fun s => L.localMetric k n (-s)) p i j (parabolicPoint t y))
  let drift := fun n t y => ∑ i, parabolicChartDriftCoefficient
    (fun s => L.localMetric k n (-s)) p i (parabolicPoint t y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i
  let potential := fun n t y => parabolicChartPotentialCoefficient (I := I)
    (fun s x => -metricScalarAt (L.localMetric k n (-s)) x) p (parabolicPoint t y)
  let v := fun n => parabolicEuclideanChartRepresentation I p
    (fun s y => u (L.subseq n) s (L.maps.map n y.val))
  let ρ := fun n t y => chartDensityOnE (L.localMetric k n (-t)) p
    ((toEuclidean (E := E)).symm y)
  have ht0 (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Icc 0 σ := Ioo_subset_Icc_self (hJt ht)
  have hs := (L.backward_coordinate_coefficients_contDiffOn hg k p hσ hσT
    (hJt.trans Ioo_subset_Icc_self)).1
  have hv : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (v n)) (Icc a b ×ˢ U) := by
    filter_upwards [eventually_ge_atTop (L.tail k)] with n hn
    exact RicciFlow.Geometry.Operator.contDiffOn_parabolicEuclideanChartRepresentation _ _ p
      (L.local_pullback_density_contMDiffOn u hu k n hn)
  have hm : ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (v n t x * ρ n t x) ≤ ENNReal.ofReal M₀ := by
    filter_upwards [eventually_ge_atTop (L.tail k)] with n hn
    intro t ht
    have hmeas : Measurable (u (L.subseq n) t) :=
      ((hu (L.subseq n)).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨ht, mem_univ y⟩)).continuous.measurable
    have hKt : (toEuclidean (E := E)) ⁻¹' Metric.closedBall x₀ R ⊆
        (extChartAt I p).target := by
      intro y hy
      have hh := hball hy
      change (toEuclidean (E := E)).symm ((toEuclidean (E := E)) y) ∈
        (extChartAt I p).target at hh
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
    have hh := (L.euclidean_chart_mass_le k n hn (-t) p hK hKt
      Metric.ball_subset_closedBall (u (L.subseq n) t) hmeas).trans (hmass (L.subseq n) t ht)
    simpa only [v, ρ, parabolicEuclideanChartRepresentation,
      L.localMetric_eq_pullback k n hn, L.localMap_eq k n hn] using hh
  apply exists_eventual_scalar_bound_of_slice_mass volume
    (by simpa using hdim) hR hR1 haa hab hrR hell hC hδ hM₀ x₀ hU hball
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) A drift potential v ρ hv
  · exact Filter.Eventually.of_forall fun n =>
      ⟨fun i j => ((hs n).1 i j).mono (prod_mono Subset.rfl hsmall),
        (hs n).2.1.mono (prod_mono Subset.rfl hsmall),
        (hs n).2.2.mono (prod_mono Subset.rfl hsmall)⟩
  · filter_upwards [hgeom] with n hn
    exact fun t ht x hx => (hn.2 t (ht0 t ht) x (Metric.ball_subset_closedBall hx)).1
  · filter_upwards [hgeom] with n hn
    exact fun t ht x hx => (hn.2 t (ht0 t ht) x (Metric.ball_subset_closedBall hx)).2.1
  · filter_upwards [hcoeff] with n hn
    exact fun t ht x hx => hn t ht x (Metric.ball_subset_closedBall hx)
  · filter_upwards [eventually_ge_atTop (L.tail k)] with n hn
    intro t ht x hx
    exact L.euclidean_local_pullback_density_equation u (haa.trans hab) hu hPDE k n hn p
      (parabolicPoint t x) ht (hsmall hx)
  · exact Filter.Eventually.of_forall fun n t ht x _ => hu0 (L.subseq n) t ht _
  · filter_upwards [hgeom] with n hn
    exact fun t ht x hx => (hn.2 t (ht0 t ht) x (Metric.ball_subset_closedBall hx)).2.2
  · exact hm

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
