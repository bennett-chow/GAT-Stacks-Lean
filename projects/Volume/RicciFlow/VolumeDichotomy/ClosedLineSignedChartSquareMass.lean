/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineSignedHeatInteriorBound
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicCore

/-! # Local compactness bounds for signed heat coordinates on manifold charts

The smooth-coefficient estimates and the coordinate parabolic equation come
from the pinned local flow limit library. The bound is uniform on every
buffered chart cylinder and allows time-dependent weights on the closed rows.
-/
noncomputable section
open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic
open scoped Manifold ContDiff Topology BigOperators NNReal
namespace RicciFlow.VolumeDichotomy

private theorem differentiable_spatial_slice
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b R : ℝ} {x₀ : E}
      (f : ℝ → E → F) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ ball x₀ R))
      (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ ball x₀ R) :
      DifferentiableAt ℝ (f t) x :=
    ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The signed heat coordinate is eventually uniformly bounded on each inner
cylinder, conditional on lower density and bounded actual square mass there. -/
theorem closedLine_exists_eventual_bound_from_chart_square_mass [IsManifold I ∞ N] [T2Space N]
    [NeZero (Module.finrank ℝ E)] {W : Opens N} {θ : ℝ ≃ₜ ℝ} (hθs : ContDiff ℝ ∞ θ.symm)
    {T : ℝ} {m : ℕ → ℝ → SmoothRiemannianMetric I W} {m₀ : ℝ → SmoothRiemannianMetric I W}
    (hcoef : ParabolicCoefficientConvergence W T m m₀ (fun _ _ _ => 0) (fun _ _ => 0))
    (f : ℕ → ℝ × N → ℝ)
    (hf : ∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (f n) ((θ ⁻¹' Ioo 0 T) ×ˢ (W : Set N)))
    (hPDE : ∀ n, ∀ τ ∈ Ioo 0 T, ∀ x : W,
      HasDerivAt (fun τ' => f n (θ.symm τ', x.val))
        (laplacian (LeviCivita (m n τ)) (m n τ) (fun y : W => f n (θ.symm τ, y.val)) x) τ)
    (p : W) {a₀ a b R r m₁ M₀ : ℝ} (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (ha₀ : 0 < a₀) (ha₀a : a₀ < a) (hab : a < b) (hbT : b < T) (hR : 0 < R) (hR1 : R ≤ 1)
    (hrR : r < R)
    (hball : closedBall x₀ R ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)
    (ρ : ℕ → ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) (hm₁ : 0 < m₁)
    (hM₀ : 0 ≤ M₀)
    (hρ : ∀ᶠ n in atTop, ∀ τ ∈ Icc a₀ b, ∀ y ∈ ball x₀ R, m₁ ≤ ρ n τ y)
    (hmass : ∀ᶠ n in atTop, ∀ τ ∈ Icc a₀ b,
      ∫⁻ y in ball x₀ R, ENNReal.ofReal (f n ((timeSpacetimeChart I θ W p).symm (τ, y)) ^ 2 *
        ρ n τ y) ≤ ENNReal.ofReal M₀) :
    ∃ M : ℝ≥0, ∀ᶠ n in atTop, ∀ τ ∈ Icc a b, ∀ y ∈ closedBall x₀ r,
      |f n ((timeSpacetimeChart I θ W p).symm (τ, y))| ≤ M := by
  have hab₀ : a₀ < b := ha₀a.trans hab
  have hJ : Icc a₀ b ⊆ Ioo 0 T := fun τ hτ => ⟨ha₀.trans_le hτ.1, hτ.2.trans_lt hbT⟩
  have hU : IsOpen ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :=
    (isOpen_extChartAt_target p).preimage (toEuclidean (E := E)).symm.continuous
  have hsmall : ball x₀ R ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target :=
    ball_subset_closedBall.trans hball
  have hs := hcoef.contDiffOn p ha₀ hab₀ hbT
  have hj := hcoef.tendstoUniformlyOn p ha₀ hab₀ hbT (isCompact_closedBall x₀ R) hball
  obtain ⟨ell, hell, hgeom⟩ := hcoef.elliptic p ha₀ hab₀ hbT (isCompact_closedBall x₀ R) hball
  let A := fun n τ y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient (m n) p i j
    (parabolicPoint τ y))
  let drift := fun n τ y => ∑ k, parabolicChartDriftCoefficient (m n) p k
    (parabolicPoint τ y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k
  let potential := fun (_ : ℕ) τ y => parabolicChartPotentialCoefficient (I := I) (fun _ _ => 0) p
    (parabolicPoint τ y)
  obtain ⟨C, hC, hcoeff⟩ := exists_eventual_first_coefficient_bound (uniqueDiffOn_Icc hab₀)
    isCompact_Icc hU (isCompact_closedBall x₀ R) hball A
    (fun τ y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient m₀ p i j
      (parabolicPoint τ y))) drift
    (fun τ y => ∑ k, parabolicChartDriftCoefficient m₀ p k (parabolicPoint τ y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) potential
    (fun τ y => parabolicChartPotentialCoefficient (I := I) (fun _ _ => 0) p (parabolicPoint τ y))
    hs.2.1 hs.2.2.1 hs.2.2.2 (fun i j q s => (hj q s).1 i j) (fun q s => (hj q s).2.1)
    (fun q s => (hj q s).2.2)
  let δ := min (R - r) (Real.sqrt (a - a₀))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hrR) (Real.sqrt_pos.mpr (sub_pos.mpr ha₀a))
  let n₀ := Module.finrank ℝ E
  let M := Real.sqrt (sliceMassCoefficient (volume : Measure (EuclideanSpace ℝ (Fin n₀)))
    (2 * bernsteinGradientConstant n₀ ell C) m₁ * M₀ * δ⁻¹ ^ n₀)
  refine ⟨M.toNNReal, ?_⟩
  filter_upwards [hgeom, hcoeff, hρ, hmass] with n hgn hcn hρn hmassn
  let u (τ : ℝ) (y : EuclideanSpace ℝ (Fin n₀)) := f n ((timeSpacetimeChart I θ W p).symm (τ, y))
  have heq (τ : ℝ) (hτ : τ ∈ Icc a₀ b) (y : EuclideanSpace ℝ (Fin n₀)) (hy : y ∈ ball x₀ R) :
      cylinderOperator a₀ b (EuclideanSpace.basisFun (Fin n₀) ℝ) (A n) (drift n) u τ y = 0 := by
    have hp := cylinder_equation_timeSpacetimeChart (m n) (fun _ _ => 0) (hf n) (fun t ht x => by
      simpa only [zero_mul, add_zero] using hPDE n t ht x) p hab₀ hJ τ hτ y (hsmall hy)
    simpa only [parabolicChartPotentialCoefficient, zero_mul] using hp
  have hbnd := closedLine_signed_coordinate_bound_of_parabolic_equation volume
    (by simpa [n₀] using NeZero.pos (Module.finrank ℝ E)) hR hR1 hab₀ hell hC hm₁ hM₀ x₀ hU hball
    (EuclideanSpace.basisFun (Fin n₀) ℝ) (A n) (drift n) u (ρ n)
    (contDiffOn_comp_timeSpacetimeChart_symm hθs (hf n) p hJ)
    (fun τ hτ y hy i j => differentiable_spatial_slice (fun t x => A n t x i j)
      (((hs.1 n).1 i j).mono (prod_mono Subset.rfl hsmall)) τ hτ y hy)
    (differentiable_spatial_slice (drift n) ((hs.1 n).2.1.mono (prod_mono Subset.rfl hsmall)))
    (fun τ hτ y hy => (hgn τ hτ y (ball_subset_closedBall hy)).1)
    (fun τ hτ y hy => (hgn τ hτ y (ball_subset_closedBall hy)).2)
    (fun τ hτ y hy => (hcn τ hτ y (ball_subset_closedBall hy)).1)
    (fun τ hτ y hy => (hcn τ hτ y (ball_subset_closedBall hy)).2.1)
    (fun τ hτ y hy => (hcn τ hτ y (ball_subset_closedBall hy)).2.2.1)
    (fun τ hτ y hy => (hcn τ hτ y (ball_subset_closedBall hy)).2.2.2.1)
    heq hρn hmassn
  intro t ht x hx
  have hd : δ ≤ parabolicDepth x₀ R a₀ t x :=
    min_le_min (sub_le_sub_left (mem_closedBall.mp hx) R)
      (Real.sqrt_le_sqrt (sub_le_sub_right ht.1 a₀))
  apply (hbnd δ hδ t ⟨ha₀a.le.trans ht.1, ht.2⟩ x (closedBall_subset_closedBall hrR.le hx) hd).trans
  simp [M, n₀]

end RicciFlow.VolumeDichotomy
