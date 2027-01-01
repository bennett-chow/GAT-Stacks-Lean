/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialScalarDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedSlabPoints

/-!
# Radial Ricci pinching throughout marked cylindrical slabs

The steady scalar equation gives twice the Ricci curvature in the gradient
direction as the ordinary Laplacian of the scalar plus twice the squared
Ricci norm. The rescaled cylinder controls both terms at moving points. This
gives strict radial pinching everywhere on the compact middle slabs.
-/

open Bundle Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private theorem twice_radial_ricci (hs : gradientRicciSoliton g (-f) 0) (x : M) :
    2 * ricciTensor g x (gradFun g f x) (gradFun g f x) =
      ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ x +
        2 * normSq0S g x 2 (metricRicciAt g x) := by
  let X := gradFun g f x
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have h := gradientRicciSoliton_weightedLaplacian_scalar hs x
  have hn : gradFun g (⇑(-f)) x = -X :=
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) x)
  change weightedLaplacian g (-f) R x = _ at h
  rw [weightedLaplacian_apply, hn, map_neg, neg_apply, sub_neg_eq_add,
    g.symm x X (gradFun g R x), inner_gradFun] at h
  have hd := gradientRicciSoliton_differential_scalar hs x X
  rw [differential1FormFun_apply_eq_mvfderiv, hn, map_neg, neg_apply] at hd
  change ΔG g R x + mvfderiv I₄ (metricScalarAt g) x X = _ at h
  simp only [zero_mul, zero_sub] at h
  change 2 * ricciTensor g x X X = ΔG g R x + _
  linarith

/-- At the moving centers the radial Ricci term is asymptotic to one third
of the square of the physical scalar. The Hamilton constant may be unnormalized. -/
theorem PointedScalarCylinderCharts.eventually_radial_pinching {p : ℕ → M}
    (D : PointedScalarCylinderCharts g p) (hs : gradientRicciSoliton g (-f) 0)
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E) :
    ∀ᶠ i in atTop, 2 * ricciTensor g (p i) (gradFun g f (p i)) (gradFun g f (p i)) <
      metricScalarAt g (p i) * normGradSqFun g f (p i) := by
  let c := fun i => metricScalarAt g (p i)
  let q := fun i => normGradSqFun g f (p i)
  let A := fun i => 2 * ricciTensor g (p i) (gradFun g f (p i)) (gradFun g f (p i))
  have hsum (i : ℕ) : c i + q i = E := hE (p i)
  have hpos : 0 < E := by
    rw [← hsum 0]
    exact add_pos_of_pos_of_nonneg (D.scalar_pos 0) (metric_inner_self_nonneg g _ _)
  have hR := D.physical_scalar_limit hs (B := E) (.of_forall (fun i => by
    change q i ≤ E
    linarith [hsum i, D.scalar_pos i]))
  have hq : Tendsto q atTop (𝓝 E) := by
    have h := tendsto_const_nhds (x := E) |>.sub hR
    rw [sub_zero] at h
    apply h.congr
    intro i
    change E - c i = q i
    linarith [hsum i]
  have hA : Tendsto (fun i => A i / c i ^ 2) atTop (𝓝 ((0 : ℝ) + 2 * (1/3))) := by
    apply (D.curvature_ratios.1.add ((tendsto_const_nhds (x := (2 : ℝ))).mul
      D.curvature_ratios.2)).congr
    intro i
    dsimp only [Pi.add_apply, Pi.mul_apply, A, c]
    rw [twice_radial_ricci hs (p i), add_div, mul_div_assoc]
  have hsmall : Tendsto (fun i => A i / c i) atTop (𝓝 0) := by
    have h := hA.mul hR
    rw [mul_zero] at h
    apply h.congr
    intro i
    change A i / c i ^ 2 * c i = A i / c i
    field_simp [show c i ≠ 0 from (D.scalar_pos i).ne']
  filter_upwards [hsmall.eventually_lt hq hpos] with i hi
  exact (div_lt_iff₀ (D.scalar_pos i)).mp hi |>.trans_eq (mul_comm _ _)

/-- Every sufficiently late whole-link middle slab obeys the radial Ricci
pinching. No assumption on points outside the given collars is needed. -/
theorem MarkedRoundCylinderConvergence.eventually_radial_pinching_on_slab
    (D : MarkedRoundCylinderConvergence g) {W b : ℝ} (hb : 0 ≤ b) (hW : b < W)
    (hg : D.GramOn W) (hs : gradientRicciSoliton g (-f) 0)
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E) :
    ∀ᶠ n in atTop, ∀ x ∈ D.chart n '' (univ ×ˢ Icc (-b) b),
      2 * ricciTensor g x (gradFun g f x) (gradFun g f x) <
        metricScalarAt g x * normGradSqFun g f x := by
  by_contra h
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push Not at hbad
  choose x hx hfail using hbad
  obtain ⟨τ, _, ⟨C⟩⟩ := (D.subsequence σ hσ).exists_pointedScalarCharts_on_slab
    hb hW (hg.subsequence D hσ) (p := x) (.of_forall hx)
  obtain ⟨i, hi⟩ := (C.eventually_radial_pinching hs hE).exists
  exact (not_lt_of_ge (hfail (τ i))) hi

/-- Radial pinching on the central slab of marked convergence. -/
theorem MarkedRoundCylinderConvergence.eventually_radial_pinching
    (D : MarkedRoundCylinderConvergence g) (hs : gradientRicciSoliton g (-f) 0)
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E) :
    ∀ᶠ n in atTop, ∀ x ∈ D.chart n '' (univ ×ˢ Icc (-1 : ℝ) 1),
      2 * ricciTensor g x (gradFun g f x) (gradFun g f x) <
        metricScalarAt g x * normGradSqFun g f x :=
  D.eventually_radial_pinching_on_slab (by norm_num) (by norm_num) D.gram hs hE

end BryantBlueprint
