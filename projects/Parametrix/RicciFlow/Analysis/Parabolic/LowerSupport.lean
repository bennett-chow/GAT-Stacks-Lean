/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.ViscosityVolume
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-!
# Lower supports and the actual weak heat inequality

A smooth upper test at a touching lower support has no larger heat operator.
Only separate time differentiability, nearby spatial differentiability and a
differentiable spatial gradient are required of the lower support. The support
need not be jointly smooth. The metric and Laplacian are the actual canonical ones.

Combining this contact comparison with the intrinsic upper-test theorem gives
the evolving-volume weak inequality for a chartwise locally Lipschitz function
with suitable lower supports. The supports remain explicit producer hypotheses;
this module does not construct a geometric distance cutoff.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An intrinsic upper test has no larger heat operator than a touching lower support. -/
theorem upper_test_heat_le_of_lower_support [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {h u q : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hm : IsLocalMax (fun p : ℝ × M => h p.1 p.2 - u p.1 p.2) (t, x))
    (hqe : q t x = h t x)
    (hql : ∀ᶠ p : ℝ × M in 𝓝 (t, x), q p.1 p.2 ≤ h p.1 p.2)
    (hut : DifferentiableAt ℝ (fun s => u s x) t)
    (hqt : DifferentiableAt ℝ (fun s => q s x) t)
    (hus : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hqs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y)
    (hug : MDiffAt (T% fun y => gradientFun g (u t) y) x)
    (hqg : MDiffAt (T% fun y => gradientFun g (q t) y) x) :
    deriv (fun s => u s x) t - laplacian (LeviCivita g) g (u t) x ≤
      deriv (fun s => q s x) t - laplacian (LeviCivita g) g (q t) x := by
  have hmin : IsLocalMin (fun p : ℝ × M => u p.1 p.2 - q p.1 p.2) (t, x) := by
    filter_upwards [hm, hql] with p hp hpq
    linarith only [hp, hpq, hqe]
  have htmin : IsLocalMin (fun s => u s x - q s x) t :=
    hmin.comp_continuous (g := fun s : ℝ => (s, x))
      (continuousAt_id.prodMk continuousAt_const)
  have hd : deriv (fun s => u s x) t = deriv (fun s => q s x) t := by
    have hz := htmin.deriv_eq_zero
    rw [deriv_fun_sub hut hqt] at hz
    exact sub_eq_zero.mp hz
  have hsmin : IsLocalMin (fun y => u t y - q t y) x :=
    hmin.comp_continuous (g := fun y : M => (t, y))
      (continuousAt_const.prodMk continuousAt_id)
  have hs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun z => u t z - q t z) y := by
    filter_upwards [hus, hqs] with y huy hqy
    exact huy.sub hqy
  have hgrad : MDiffAt (T% fun y => gradientFun g (fun z => u t z - q t z) y) x := by
    refine (mdifferentiableAt_sub_section hug hqg).congr_of_eventuallyEq ?_
    filter_upwards [hus, hqs] with y huy hqy
    rw [gradientFun_sub g huy hqy]
    rfl
  have hl := laplacian_nonneg_at_spatial_min_of_metricCompatible_of_isInteriorPoint
    (LeviCivita g) g (LeviCivita_isMetricCompatible g) hsmin
      BoundarylessManifold.isInteriorPoint hs.self_of_nhds hs hgrad
  rw [laplacian_sub_at (LeviCivita g) g hus hqs hug hqg] at hl
  rw [hd]
  linarith only [hl]

/-- Pointwise lower supports with separate derivatives supply the actual weak inequality. -/
theorem weak_heat_inequality_of_lower_supports [I.Boundaryless] [SigmaCompactSpace M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : IsOpen J)
    (hJreg : J ⊆ D.regular) {h : ℝ → M → ℝ} (c : ℝ)
    (hL : ∀ a : M, LocallyLipschitzOn (J ×ˢ (extChartAt I a).target)
      (fun p : ℝ × E => h p.1 ((extChartAt I a).symm p.2)))
    (hlower : ∀ p ∈ J ×ˢ (univ : Set M), ∃ q : ℝ → M → ℝ,
      q p.1 p.2 = h p.1 p.2 ∧
      (∀ᶠ z : ℝ × M in 𝓝 p, q z.1 z.2 ≤ h z.1 z.2) ∧
      DifferentiableAt ℝ (fun s => q s p.2) p.1 ∧
      (∀ᶠ y in 𝓝 p.2, MDifferentiableAt I 𝓘(ℝ, ℝ) (q p.1) y) ∧
      MDiffAt (T% fun y => gradientFun (g p.1) (q p.1) y) p.2 ∧
      deriv (fun s => q s p.2) p.1 -
        laplacian (LeviCivita (g p.1)) (g p.1) (q p.1) p.2 ≤ c * h p.1 p.2)
    {ζ : ℝ → M → ℝ}
    (hζ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ))
    (hζc : HasCompactSupport (Function.uncurry ζ))
    (hζs : tsupport (Function.uncurry ζ) ⊆ J ×ˢ univ)
    (hζ0 : ∀ t x, 0 ≤ ζ t x) :
    (∀ᵐ t ∂volume, Integrable (fun x => h t x * (heatAdjoint g ζ t x - c * ζ t x))
      (riemannianVolumeMeasure (I := I) (M := M) (g t))) ∧
    Integrable (fun t => ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) volume ∧
    (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0 := by
  apply weak_heat_inequality_of_upper_tests hg hJ hJreg c hL ?_ hζ hζc hζs hζ0
  intro p hp u hu hm
  obtain ⟨q, hqe, hql, hqt, hqs, hqg, hqP⟩ := hlower p hp
  have hut : DifferentiableAt ℝ (fun s => u (s, p.2)) p.1 :=
    (hu.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) p.1
  have husmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => u (p.1, y)) :=
    hu.comp (contMDiff_const.prodMk contMDiff_id)
  have hus : ∀ᶠ y in 𝓝 p.2, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => u (p.1, z)) y :=
    Filter.Eventually.of_forall (husmooth.mdifferentiable (by simp))
  have hug : MDiffAt (T% fun y => gradientFun (g p.1) (fun z => u (p.1, z)) y) p.2 :=
    (gradientFun_contMDiffAt_one (g p.1)
    (husmooth.contMDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))).mdifferentiableAt
      (by norm_num)
  exact (upper_test_heat_le_of_lower_support (g p.1)
    (h := h) (u := fun s y => u (s, y)) (q := q) (t := p.1) (x := p.2)
    hm hqe hql hut hqt hus hqs hug hqg).trans hqP
end RicciFlow.Analysis.Parabolic
