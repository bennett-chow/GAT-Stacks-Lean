/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatHessianNormEvolution
import RicciFlow.Geometry.Operator.HeatHessianNormReaction
import RicciFlow.Geometry.Operator.TensorCurvatureReactionBound

/-! # Actual scalar heat Hessian square subsolution -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {a b t : ℝ}

/-- The actual Hessian square of a scalar heat solution on a Ricci flow
is a scalar subsolution with a potential controlled solely by curvature. -/
theorem heat_hessian_square_subsolution
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (ht : t ∈ Ioo a b) (x : M) {B : ℝ}
    (hRm : Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ B) :
    deriv (fun r => chartHessFrobeniusSq (g r) (u r) x) t -
      laplacian (LeviCivita (g t)) (g t) (chartHessFrobeniusSq (g t) (u t)) x ≤
        4 * (Module.finrank ℝ E : ℝ) ^ 4 * B * chartHessFrobeniusSq (g t) (u t) x := by
  classical
  let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  let H := metricNabla0S (g t) (duSec (u t) hs)
  let Adot := hessTensorAt (g t) (laplacian (LeviCivita (g t)) (g t) (u t)) x -
    bilinearCovectorComp (leviCivitaVariation g t x) (differential1FormFun (u t) x)
  let L := (ricciEndAt (g t) (metricRicciAt (g t) x)).toContinuousLinearMap
  let P := Adot - roughLap0SField (g t) H x + covariantEndomorphismAction0S (H x) L
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis (g t) x
  obtain ⟨d, hd, he⟩ := heat_hessian_norm_evolution g hflow u hu heq ht x basis horth
  change d - laplacian (metricCov (g t)) (g t) (chartHessFrobeniusSq (g t) (u t)) x =
    2 * inner0S (g t) x 2 P (H x) -
      2 * ∑ e, normSq0S (g t) x 2
        (tensor0SCurry 2 x (metricNabla0S (g t) H x) (basis e)) at he
  have hP (i j) : P (vec2 (basis i) (basis j)) =
      -2 * ∑ e, ∑ k, metricRm04At (g t) x
        (vec4 (basis e) (basis i) (basis k) (basis j)) *
          H x (vec2 (basis e) (basis k)) := by
    simpa only [H, metricNabla_differential_eq_hessFun, metricRm04_apply] using
      heat_hessian_norm_reaction_components g hflow u hu heq ht x basis horth i j
  have hb := curvature_reaction_inner_le_dimension_four
    (g t) x basis horth (metricRm04At (g t) x) P (H x) hRm hP
  have hn : normSq0S (g t) x 2 (H x) = chartHessFrobeniusSq (g t) (u t) x :=
    hessSec_normSq (g t) hs x
  rw [hn] at hb
  have hnonneg : 0 ≤ ∑ e, normSq0S (g t) x 2
      (tensor0SCurry 2 x (metricNabla0S (g t) H x) (basis e)) :=
    Finset.sum_nonneg fun _ _ => normSq0S_nonneg _ _ _ _
  rw [hd.deriv]
  change d - laplacian (metricCov (g t)) (g t) (chartHessFrobeniusSq (g t) (u t)) x ≤ _
  rw [he]
  change inner0S (g t) x 2 P (H x) ≤
    2 * (Module.finrank ℝ E : ℝ) ^ 4 * B * chartHessFrobeniusSq (g t) (u t) x at hb
  linarith

end RicciFlow.Geometry.Operator
