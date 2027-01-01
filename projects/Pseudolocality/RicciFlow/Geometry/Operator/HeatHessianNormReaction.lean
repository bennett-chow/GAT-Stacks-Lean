/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatHessianTensorDerivative
import RicciFlow.Geometry.Operator.HeatHessianRoughEvolution
import RicciFlow.Geometry.Operator.RicciTensorActionCoordinates

/-! # Actual heat Hessian norm reaction after Ricci-slot cancellation -/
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

/-- In the metric-corrected Hessian heat reaction, both Ricci slot actions
cancel exactly, leaving only the actual Riemann-curvature contraction. -/
theorem heat_hessian_norm_reaction_components
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (ht : t ∈ Ioo a b) (x : M) {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, (g t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (i j : Fin n) :
    let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨ht, mem_univ y⟩)
    let H := metricNabla0S (g t) (duSec (u t) hs)
    let Adot := hessTensorAt (g t) (laplacian (LeviCivita (g t)) (g t) (u t)) x -
      bilinearCovectorComp (leviCivitaVariation g t x) (differential1FormFun (u t) x)
    let L := (ricciEndAt (g t) (metricRicciAt (g t) x)).toContinuousLinearMap
    (Adot - roughLap0SField (g t) H x + covariantEndomorphismAction0S (H x) L)
        (vec2 (basis i) (basis j)) =
      -2 * ∑ e : Fin n, ∑ d : Fin n,
        metricRm04 (g t) x (vec4 (basis e) (basis i) (basis d) (basis j)) *
          hessFun (g t) (u t) x (basis e) (basis d) := by
  classical
  let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  let H := metricNabla0S (g t) (duSec (u t) hs)
  let Adot := hessTensorAt (g t) (laplacian (LeviCivita (g t)) (g t) (u t)) x -
    bilinearCovectorComp (leviCivitaVariation g t x) (differential1FormFun (u t) x)
  let L := (ricciEndAt (g t) (metricRicciAt (g t) x)).toContinuousLinearMap
  change (Adot - roughLap0SField (g t) H x + covariantEndomorphismAction0S (H x) L)
      (vec2 (basis i) (basis j)) = _
  have hd1 : HasDerivAt (fun r => hessFun (g r) (u r) x (basis i) (basis j))
      (Adot (vec2 (basis i) (basis j))) t := by
    simpa only [hessTensorAt_apply] using
      heat_hessian_tensor_hasDerivAt g hflow u hu heq ht x (vec2 (basis i) (basis j))
  have hd2 : HasDerivAt (fun r => hessFun (g r) (u r) x (basis i) (basis j))
      (roughLap0SField (g t) H x (vec2 (basis i) (basis j)) -
        2 * (∑ e : Fin n, ∑ d : Fin n,
          metricRm04 (g t) x (vec4 (basis e) (basis i) (basis d) (basis j)) *
            hessFun (g t) (u t) x (basis e) (basis d)) -
        (∑ d : Fin n, metricRicci (g t) x (vec2 (basis j) (basis d)) *
          hessFun (g t) (u t) x (basis i) (basis d)) -
        (∑ d : Fin n, metricRicci (g t) x (vec2 (basis i) (basis d)) *
          hessFun (g t) (u t) x (basis d) (basis j))) t :=
    heat_hessian_rough_evolution g hflow u hu heq ht x basis horth i j
  have hdot := hd1.unique hd2
  have hslots : (fun r : Fin 2 => basis (![i, j] r)) = vec2 (basis i) (basis j) := by
    funext r
    fin_cases r <;> rfl
  have h0 (v : TangentSpace I x) :
      Function.update (vec2 (basis i) (basis j)) 0 v = vec2 v (basis j) := by
    funext r
    fin_cases r <;> simp [vec2]
  have h1 (v : TangentSpace I x) :
      Function.update (vec2 (basis i) (basis j)) 1 v = vec2 (basis i) v := by
    funext r
    fin_cases r <;> simp [vec2]
  have hact := covariant_ricci_action_components (g t) x basis horth (H x) ![i, j]
  rw [hslots] at hact
  change covariantEndomorphismAction0S (H x) L (vec2 (basis i) (basis j)) =
    ∑ r : Fin 2, ∑ d : Fin n,
      metricRicciAt (g t) x (vec2 (basis (![i, j] r)) (basis d)) *
        H x (Function.update (vec2 (basis i) (basis j)) r (basis d)) at hact
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    h0, h1, H, metricNabla_differential_eq_hessFun] at hact
  simp only [metricRicci_apply] at hdot
  rw [Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply, hdot]
  change _ + covariantEndomorphismAction0S (H x) L (vec2 (basis i) (basis j)) = _
  rw [hact]
  ring

end RicciFlow.Geometry.Operator
