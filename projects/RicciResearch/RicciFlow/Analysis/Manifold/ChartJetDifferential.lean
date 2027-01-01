/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

/-! # Intrinsic differentials from continuous first-jet observations -/

noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped ContDiff Topology Manifold

namespace ChartedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [TopologicalSpace P]

/-- Continuous actual first-jet observations on covering compact chart cores
imply continuity of every intrinsic directional differential. -/
theorem continuous_mvfderiv_of_firstJetObservations {ι : Type*}
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) 1 (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K 1 (f p) (hf p)))
    (x : M) (v : TangentSpace I x) :
    Continuous (fun p => mvfderiv (I := I) (f p) x v) := by
  obtain ⟨i, z, hz, hzx⟩ := hcover x
  have hzt : z ∈ (extChartAt I (K i).center).target := (K i).subset_target hz
  have hx : x ∈ (chartAt H (K i).center).source := by
    rw [← hzx]
    simpa only [extChartAt_source] using (extChartAt I (K i).center).map_target hzt
  let e := trivializationAt E (TangentSpace I) (K i).center
  let w : E := e.continuousLinearMapAt ℝ x v
  have hw : TensorLieDeriv.tangentConstInChart (I := I) (K i).center w x = v :=
    e.symmL_continuousLinearMapAt hx v
  have hj : Continuous (fun p => finiteChartJetObservation K 1 (f p) (hf p)
      i (⟨1, by decide⟩ : Fin 2)) :=
    (continuous_apply (⟨1, by decide⟩ : Fin 2)).comp ((continuous_apply i).comp hc)
  have hjz := (continuous_eval_const (⟨z, hz⟩ : (K i).carrier)).comp hj
  have hjv := (continuous_eval_const (fun _ : Fin 1 => w)).comp hjz
  apply hjv.congr
  intro p
  change iteratedFDeriv ℝ 1 (f p ∘ (extChartAt I (K i).center).symm) z (fun _ => w) = _
  rw [iteratedFDeriv_one_apply]
  have h := mvfderiv_tangentConstInChart_eq_fderiv hx
    ((hf p).mdifferentiableAt (by norm_num)) w
  rw [hw] at h
  have hz' : extChartAt I (K i).center x = z := by
    rw [← hzx, (extChartAt I (K i).center).right_inv hzt]
  have hrep : writtenInExtChartAt I 𝓘(ℝ, ℝ) (K i).center (f p) =
      f p ∘ (extChartAt I (K i).center).symm := by
    funext y
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id]
    rfl
  rw [hz', hrep] at h
  exact h.symm

end ChartedSpace
