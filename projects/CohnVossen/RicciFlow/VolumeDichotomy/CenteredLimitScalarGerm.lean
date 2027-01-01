/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitGradientJets
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

/-! # Realizing an extracted coordinate scalar by a genuine smooth scalar germ -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- A smooth coordinate scalar near the center is represented by a global smooth
scalar on a smaller neighborhood; no completeness is required. -/
theorem centeredLimit_exists_scalar_germ (p : N) {W : Set E} (hW : IsOpen W)
    (hp : extChartAt 𝓘(ℝ, E) p p ∈ W) (hWt : W ⊆ (extChartAt 𝓘(ℝ, E) p).target)
    {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u W) :
    ∃ (F : C^∞⟮𝓘(ℝ, E), N; ℝ⟯) (V : Set E), IsOpen V ∧
      extChartAt 𝓘(ℝ, E) p p ∈ V ∧ V ⊆ W ∧
      EqOn (scalarOnE (I := 𝓘(ℝ, E)) p F) u V := by
  let e := extChartAt 𝓘(ℝ, E) p
  let U := e.source ∩ e ⁻¹' W
  have hU : IsOpen U := by
    simpa only [U, e, extChartAt_source_eq_chartAt_source] using
      isOpen_extChartAt_preimage (I := 𝓘(ℝ, E)) p hW
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, hp⟩
  have huc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u ∘ e) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    exact ((hu.contDiffAt (hW.mem_nhds hy.2)).contMDiffAt).comp y
      (contMDiffAt_extChartAt' (by simpa only [e, extChartAt_source_eq_chartAt_source] using hy.1))
  obtain ⟨F, hF, he⟩ := exists_smooth_germ hU hpU huc
  obtain ⟨A, hAsub, hAo, hpA⟩ := mem_nhds_iff.mp he
  let V := W ∩ (e.target ∩ e.symm ⁻¹' A)
  have hVo : IsOpen V := hW.inter
    ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) hAo)
  have hep : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  refine ⟨⟨F, hF⟩, V, hVo, ⟨hp, ?_, ?_⟩, inter_subset_left, ?_⟩
  · exact e.map_source (mem_extChartAt_source p)
  · change e.symm (e p) ∈ A
    rw [hep]
    exact hpA
  · intro z hz
    change F (e.symm z) = u z
    rw [hAsub hz.2.2, Function.comp_apply, e.right_inv (hWt hz.1)]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
/-- Replacing the smooth scalar limit by its actual smooth representative on an
open subpatch preserves genuine all-order scalar convergence. -/
theorem centeredLimit_scalar_germ_convergence
    (p : N) {W V : Set E} (hV : IsOpen V) (hVW : V ⊆ W)
    (u : ℕ → N → ℝ) (uLim : E → ℝ) (F : N → ℝ)
    (h : MapCInfConvergenceOnCompacts W (fun n => scalarOnE (I := 𝓘(ℝ, E)) p (u n)) uLim)
    (heq : EqOn (scalarOnE (I := 𝓘(ℝ, E)) p F) uLim V) :
    MapCInfConvergenceOnCompacts V
      (fun n => scalarOnE (I := 𝓘(ℝ, E)) p (u n))
      (scalarOnE (I := 𝓘(ℝ, E)) p F) := by
  have h' : MapCInfConvergenceOnCompacts V
      (fun n => scalarOnE (I := 𝓘(ℝ, E)) p (u n)) uLim :=
    fun K hK hKV => h K hK (hKV.trans hVW)
  exact h'.congr hV (fun _ _ _ => rfl) heq

end RicciFlow.VolumeDichotomy
