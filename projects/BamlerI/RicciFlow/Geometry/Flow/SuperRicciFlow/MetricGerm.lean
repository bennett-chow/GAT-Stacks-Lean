/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import RicciFlow.Geometry.Metric.Family.Extension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative

/-!
# A smooth super-Ricci metric germ on a closed slab

The metric extends to an actual open collar. Only the super-Ricci inequality
on the original nontrivial slab is retained: continuity extends the interior
inequality to its two faces. No evolution assertion outside the slab is made.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff

namespace RicciFlow.Geometry.Flow.SuperRicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Actual smooth metric extension preserving the super-Ricci inequality at both
closed faces, produced from the interior inequality and local smoothness. -/
theorem exists_metric_germ_super_ricci_Icc
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a < b)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b))
    (hSR : ∀ t ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun s => (g s).inner x v v) t) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℝ → SmoothRiemannianMetric I M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M => (⟨p.2, (G p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
        (Ioo (a - ε) (b + ε) ×ˢ univ) ∧
      (∀ t ∈ Icc a b, G t = g t) ∧
      ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x),
        -2 * ricciTensor (G t) x v v ≤ deriv (fun s => (G s).inner x v v) t := by
  obtain ⟨ε, hε, G, hG, hEq⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  refine ⟨ε, hε, G, hG, hEq, ?_⟩
  let DG := RealTimeInterval.openInterval (a - ε) (b + ε) a ⟨by linarith, by linarith⟩
  have hGS : MetricFamilySmoothOn DG G := metricFamilySmoothOn_of_contMDiffOn DG G hG
  have hsub : Icc a b ⊆ DG.regular := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hRic := DifferentialGeometry.PDE.RicciFlow.ricciCont_of_joint
    G (Ioo (a - ε) (b + ε)) isOpen_Ioo.uniqueDiffOn
    (chartGramMatrix_joint_contMDiffOn G _ hG)
  intro t ht x v
  have hrc : ContinuousOn (fun s => ricciTensor (G s) x v v)
      (Ioo (a - ε) (b + ε)) := by
    let K := Ioo (a - ε) (b + ε)
    have heval := tensor0SFamilyContinuousOnSet.eval_continuous hRic
      (P := K) (τ := fun p : K => p.1) (b := fun _ : K => x)
      continuous_subtype_val (fun p => p.2) continuous_const
      (v := fun _ : Fin 2 => fun _ : K => v)
      (fun _ => continuous_const)
    have hc : Continuous (fun p : K => metricRicciAt (G p.1) x (vec2 v v)) := by
      have hv : (fun _ : Fin 2 => v) = vec2 v v := by
        funext i
        fin_cases i <;> rfl
      simpa only [hv] using heval
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun p => metricRicciAt_apply_eq_ricciTensor (G p.1) x v v
  have hleft : ContinuousOn (fun s => -2 * ricciTensor (G s) x v v)
      (closure (Ioo a b)) := by
    rw [closure_Ioo hab.ne]
    exact continuousOn_const.mul (hrc.mono hsub)
  have hright : ContinuousOn (fun s => deriv (fun r => (G r).inner x v v) s)
      (closure (Ioo a b)) := by
    rw [closure_Ioo hab.ne]
    exact ((hGS.coeff x v v).deriv_of_isOpen DG.regular_isOpen
      (m := 0) (by simp)).continuousOn.mono hsub
  apply le_on_closure (s := Ioo a b)
    (f := fun s => -2 * ricciTensor (G s) x v v)
    (g := fun s => deriv (fun r => (G r).inner x v v) s) ?_ hleft hright
    (by simpa only [closure_Ioo hab.ne] using ht)
  intro s hs
  have he : (fun r => (G r).inner x v v) =ᶠ[𝓝 s] (fun r => (g r).inner x v v) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    rw [hEq r ⟨hr.1.le, hr.2.le⟩]
  rw [he.deriv_eq, hEq s ⟨hs.1.le, hs.2.le⟩]
  exact hSR s hs x v

end RicciFlow.Geometry.Flow.SuperRicciFlow
