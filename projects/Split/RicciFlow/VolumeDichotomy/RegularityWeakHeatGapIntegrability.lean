/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatGapKato
import RicciFlow.Geometry.Manifold.WithinParameterDerivative
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.CutoffSupport
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Honest compact-slice integrability for the Kato gap cost -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Joint smoothness on the good open gap gives actual spatial smoothness
of the ordinary time derivative on every interior slice. -/
theorem regularity_heat_gap_time_derivative_smooth
    {a b t : ℝ} {v : ℝ → M → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry v) (Ioo a b ×ˢ univ)) (ht : t ∈ Ioo a b) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => deriv (fun s => v s x) t) := by
  have hd := hv.derivWithin_fst isOpen_Ioo.uniqueDiffOn (m := ∞) (by simp)
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun x => derivWithin (fun s => v s x) (Ioo a b) t) := by
    apply contMDiffOn_univ.mp
    exact hd.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun x _ => ⟨ht,mem_univ x⟩)
  simpa only [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] using hs

/-- Every actual Kato gap cost is integrable on a compactly supported smooth
gap. No global coordinate integrability or probability hypothesis is used. -/
theorem regularity_heat_gap_cost_integrable
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {a b τ t : ℝ} {v : ℝ → M → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry v) (Ioo a b ×ˢ univ))
    (hτ : τ ∈ Ioo a b) (ht : t ∈ Ioo a b)
    {K : Set M} (hK : IsCompact K)
    (hzero : ∀ s ∈ Ioo a b, ∀ x ∉ K, v s x = 0)
    {k : M → ℝ} (hk : Continuous k) :
    Integrable (fun x => k x*(|deriv (fun s => v s x) t-
      laplacian (LeviCivita g) g (v t) x|+|laplacian (LeviCivita g) g (v τ) x|)) μ := by
  have hs (s : ℝ) (hs : s ∈ Ioo a b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v s) := by
    apply contMDiffOn_univ.mp
    exact hv.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun x _ => ⟨hs,mem_univ x⟩)
  have hdt := (regularity_heat_gap_time_derivative_smooth hv ht).continuous
  have hlt := (contMDiff_laplacian_leviCivita g (hs t ht)).continuous
  have hlτ := (contMDiff_laplacian_leviCivita g (hs τ hτ)).continuous
  apply (hk.mul ((hdt.sub hlt).abs.add hlτ.abs)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro x hx
  by_contra hxK
  have hd0 : deriv (fun s => v s x) t = 0 := by
    have he : (fun s => v s x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hzero s hs x hxK
    rw [he.deriv_eq]
    exact deriv_const t 0
  have hl0 (s : ℝ) (hs : s ∈ Ioo a b) :
      laplacian (LeviCivita g) g (v s) x = 0 := by
    have he : v s =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hzero s hs y hy
    exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g he).1
  apply hx
  change k x * (|deriv (fun s => v s x) t - laplacian (LeviCivita g) g (v t) x| +
    |laplacian (LeviCivita g) g (v τ) x|) = 0
  rw [hd0, hl0 t ht, hl0 τ hτ]
  simp

end RicciFlow.VolumeDichotomy
