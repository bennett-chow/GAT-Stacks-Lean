/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedChartLocalTranslations
import RicciFlow.VolumeDichotomy.ClosedChartSignedHeatRigidity

/-! # A fixed signed height on every original regular chart band -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The signed limit on a connected time band is one smooth spatial height.
At every slice its gradient is parallel and unit, it is harmonic, and its local
gradient curves translate this very same height by the curve parameter. -/
theorem closedLine_fixed_signed_height_on_chart_band {I : Set ℝ} {F : MetricFlow I}
    (φ : F.RegularChart) (W : Opens φ.Carrier) {J : Set ℝ}
    (hJ : IsOpen J) (hc : IsPreconnected J) {s : ℝ} (hs : s ∈ J)
    (v : ℝ × φ.Carrier → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ v (J ×ˢ (W : Set φ.Carrier))) :
    let m (t : ℝ) := (φ.metric t).restrictOpen W
    let f (t : ℝ) (x : W) := v (t,x.val)
    (∀ t ∈ J, ∀ x : W, normGradSqFun (m t) (f t) x = 1 ∧
      hessTensorAt (m t) (f t) x = 0 ∧ HasDerivAt (fun q => v (q,x.val)) 0 t) →
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (f s) ∧ (∀ t ∈ J, f t = f s) ∧
      ∀ t ∈ J, ∀ x : W, normGradSqFun (m t) (f s) x = 1 ∧
        laplacian (LeviCivita (m t)) (m t) (f s) x = 0 ∧
        (∀ ξ : TangentSpace (𝓡 φ.dim) x, (LeviCivita (m t)) (gradientFun (m t) (f s)) x ξ = 0) ∧
        ∃ (γ : ℝ → W) (a b : ℝ), 0 ∈ Ioo a b ∧ γ 0 = x ∧
          IsMIntegralCurveOn γ (gradientFun (m t) (f s)) (Ioo a b) ∧
          ∀ q ∈ Ioo a b, f s (γ q) = f s x + q := by
  intro m f h
  have hsm : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (f s) := contMDiffOn_univ.mp
    (hv.comp (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn
      (fun x _ => ⟨hs,x.property⟩))
  have heq (t : ℝ) (ht : t ∈ J) : f t = f s := by
    funext x
    apply hJ.is_const_of_deriv_eq_zero hc (f := fun q => f q x) _ _ ht hs
    · exact fun q hq => (h q hq x).2.2.differentiableAt.differentiableWithinAt
    · exact fun q hq => (h q hq x).2.2.deriv
  refine ⟨hsm, heq, ?_⟩
  intro t ht x
  have H (p : W) : hessTensorAt (m t) (f s) p = 0 := heq t ht ▸ (h t ht p).2.1
  have U (p : W) : normGradSqFun (m t) (f s) p = 1 := heq t ht ▸ (h t ht p).1
  refine ⟨U x, ?_, closedLine_chart_gradient_parallel (m t) hsm H x,
    closedLine_exists_local_signed_translation (m t) hsm U x⟩
  have trace := lap_eq_hess_on (m t) isOpen_univ hsm.contMDiffOn (mem_univ x)
  rw [H x] at trace
  have zero := metricTracePair0SAt_smul (m t) (x := x) 0 (hessTensorAt (m t) (f s) x)
  simp only [zero_smul, zero_mul] at zero
  exact trace.trans zero

end RicciFlow.VolumeDichotomy
