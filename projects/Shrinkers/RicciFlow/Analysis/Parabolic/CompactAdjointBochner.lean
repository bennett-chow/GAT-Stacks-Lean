/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CompactAdjointPairing
import RicciFlow.Geometry.Operator.HeatBochner
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-! # Compactly supported gradient-energy pairings on Ricci flow -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual cutoff gradient energy has the Bochner derivative with both
boundary errors retained. Only the spatial cutoff is compactly supported;
no global energy integrability or boundedness of the heat solution is assumed. -/
theorem adjoint_heat_cutoff_gradient_energy_hasDerivAt
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k u : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry k) (U ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (U ×ˢ univ))
    (hheat : ∀ y : M, HasDerivAt (fun r => k r y)
      (-laplacian (LeviCivita (g t)) (g t) (k t) y -
        (1 / 2) * traceTimeDerivMetric I g t y * k t y) t)
    (hforward : ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (LeviCivita (g t)) (g t) (u t) y) t)
    (hgdot : ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * metricRicciAt (g t) x (vec2 X Y)) t)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ) :
    HasDerivAt (fun r => ∫ y, χ y * normGradSqFun (g r) (u r) y * k r y
      ∂riemannianMeasureFamily g r)
      (∫ y, (-2 * χ y * normSq0S (g t) y 2 (hessTensorAt (g t) (u t) y) -
        normGradSqFun (g t) (u t) y * laplacian (LeviCivita (g t)) (g t) χ y -
        2 * (g t).inner y (gradientFun (g t) χ y)
          (gradientFun (g t) (normGradSqFun (g t) (u t)) y)) * k t y
        ∂riemannianMeasureFamily g t) t := by
  have hs {f : ℝ → M → ℝ}
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (U ×ˢ univ)) :
      ContMDiff I 𝓘(ℝ) ∞ (f t) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (s := univ) (fun _ _ => ⟨ht, mem_univ _⟩))
  have hG := gradSq_joint g hU hg u hu
  have hG' : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => χ p.2 * normGradSqFun (g p.1) (u p.1) p.2) (U ×ˢ univ) :=
    (hχ.comp contMDiff_snd).contMDiffOn.mul hG
  have hp := integral_mul_hasDerivAt_of_adjoint_heat_of_compact_support hU ht g hg
    (u := fun r y => χ y * normGradSqFun (g r) (u r) y) (v := k) hG' hk hχc
    (fun r _ x hx => by
      rw [(notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds]
      simp only [Pi.zero_apply, zero_mul]) hheat
  have hGs := hs (f := fun r => normGradSqFun (g r) (u r)) hG
  apply hp.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  have hGt : DifferentiableAt ℝ (fun r => normGradSqFun (g r) (u r) x) t := by
    have hh := (hG.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp)
  have hlap := laplacian_mul_at (LeviCivita (g t)) (g t)
    (Eventually.of_forall (hχ.mdifferentiable (by simp)))
    (Eventually.of_forall (hGs.mdifferentiable (by simp)))
    (gradientFun_mdiffAt (g t) hχ x) (gradientFun_mdiffAt (g t) hGs x)
  have hb := heat_norm_gradient_evolution_ricci hU ht g (hu.of_le (by simp))
    (hs hu) x (hgdot x) hforward
  rw [hessianSec_eq_hessTensorAt] at hb
  change deriv (fun r => normGradSqFun (g r) (u r) x) t -
    laplacian (LeviCivita (g t)) (g t) (normGradSqFun (g t) (u t)) x = _ at hb
  rw [deriv_const_mul (χ x) hGt, hlap, sub_eq_iff_eq_add.mp hb]
  ring
end DifferentialGeometry.Analysis.Parabolic
