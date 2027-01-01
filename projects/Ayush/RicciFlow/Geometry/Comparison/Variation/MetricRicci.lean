/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Variation.MetricEnergy
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Geodesic.ParallelNormal

/-!
# Actual metric-time energy inequality

The super-Ricci metric inequality gives the actual energy derivative bound.
No energy derivative or integrated Ricci inequality is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The super-Ricci metric inequality implies the Ricci bound for actual energy variation. -/
theorem deriv_curveEnergy_ge_ricci
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hSR : ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun s => (g s).inner x v v) t)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {a b : ℝ} (hab : a ≤ b) :
    -2 * (∫ r in a..b, ricciTensor (g t) (γ r)
      (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))) ≤
        deriv (fun s => curveEnergy (g s) γ a b) t := by
  let Q := fun p : ℝ × ℝ => (g p.1).inner (γ p.2)
    (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ))
  let D := fun r => deriv (fun s => Q (s, r)) t
  let R := fun r => ricciTensor (g t) (γ r)
    (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
  have hQ : ContDiffOn ℝ ∞ Q (J ×ˢ univ) :=
    curveEnergyDensity_contDiffOn_metricFamily g hg
      (fun p : ℝ × ℝ => γ p.2) (hγ.comp contDiff_snd.contMDiff)
  have hD : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have hqr : ContDiffAt ℝ 1 Q (t, r) :=
      (hQ.of_le (by simp)).contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ r⟩)
    have hfd : ContDiffAt ℝ 0 (fun r => fderiv ℝ (fun s => Q (s, r)) t) r := by
      apply ContDiffAt.fderiv (n := (1 : WithTop ℕ∞)) (m := (0 : WithTop ℕ∞))
      · exact hqr.comp (r, t) (by fun_prop)
      · fun_prop
      · norm_num
    exact hfd.continuousAt.clm_apply continuousAt_const
  have hV := (velocity_contMDiff hγ).continuous
  have hRic := (ricciTensor_contMDiff (g t)).continuous.comp hγ.continuous
  have htotal := Continuous.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M => ℝ)
    (b := γ) (ψ := fun r => ricciTensor (g t) (γ r))
    (v := fun r => mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
    (w := fun r => mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) hRic hV hV
  have hR : Continuous R :=
    (continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp htotal
  have hderiv := hasDerivAt_curveEnergy_metricFamily g hJ hg γ hγ a b ht
  rw [hderiv.deriv]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hR.intervalIntegrable a b).const_mul (-2)) (hD.intervalIntegrable a b)
    (fun r _ => hSR (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)))
  simpa only [intervalIntegral.integral_const_mul] using hi

end DifferentialGeometry.Geometry.Riemannian.Variation
