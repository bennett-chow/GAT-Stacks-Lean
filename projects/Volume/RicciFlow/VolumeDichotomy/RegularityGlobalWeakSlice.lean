/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityGlobalWeakTimeIntegral
import RicciFlow.VolumeDichotomy.RegularityWeakHeatSourceSlice

/-! # The unsaturated fixed-volume integration formula on one heat slice -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integration by parts on one slice identifies the unsaturated weak test
with the time derivative of its product with the original coordinate. -/
theorem regularity_integral_unsaturated_slice
    (q g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : ℝ → M → ℝ} {t : ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t))
    (ht : ∀ x, HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {φ : ℝ → M → ℝ} (hφ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ))
    (hc : HasCompactSupport (uncurry φ)) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M q
    (∫ x, u t x * (deriv (fun s => φ s x) t + regularityFixedVolumeAdjoint q g (φ t) x) ∂μ) =
      ∫ x, deriv (fun s => u s x * φ s x) t ∂μ := by
  intro μ
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let D := fun x => deriv (fun s => φ s x) t
  let A := regularityFixedVolumeAdjoint q g (φ t)
  let Δu := laplacian (LeviCivita g) g (u t)
  let K := Prod.snd '' tsupport (uncurry φ)
  have hK : IsCompact K := hc.image continuous_snd
  have hz (x : M) (hx : x ∉ K) := regularity_heat_test_operators_zero_off_tsupport
    q (fun _ => g) φ (t := t) (x := x) (fun h => hx ⟨(t, x), h, rfl⟩)
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ t) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hcφ : HasCompactSupport (φ t) := HasCompactSupport.intro hK fun x hx => (hz x hx).1
  have hcD : HasCompactSupport D := HasCompactSupport.intro hK fun x hx => (hz x hx).2.1
  have hcA : HasCompactSupport A := HasCompactSupport.intro hK fun x hx => (hz x hx).2.2
  have hD : Continuous D := (regularity_spacetime_test_time_derivative_contMDiff hφ).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hA : Continuous A := (riemannianVolumeDensity_contMDiff q g).continuous.mul
    (contMDiff_laplacian_leviCivita g ((riemannianVolumeDensity_contMDiff g q).mul hφs)).continuous
  have h1 : Integrable (fun x => u t x * D x) μ :=
    (hu.continuous.mul hD).integrable_of_hasCompactSupport (μ := μ) hcD.mul_left
  have h2 : Integrable (fun x => u t x * A x) μ :=
    (hu.continuous.mul hA).integrable_of_hasCompactSupport (μ := μ) hcA.mul_left
  have h3 : Integrable (fun x => φ t x * Δu x) μ :=
    (hφs.continuous.mul (contMDiff_laplacian_leviCivita g hu).continuous)
    |>.integrable_of_hasCompactSupport (μ := μ) hcφ.mul_right
  have hparts := integral_laplacian_eq_fixed_volume_adjoint q g hu hφs hcφ
  change (∫ x, φ t x * Δu x ∂μ) = ∫ x, u t x * A x ∂μ at hparts
  change (∫ x, u t x * (D x + A x) ∂μ) = _
  simp_rw [mul_add]
  rw [integral_add h1 h2, ← hparts, ← integral_add h1 h3]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hd : DifferentiableAt ℝ (fun s => φ s x) t :=
    ((hφ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) t
  have hprod := ((ht x).mul hd.hasDerivAt).deriv
  change deriv (fun s => u s x * φ s x) t = _ at hprod
  change u t x * D x + φ t x * Δu x = deriv (fun s => u s x * φ s x) t
  rw [hprod]
  dsimp only [D, Δu]
  ring

end RicciFlow.VolumeDichotomy
