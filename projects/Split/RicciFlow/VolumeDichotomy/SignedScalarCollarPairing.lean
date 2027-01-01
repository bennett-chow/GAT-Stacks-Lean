/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarCollarExterior
import RicciFlow.VolumeDichotomy.SignedScalarCollarContinuity

/-! # Exact reconstruction of the exterior pairing and its two compact holes -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The only difference between the full switched - plus - base pairing and the
true exterior scalar cost consists of the compact switched collar and the
compact scalar core term. Both integrability statements are proved here. -/
theorem integral_scalar_collar_reconstruction
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f)
    (h J : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (P A α ρ δ F ε T : ℝ)
    (W ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hW : (W : M → ℝ) = signedBufferedPrimitive g f J P A α ρ δ F ε)
    (hψ : HasCompactSupport (ψ : M → ℝ)) :
    let η := signedPotentialCutoff f (F + 1)
    let β := scalarCollarInnerComplement f F
    let H := fun s : ℝ => h s * Real.smoothTransition (4 - s)
    let D := scalarCollarSwitchDensity g f W H T
    let base := scalarWeightDensity g f h T
    let band := {x | metricScalarAt g x ≤ 4}
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    (∫ x, D x * ψ x ∂μ) + (1 - ρ) * (∫ x in band, base x * ψ x ∂μ) -
      (∫ x in band, η x * scalarCollarExteriorDensity g f h J P A α ρ δ ε T x * ψ x ∂μ) =
      (∫ x, β x * D x * ψ x ∂μ) + (1 - ρ) * (∫ x in band, β x * base x * ψ x ∂μ) := by
  intro η β H D base band μ
  have hH : ContDiff ℝ ∞ H :=
    hh.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hDc : Continuous D := continuous_scalarCollarSwitchDensity g f W H hH T
  have hbc : Continuous base := continuous_scalarWeightDensity hn hh T
  have hi (u : M → ℝ) (hu : Continuous u) : Integrable (fun x => u x * ψ x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (hu.mul ψ.contMDiff.continuous) hψ.mul_left
  have hDi := hi D hDc
  have hBi := hi base hbc
  have hηDi := hi (fun x => η x * D x) (η.contMDiff.continuous.mul hDc)
  have hηBi := hi (fun x => η x * base x) (η.contMDiff.continuous.mul hbc)
  have hzero (x : M) (hx : x ∉ band) : D x = 0 :=
    scalarCollarSwitchDensity_eq_zero_above_four g f W h T x (lt_of_not_ge hx)
  have hηDrestrict : (∫ x in band, η x * D x * ψ x ∂μ) =
      ∫ x, η x * D x * ψ x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hzero x hx,mul_zero,zero_mul]
  have hext := integral_scalarCollarExteriorDensity_cutoff g f h J hh
    P A α ρ δ F ε T W hW (ψ : M → ℝ)
  change (∫ x in band, η x * scalarCollarExteriorDensity g f h J P A α ρ δ ε T x * ψ x ∂μ) =
    ∫ x in band, η x * (D x + (1 - ρ) * base x) * ψ x ∂μ at hext
  have hfun : (fun x => η x * (D x + (1 - ρ) * base x) * ψ x) =
      fun x => η x * D x * ψ x + (1 - ρ) * (η x * base x * ψ x) := by funext x; ring
  rw [hfun,integral_add hηDi.integrableOn (hηBi.integrableOn.const_mul (1 - ρ)),
    integral_const_mul,hηDrestrict] at hext
  have hβfun : (fun x => β x * D x * ψ x) = fun x => D x * ψ x - η x * D x * ψ x := by
    funext x
    change (1 - η x) * D x * ψ x = _
    ring
  have hβbase : (fun x => β x * base x * ψ x) =
      fun x => base x * ψ x - η x * base x * ψ x := by
    funext x
    change (1 - η x) * base x * ψ x = _
    ring
  rw [hβfun,integral_sub hDi hηDi,hβbase,
    integral_sub hBi.integrableOn hηBi.integrableOn,hext]
  ring

end RicciFlow.VolumeDichotomy
