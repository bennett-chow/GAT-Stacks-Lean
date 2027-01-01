/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianDefectProof
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # The Hessian-defect pairing by the divergence theorem

Proof of the generic child `HeatHessianPairGreenStatement` (`RicciFlowHeatHessianDefectProof.lean`)
of Bamler III, Theorem 15.50 (iv). On a closed manifold the field `Z = (e U) ∇y` has
`∫ div Z = 0` (`integral_divergence_eq_zero_of_hasCompactSupport`), and
`div Z = e U Δy + U ⟨∇y, ∇e⟩ + e ⟨∇y, ∇U⟩` (`divergence_g_smoothSmul`, `tangentSectionAction_mul`,
`laplacian_levi_eq`). Hence `∫ (⟨∇e, ∇y⟩ + e Δy) U = -∫ e ⟨∇y, ∇U⟩`, which is the claim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`HeatHessianPairGreenStatement` holds.** -/
theorem heatHessianPairGreen : HeatHessianPairGreenStatement.{u} E := by
  intro _ M _ _ _ _ _ g K y e f t₀ t₁ he hy hU hB
  have : BorelSpace M := ⟨rfl⟩
  set G := g t₁ with hGdef
  set Y := y t₁ with hYdef
  set U := kernelEvolution g K t₀ f t₁ with hUdef
  set Bv := kernelEvolution g K t₀ (thm1550HHDInitial g y f t₀) t₁ with hBvdef
  set μ := riemannianVolumeMeasure 𝓘(ℝ, E) M G with hμ
  have : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace G
  let gy : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯ :=
    gradG (I := 𝓘(ℝ, E)) G ⟨Y, hy⟩
  have hact : ∀ (h : M → ℝ) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h) (p : M),
      tangentSectionAction (I := 𝓘(ℝ, E)) gy h p =
        G.inner p (gradientFun G Y p) (gradientFun G h p) :=
    fun h hh p => tangentSectionAction_eq_inner_grad_g (I := 𝓘(ℝ, E)) G ⟨h, hh⟩ gy p
  have hdiv : ∀ p, divergenceG (I := 𝓘(ℝ, E)) G gy p =
      laplacian (LeviCivita G) G Y p := fun p => by
    rw [laplacian_levi_eq G hy p]
    rfl
  have heU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (e * U) := he.mul hU
  let Zf := smoothSmul (I := 𝓘(ℝ, E)) (e * U) heU gy
  have hZc : HasCompactSupport Zf := HasCompactSupport.of_compactSpace _
  have hzero : ∫ p, divergenceG (I := 𝓘(ℝ, E)) G Zf p ∂μ = 0 :=
    integral_divergence_eq_zero_of_hasCompactSupport (I := 𝓘(ℝ, E)) G Zf hZc
  have hpt : ∀ p, divergenceG (I := 𝓘(ℝ, E)) G Zf p =
      (G.inner p (gradientFun G e p) (gradientFun G Y p) + e p * laplacian (LeviCivita G) G Y p) *
        U p + e p * G.inner p (gradientFun G Y p) (gradientFun G U p) := by
    intro p
    rw [divergence_g_smoothSmul (I := 𝓘(ℝ, E)) G (e * U) heU gy p, hdiv p,
      tangentSectionAction_mul gy he hU p, hact e he p, hact U hU p,
      G.symm p (gradientFun G Y p) (gradientFun G e p)]
    simp only [Pi.mul_apply]
    ring
  have hcont : ∀ h : M → ℝ, Continuous h → Integrable h μ := fun h hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAc : Continuous fun p => G.inner p (gradientFun G Y p) (gradientFun G U p) :=
    (thm1550HHD_contMDiff_inner_grad G hy hU).continuous
  have hLc : Continuous fun p => laplacian (LeviCivita G) G Y p :=
    (divergence_g_contMDiff (I := 𝓘(ℝ, E)) G gy).continuous.congr hdiv
  have hEc : Continuous fun p => G.inner p (gradientFun G e p) (gradientFun G Y p) :=
    (thm1550HHD_contMDiff_inner_grad G he hy).continuous
  have hIc : Continuous fun p =>
      (G.inner p (gradientFun G e p) (gradientFun G Y p) + e p * laplacian (LeviCivita G) G Y p) *
        U p := (hEc.add (he.continuous.mul hLc)).mul hU.continuous
  have hsum : ∫ p, ((G.inner p (gradientFun G e p) (gradientFun G Y p) +
      e p * laplacian (LeviCivita G) G Y p) * U p +
        e p * G.inner p (gradientFun G Y p) (gradientFun G U p)) ∂μ = 0 := by
    rw [← hzero]
    exact integral_congr_ae (Eventually.of_forall fun p => (hpt p).symm)
  have i1 : Integrable (fun p => (G.inner p (gradientFun G e p) (gradientFun G Y p) +
      e p * laplacian (LeviCivita G) G Y p) * U p) μ := hcont _ hIc
  have i2 : Integrable (fun p => e p * G.inner p (gradientFun G Y p) (gradientFun G U p)) μ :=
    hcont _ (he.continuous.mul hAc)
  have i3 : Integrable (fun p => e p * Bv p) μ := hcont _ (he.continuous.mul hB)
  rw [integral_add i1 i2] at hsum
  change ∫ x, ((G.inner x (gradientFun G e x) (gradientFun G Y x) +
      e x * laplacian (LeviCivita G) G Y x) * U x + e x * Bv x) ∂μ =
    ∫ x, e x * -(G.inner x (gradientFun G Y x) (gradientFun G U x) - Bv x) ∂μ
  rw [integral_add i1 i3]
  have hr : ∫ x, e x * -(G.inner x (gradientFun G Y x) (gradientFun G U x) - Bv x) ∂μ =
      ∫ x, e x * Bv x ∂μ - ∫ x, e x * G.inner x (gradientFun G Y x) (gradientFun G U x) ∂μ := by
    rw [← integral_sub i3 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [hr]
  linarith

end RicciFlow.Bamler.Structure
