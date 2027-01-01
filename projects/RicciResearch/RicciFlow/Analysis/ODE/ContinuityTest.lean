/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactManifoldDerivatives
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue

/-! Duality between the smooth continuity and scalar transport equations
on a closed manifold with fixed volume measure. -/

noncomputable section
open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.ODE

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Differentiation against a fixed smooth test turns the continuity
equation into its weak form with the actual density flux. -/
theorem hasDerivAt_integral_continuity_pairing
    (g : SmoothRiemannianMetric I M) (ρ : ℝ → C^∞⟮I, M; ℝ⟯)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {U : Set ℝ} (hU : IsOpen U)
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U)
    (hρeq : ∀ x, deriv (fun s => ρ s x) t +
      divergenceG g (smoothSmul (ρ t) (ρ t).contMDiff (X t)) x = 0)
    (f : C^∞⟮I, M; ℝ⟯) :
    HasDerivAt (fun s => ∫ x, f x * ρ s x
      ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (∫ x, tangentSectionAction (smoothSmul (ρ t) (ρ t).contMDiff (X t)) f x
        ∂riemannianVolumeMeasure (I := I) (M := M) g) t := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let Y := smoothSmul (ρ t) (ρ t).contMDiff (X t)
  have hd := Integration.hasDerivAt_integral_mul_continuous hU μ
    (fun p : ℝ × M => ρ p.1 p.2) hρ f f.contMDiff.continuous ht
  apply hd.congr_deriv
  rw [integral_tangentSectionAction_eq_neg_integral_smul_divergence g f.contMDiff Y
    (HasCompactSupport.of_compactSpace _), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [eq_neg_of_add_eq_zero_left (hρeq x), mul_neg]

/-- The density pairing with an advected smooth test has zero derivative.
Both differential equations use the actual geometric divergence and action. -/
theorem hasDerivAt_integral_transport_pairing_zero
    (g : SmoothRiemannianMetric I M) (ρ f : ℝ → C^∞⟮I, M; ℝ⟯)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {U : Set ℝ} (hU : IsOpen U)
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (U ×ˢ univ))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U)
    (hρeq : ∀ x, deriv (fun s => ρ s x) t +
      divergenceG g (smoothSmul (ρ t) (ρ t).contMDiff (X t)) x = 0)
    (hfeq : ∀ x, deriv (fun s => f s x) t + tangentSectionAction (X t) (f t) x = 0) :
    HasDerivAt (fun s => ∫ x, f s x * ρ s x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) 0 t := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let Y := smoothSmul (ρ t) (ρ t).contMDiff (X t)
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hderiv := Integration.hasDerivAt_integral_mul_continuous hU μ
    (fun p : ℝ × M => f p.1 p.2 * ρ p.1 p.2) (hf.mul hρ)
    (fun _ => (1 : ℝ)) continuous_const ht
  simp only [one_mul] at hderiv
  have hscalar (v : ℝ → C^∞⟮I, M; ℝ⟯)
      (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ)) (x : M) :
      DifferentiableAt ℝ (fun s => v s x) t := by
    exact ((hv.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp) |>.differentiableAt
  have he (x : M) : deriv (fun s => f s x * ρ s x) t =
      -tangentSectionAction Y (f t) x - f t x * divergenceG g Y x := by
    have hm : deriv (fun s => f s x * ρ s x) t =
        deriv (fun s => f s x) t * ρ t x + f t x * deriv (fun s => ρ s x) t :=
      ((hscalar f hf x).hasDerivAt.mul (hscalar ρ hρ x).hasDerivAt).deriv
    rw [hm,
      eq_neg_of_add_eq_zero_left (hρeq x), eq_neg_of_add_eq_zero_left (hfeq x)]
    have ha : tangentSectionAction Y (f t) x =
        ρ t x * tangentSectionAction (X t) (f t) x := by
      change (mfderiv I 𝓘(ℝ, ℝ) (f t) x) (ρ t x • X t x) = _
      rw [map_smul]
      rfl
    rw [ha]
    ring
  have hia := hi (tangentSectionAction_contMDiff Y (f t).contMDiff).continuous
  have hian : Integrable (fun x => -tangentSectionAction Y (f t) x) μ := hia.neg
  have hib : Integrable (fun x => f t x * divergenceG g Y x) μ :=
    hi ((f t).contMDiff.continuous.mul (divergence_g_contMDiff g Y).continuous)
  have hip := integral_tangentSectionAction_eq_neg_integral_smul_divergence g
    (f t).contMDiff Y (HasCompactSupport.of_compactSpace _)
  have hz : (∫ x, deriv (fun s => f s x * ρ s x) t ∂μ) = 0 := by
    simp_rw [he]
    rw [integral_sub hian hib, integral_neg, hip]
    ring
  exact hderiv.congr_deriv hz

/-- On a connected time domain, the pairing is constant throughout the
domain whenever the continuity and transport equations hold there. -/
theorem integral_transport_pairing_eq
    (g : SmoothRiemannianMetric I M) (ρ f : ℝ → C^∞⟮I, M; ℝ⟯)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {U : Set ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (U ×ˢ univ))
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ))
    (hρeq : ∀ t ∈ U, ∀ x, deriv (fun s => ρ s x) t +
      divergenceG g (smoothSmul (ρ t) (ρ t).contMDiff (X t)) x = 0)
    (hfeq : ∀ t ∈ U, ∀ x,
      deriv (fun s => f s x) t + tangentSectionAction (X t) (f t) x = 0)
    {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) :
    (∫ x, f s x * ρ s x ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, f t x * ρ t x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  have hd (r : ℝ) (hr : r ∈ U) := hasDerivAt_integral_transport_pairing_zero
    g ρ f X hU hρ hf hr (hρeq r hr) (hfeq r hr)
  exact hU.is_const_of_deriv_eq_zero hUc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht

end RicciFlow.Analysis.ODE
