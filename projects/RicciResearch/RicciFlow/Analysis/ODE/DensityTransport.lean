/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.AdvectedTest
import RicciFlow.Analysis.ODE.ContinuityTest
import RicciFlow.MeasureTheory.SmoothTestExt
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.CenteredInterval

/-! A smooth velocity flow transports the probability density solving its
continuity equation, with the actual pushforward measure as conclusion. -/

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

/-- The actual pushforward of the initial probability by a smooth velocity
flow equals the probability with its continuity-equation density. -/
theorem map_probability_eq_of_continuity_equation
    (g : SmoothRiemannianMetric I M) (ρ : ℝ → C^∞⟮I, M; ℝ⟯)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (ν : ℝ → ProbabilityMeasure M) (Φ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    {U : Set ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (U ×ˢ univ))
    (hρ0 : ∀ r ∈ U, ∀ x, 0 ≤ ρ r x)
    (hν : ∀ r ∈ U, (ν r : Measure M) =
      (riemannianVolumeMeasure (I := I) (M := M) g).withDensity
        (fun x => ENNReal.ofReal (ρ r x)))
    (hinv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => (Φ p.1).symm p.2) (U ×ˢ univ))
    (hflow : ∀ r ∈ U, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X r (Φ r x))))
    (hρeq : ∀ r ∈ U, ∀ x, deriv (fun s => ρ s x) r +
      divergenceG g (smoothSmul (ρ r) (ρ r).contMDiff (X r)) x = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ U) (ht : t ∈ U) (hinit : ∀ x, Φ t₀ x = x) :
    (ν t₀).map (Φ t) = ν t := by
  apply ProbabilityMeasure.eq_of_integral_contMDiff_eq (I := I)
  intro f
  let u : C^∞⟮I, M; ℝ⟯ := ⟨fun x => f (Φ t x), f.contMDiff.comp (Φ t).contMDiff⟩
  let F (r : ℝ) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => u ((Φ r).symm x), u.contMDiff.comp (Φ r).symm.contMDiff⟩
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (U ×ˢ univ) := u.contMDiff.comp_contMDiffOn hinv
  have hFeq (r : ℝ) (hr : r ∈ U) (x : M) :
      deriv (fun s => F s x) r + tangentSectionAction (X r) (F r) x = 0 :=
    deriv_inverse_flow_test_add_action_eq_zero Φ (fun r x => X r x) hU hinv hflow u hr x
  have he := integral_transport_pairing_eq g ρ F X hU hUc hρ hF hρeq hFeq ht₀ ht
  have hint (r : ℝ) (hr : r ∈ U) (v : M → ℝ) :
      (∫ x, v x ∂(ν r : Measure M)) =
        ∫ x, v x * ρ r x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
    rw [hν r hr, integral_withDensity_eq_integral_toReal_smul
      (ρ r).contMDiff.continuous.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hρ0 r hr _), smul_eq_mul, mul_comm]
  have hinitInv (x : M) : (Φ t₀).symm x = x := by
    rw [← hinit ((Φ t₀).symm x), (Φ t₀).apply_symm_apply]
  have hF₀ (x : M) : F t₀ x = f (Φ t x) := by
    change f (Φ t ((Φ t₀).symm x)) = _
    rw [hinitInv]
  have hFt (x : M) : F t x = f x := congrArg f ((Φ t).apply_symm_apply x)
  calc
    _ = ∫ x, f (Φ t x) ∂(ν t₀ : Measure M) := by
      change (∫ x, f x ∂Measure.map (Φ t) (ν t₀ : Measure M)) = _
      exact integral_map_of_stronglyMeasurable (Φ t).contMDiff.continuous.measurable
        f.contMDiff.continuous.stronglyMeasurable
    _ = ∫ x, F t₀ x * ρ t₀ x
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
      rw [hint t₀ ht₀]
      simp only [hF₀]
    _ = ∫ x, F t x * ρ t x
        ∂riemannianVolumeMeasure (I := I) (M := M) g := he
    _ = ∫ x, f x ∂(ν t : Measure M) := by
      rw [hint t ht]
      simp only [hFt]

/-- A smooth velocity on a closed manifold constructs a diffeomorphism
flow that transports every probability density solving its continuity equation. -/
theorem exists_transport_flow_of_continuity_equation
    (g : SmoothRiemannianMetric I M) (ρ : ℝ → C^∞⟮I, M; ℝ⟯)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (ν : ℝ → ProbabilityMeasure M) (t₀ T : ℝ) (hT : 0 < T)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M)))
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) (Ioo (t₀ - T) (t₀ + T) ×ˢ univ))
    (hρ0 : ∀ r ∈ Ioo (t₀ - T) (t₀ + T), ∀ x, 0 ≤ ρ r x)
    (hν : ∀ r ∈ Ioo (t₀ - T) (t₀ + T), (ν r : Measure M) =
      (riemannianVolumeMeasure (I := I) (M := M) g).withDensity
        (fun x => ENNReal.ofReal (ρ r x)))
    (hρeq : ∀ r ∈ Ioo (t₀ - T) (t₀ + T), ∀ x, deriv (fun s => ρ s x) r +
      divergenceG g (smoothSmul (ρ r) (ρ r).contMDiff (X r)) x = 0) :
    ∃ Φ : ℝ → (M ≃ₘ⟮I, I⟯ M),
      (∀ x, Φ t₀ x = x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2)
        (Ioo (t₀ - T) (t₀ + T) ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2)
        (Ioo (t₀ - T) (t₀ + T) ×ˢ univ) ∧
      (∀ r ∈ Ioo (t₀ - T) (t₀ + T), ∀ x,
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) r
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X r (Φ r x)))) ∧
      (∀ r ∈ Ioo (t₀ - T) (t₀ + T), (ν t₀).map (Φ r) = ν r) := by
  obtain ⟨Φ, hinit, hΦ, hinv, hflow⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_diffeomorph_flow_on_centered_interval
      (fun r x => X r x) hX t₀ T hT
  refine ⟨Φ, hinit, hΦ, hinv, hflow, fun r hr => ?_⟩
  exact map_probability_eq_of_continuity_equation g ρ X ν Φ isOpen_Ioo
    (convex_Ioo (t₀ - T) (t₀ + T)).isPreconnected hρ hρ0 hν hinv hflow hρeq
    ⟨by linarith, by linarith⟩ hr hinit

end RicciFlow.Analysis.ODE
