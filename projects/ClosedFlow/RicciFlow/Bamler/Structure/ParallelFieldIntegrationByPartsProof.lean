/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550KernelIdentityChildren
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Integration by parts against a harmonic function

Proof of the generic child `ParallelFieldIntegrationByPartsStatement`
(`Thm1550KernelIdentityChildren.lean`) of Bamler III, Theorem 15.50 (iv). The field
`Y = (vK) ∇y` has compact support, so `∫ div Y = 0`
(`integral_divergence_eq_zero_of_hasCompactSupport`); and
`div Y = vK Δy + ∇y(vK) = ⟨∇y, ∇v⟩ K + v ⟨∇K, ∇y⟩` since `Δy = 0` (`laplacian_levi_eq`
identifies the Levi-Civita Laplacian with `ΔG`). In dimension `0` all gradients vanish.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **`ParallelFieldIntegrationByPartsStatement` holds.** For `Δy = 0`,
`∫ ⟨∇y, ∇v⟩ K = -∫ v ⟨∇K, ∇y⟩` for compactly supported smooth `v`, and `⟨∇K, ∇y⟩` is
continuous. -/
theorem parallelFieldIntegrationByParts : ParallelFieldIntegrationByPartsStatement.{u} := by
  intro d N _ _ _ _ _ g y K hy hK hΔ
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hs : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => PiLp.ext fun i => i.elim0⟩
    have h0 : ∀ (f : N → ℝ) (p : N), gradientFun g f p = 0 := fun _ _ =>
      @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) hs _ _
    refine ⟨?_, fun v _ _ => ?_⟩
    · simp only [h0, map_zero]
      exact continuous_const
    · simp only [h0, map_zero, zero_mul, mul_zero,
        integral_zero, neg_zero]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨by simp; omega⟩
  let gy : Cₛ^∞⟮𝓡 d; EuclideanSpace ℝ (Fin d), (TangentSpace (𝓡 d) : N → Type _)⟯ :=
    gradG (I := 𝓡 d) g ⟨y, hy⟩
  -- the directional derivative along `∇y` is the inner product with the gradient
  have hact : ∀ (f : N → ℝ) (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) (p : N),
      tangentSectionAction (I := 𝓡 d) gy f p =
        g.inner p (gradientFun g y p) (gradientFun g f p) :=
    fun f hf p => tangentSectionAction_eq_inner_grad_g (I := 𝓡 d) g ⟨f, hf⟩ gy p
  have hdiv : ∀ p, divergenceG (I := 𝓡 d) g gy p = 0 := fun p => by
    rw [← hΔ p, laplacian_levi_eq g hy p]
    rfl
  have hcontAct : ∀ (f : N → ℝ), ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
      Continuous (tangentSectionAction (I := 𝓡 d) gy f) :=
    fun f hf => (tangentSectionAction_contMDiff (I := 𝓡 d) gy hf).continuous
  have hcont : Continuous (fun p => g.inner p (gradientFun g K p) (gradientFun g y p)) := by
    refine (hcontAct K hK).congr fun p => ?_
    rw [hact K hK p]
    exact g.symm p _ _
  refine ⟨hcont, fun v hv hvc => ?_⟩
  have hvK : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (v * K) := hv.mul hK
  let Y := smoothSmul (I := 𝓡 d) (v * K) hvK gy
  have hYc : HasCompactSupport Y := by
    change HasCompactSupport ((v * K) • (gy : (x : N) → TangentSpace (𝓡 d) x))
    exact hvc.mul_right.smul_right
  have hzero : ∫ p, divergenceG (I := 𝓡 d) g Y p ∂riemannianVolumeMeasure (𝓡 d) N g = 0 :=
    integral_divergence_eq_zero_of_hasCompactSupport (I := 𝓡 d) g Y hYc
  set A : N → ℝ := fun p => g.inner p (gradientFun g y p) (gradientFun g v p) * K p with hA
  set B : N → ℝ := fun p => v p * g.inner p (gradientFun g K p) (gradientFun g y p) with hB
  have hpt : ∀ p, divergenceG (I := 𝓡 d) g Y p = A p + B p := by
    intro p
    rw [divergence_g_smoothSmul (I := 𝓡 d) g (v * K) hvK gy p, hdiv p, mul_zero, zero_add,
      tangentSectionAction_mul gy hv hK p, hact v hv p, hact K hK p,
      g.symm p (gradientFun g y p) (gradientFun g K p)]
  have hAeq : A = fun p => tangentSectionAction (I := 𝓡 d) gy v p * K p := by
    funext p
    rw [hact v hv p]
  have hAct_cs : HasCompactSupport (tangentSectionAction (I := 𝓡 d) gy v) :=
    IsCompact.of_isClosed_subset hvc (isClosed_tsupport _)
      (tsupport_tangentSectionAction_subset_right (I := 𝓡 d) gy v)
  have hAint : Integrable A (riemannianVolumeMeasure (𝓡 d) N g) := by
    rw [hAeq]
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I := 𝓡 d) g
      ((hcontAct v hv).mul hK.continuous) hAct_cs.mul_right
  have hBint : Integrable B (riemannianVolumeMeasure (𝓡 d) N g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I := 𝓡 d) g
      (hv.continuous.mul hcont) hvc.mul_right
  have hsum : ∫ p, (A p + B p) ∂riemannianVolumeMeasure (𝓡 d) N g = 0 := by
    rw [← hzero]
    exact integral_congr_ae (Eventually.of_forall fun p => (hpt p).symm)
  rw [integral_add hAint hBint] at hsum
  change ∫ p, A p ∂riemannianVolumeMeasure (𝓡 d) N g =
    -∫ p, B p ∂riemannianVolumeMeasure (𝓡 d) N g
  linarith

end RicciFlow.Bamler.Structure
