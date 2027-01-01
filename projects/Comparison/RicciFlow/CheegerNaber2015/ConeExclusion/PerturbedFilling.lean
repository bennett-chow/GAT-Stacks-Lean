/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.CylinderChart
import RicciFlow.CheegerNaber2015.ConeExclusion.SardSlice

/-! A smooth filling with a sufficiently close annular coordinate chart excludes a projective link.
Sard selection occurs strictly inside the target ball and applies to the original smooth maps. -/

noncomputable section

open Set Metric Function MeasureTheory
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry

variable {E F H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

/-- A compactly confined joint sublevel and a C¹-close cylinder chart force the link to
have trivial unoriented bordism obstruction in dimension two. In particular it cannot
be the real projective plane. -/
theorem not_projectivePlane_of_perturbed_filling
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 3) (μ : Measure F) [μ.IsAddHaarMeasure]
    {u : M → F} (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (ψ : (F × ℝ) × Z → M) (c : F × ℝ) {r η : ℝ} (hη : 0 ≤ η) (hr : η < r)
    {K : ℝ≥0} (hK : K < 1)
    (hcompact : IsCompact {x : M | dist (u x) c.1 ≤ r ∧ b x ≤ c.2 + r})
    (hψ : ContinuousOn ψ (closedBall c r ×ˢ univ)) (hi : InjOn ψ (closedBall c r ×ˢ univ))
    (hcover : (fun x => (u x, b x)) ⁻¹' ball c (r - η) ⊆ ψ '' (closedBall c r ×ˢ univ))
    (hsmall : ∀ z x, x ∈ closedBall c r → ‖(u (ψ (x, z)), b (ψ (x, z))) - x‖ ≤ η)
    (hd : ∀ z x, x ∈ closedBall c r →
      DifferentiableAt ℝ (fun a => (u (ψ (a, z)), b (ψ (a, z)))) x)
    (hder : ∀ z x, x ∈ closedBall c r →
      ‖fderiv ℝ (fun a => (u (ψ (a, z)), b (ψ (a, z)))) x -
        ContinuousLinearMap.id ℝ (F × ℝ)‖₊ ≤ K) :
    ¬ Nonempty (Z ≃ₜ Projectivization ℝ (EuclideanSpace ℝ (Fin 3))) := by
  have hAE := ae_joint_slice_not_homeomorphic_projectivePlane hdim μ hu hb
  have hmass := measure_ball_pos (μ.prod volume) c (sub_pos.mpr hr)
  obtain ⟨t, ht, htgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmass.ne'
    (ae_restrict_of_ae hAE)
  have ht' := mem_ball.mp ht
  have hroom : dist t c + η ≤ r := by linarith
  have ht₁ : dist t.1 c.1 ≤ r := by
    have hh : dist t.1 c.1 ≤ dist t c := le_max_left _ _
    linarith
  have ht₂ : t.2 ≤ c.2 + r := by
    have h : dist t.2 c.2 ≤ dist t c := le_max_right _ _
    rw [Real.dist_eq] at h
    linarith [le_abs_self (t.2 - c.2)]
  have hc : IsCompact {x : M | u x = t.1 ∧ b x ≤ t.2} :=
    hcompact.of_isClosed_subset
      ((isClosed_eq hu.continuous continuous_const).inter
        (isClosed_le hb.continuous continuous_const))
      (fun x hx => ⟨hx.1 ▸ ht₁, hx.2.trans ht₂⟩)
  let f := fun x => (u x, b x)
  have hwindow : f ⁻¹' {t} ⊆ ψ '' (closedBall c r ×ˢ univ) := by
    intro x hx
    exact hcover (show f x ∈ ball c (r - η) by rwa [show f x = t from hx])
  let e := levelHomeomorphOfCylinder (f := f) (hη.trans hr.le) hroom hK hψ hi hwindow
    (hu.continuous.prodMk hb.continuous) hsmall hd hder
  have heq : {x : M | u x = t.1 ∧ b x = t.2} = f ⁻¹' {t} := by
    ext x
    exact (Prod.ext_iff (x := (u x, b x)) (y := t)).symm
  rintro ⟨hZ⟩
  exact htgood hc ⟨((Homeomorph.setCongr heq).trans e).trans hZ⟩

end DifferentialGeometry
