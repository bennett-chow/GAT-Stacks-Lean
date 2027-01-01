/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CharacteristicDensity
import RicciFlow.Analysis.ODE.SurvivalWeight

/-!
# Killing comparison along actual geometric flows

The continuity residual is the actual Eulerian residual, and the
Jacobian is the canonical weighted geometric Jacobian. Smoothness
produces continuity along trajectories, so the scalar survival theorem
can be applied without assuming its characteristic derivative.
All scalar density data here are globally smooth in real time.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.RicciFlow.Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable [SigmaCompactSpace M]
/-- The actual continuity residual is continuous along every whole flow trajectory. -/
theorem continuous_continuityResidual_along_flow
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) (x : M) :
    Continuous (fun s => continuityResidual g m v ρ s (Φ s x)) := by
  let j : ℝ → ℝ := fun s =>
    riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ s)) x * m (Φ s x) / m x
  have hi : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
      (fun s : ℝ => (s, x)) := contMDiff_id.prodMk contMDiff_const
  have hjf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => riemannianVolumeDensity g
        (Diffeomorph.pullbackMetric g (Φ p.1)) p.2 * m (Φ p.1 p.2) / m p.2) :=
    weightedRiemannianJacobian_family_contMDiff (I := I) (m := m) g Φ hΦ hm hmpos
  have hj := hjf.comp hi
  have hcurve := hΦ.comp hi
  have hρc := hρ.comp (contMDiff_id.prodMk hcurve)
  have hn (s : ℝ) : j s ≠ 0 :=
    ne_of_gt (weightedRiemannianJacobian_pos g (Φ s) hmpos x)
  have hu := (hρc.mul hj).contDiff
  have hd : Continuous (deriv (fun s => ρ s (Φ s x) * j s)) :=
    hu.continuous_deriv (by simp)
  have hc : Continuous (fun s => deriv (fun t => ρ t (Φ t x) * j t) s / j s) :=
    hd.div hj.continuous hn
  apply hc.congr
  intro s
  rw [(hasDerivAt_density_mul_weightedJacobian_flow g v Φ hode hΦ hm hmpos hρ s x).deriv]
  exact mul_div_cancel_right₀ _ (hn s)

/-- Killing by the negative continuity residual leaves a Lagrangian density
below the prescribed density times the actual Jacobian. -/
theorem killed_density_le_along_geometric_flow
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hzero : Φ 0 = _root_.Diffeomorph.refl I M ∞)
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) (hρpos : ∀ s x, 0 < ρ s x)
    {t : ℝ} (ht : 0 ≤ t) (x : M) :
    ODE.survivalWeight
      (fun s => max (-continuityResidual g m v ρ s (Φ s x)) 0 / ρ s (Φ s x)) t *
      ρ 0 x ≤ ρ t (Φ t x) *
        (riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x *
          m (Φ t x) / m x) := by
  let j : ℝ → ℝ := fun s =>
    riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ s)) x * m (Φ s x) / m x
  have hi : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
      (fun s : ℝ => (s, x)) := contMDiff_id.prodMk contMDiff_const
  have hjf := weightedRiemannianJacobian_family_contMDiff (I := I) (m := m) g Φ hΦ hm hmpos
  have hj := hjf.comp hi
  have hcurve := hΦ.comp hi
  have hρc := hρ.comp (contMDiff_id.prodMk hcurve)
  have hr := continuous_continuityResidual_along_flow g v Φ hode hΦ hm hmpos hρ x
  have h := ODE.killed_density_le_density_of_residual
    hρc.continuous hr hj.continuous
    (fun s => hρpos s (Φ s x)) ht
    (fun s _ => (weightedRiemannianJacobian_pos g (Φ s) hmpos x).le)
    (fun s _ => hasDerivAt_density_mul_weightedJacobian_flow g v Φ hode hΦ hm hmpos hρ s x)
  have hj0 : j 0 = 1 := by
    dsimp only [j]
    rw [hzero, Diffeomorph.pullbackMetric_refl, riemannianVolumeDensity_self]
    simp [ne_of_gt (hmpos x)]
  have hinit : Φ 0 x = x := by rw [hzero]; rfl
  change _ * (ρ 0 (Φ 0 x) * j 0) ≤ _ at h
  rw [hj0, hinit, mul_one] at h
  exact h
end DifferentialGeometry.Integral.Measure

