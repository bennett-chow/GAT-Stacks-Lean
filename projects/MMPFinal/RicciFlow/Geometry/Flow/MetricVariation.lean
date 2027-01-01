/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.LieDerivative.Flow

/-!
# Metric variation along complete smooth flows

The fixed-time formula follows from the flow equation, including at time zero.
An explicit time translation uses the upstream interior-time theorem without
introducing a one-sided endpoint assumption or ambient compactness.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.DeTurck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
/-- Lie derivative of the actual pullback pairing, at any real flow time. -/
theorem flow_metric_pairing_hasDerivAt
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hode : ∀ x, IsMIntegralCurve (fun s => Φ s x) v)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (t : ℝ) (x : M) (u w : TangentSpace I x) :
    HasDerivAt
      (fun s => g.inner (Φ s x) (mfderiv I I (Φ s) x u) (mfderiv I I (Φ s) x w))
      (lieDerivMetric g v (Φ t x) (mfderiv I I (Φ t) x u) (mfderiv I I (Φ t) x w)) t := by
  let Ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun s => Φ (s + (t - 1))
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Ψ p.1 p.2) :=
    hΦ.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  have ho : ∀ y : M, ∀ s ∈ Set.Ioo (0 : ℝ) 2,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun a => Ψ a y) (Set.Ici 0) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Ψ s y))) := by
    intro y s _
    exact ((hode y).comp_add (t - 1) s).hasMFDerivWithinAt
  have h := flow_metric_pairing_hasDerivWithinAt g (fun _ => v) 2 Ψ ho
    hΨ.contMDiffOn 1 (by norm_num) x u w
  have ha := h.hasDerivAt (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have htime : t - (t - 1) = 1 := by ring
  rw [← htime] at ha
  have hb := ha.comp t ((hasDerivAt_id t).sub_const (t - 1))
  have he (s : ℝ) : Ψ (s - (t - 1)) = Φ s := by
    dsimp only [Ψ]
    rw [sub_add_cancel]
  convert hb using 1
  · funext s
    change _ = g.inner (Ψ (s - (t - 1)) x)
      (mfderiv I I (Ψ (s - (t - 1))) x u)
      (mfderiv I I (Ψ (s - (t - 1))) x w)
    rw [he]
  · change _ = lieDerivMetric g v (Ψ (t - (t - 1)) x)
      (mfderiv I I (Ψ (t - (t - 1))) x u)
      (mfderiv I I (Ψ (t - (t - 1))) x w) * 1
    rw [he, mul_one]
end DifferentialGeometry.Geometry.Riemannian.Variation

