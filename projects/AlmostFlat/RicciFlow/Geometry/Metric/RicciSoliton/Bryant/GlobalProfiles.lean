/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhysicalOverlap
import RicciFlow.Geometry.Metric.RicciSoliton.RadialProfileGluing

/-! # Actual global continuation of original local Bryant profiles -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantProfile
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- Original local steady profiles with negative first derivative construct
actual globally smooth positive profiles solving both residual equations. Their
origin germs, common physical overlap, forward phase witness and literal tail
formulas are retained together for subsequent geometric consumers. -/
theorem exists_global_profiles {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k) (hkneg : k < 0)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d,
      radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) :
    ∃ (ρ δ : ℝ) (γ : ℝ → ℝ × ℝ) (G H : ℝ → ℝ),
      let C := -36 * k
      let r₀ := Real.sqrt (ρ / 2)
      let R := BryantPhase.radialCoordinate C γ r₀
      let W := BryantPhase.radialWarping C γ r₀
      let a := R (δ / 2)
      let c := a ^ 2
      let f := BryantPhase.radialPotential C γ r₀ a (B (a ^ 2))
      0 < ρ ∧ ρ < d ∧ 0 < δ ∧ 0 < C ∧ 0 < r₀ ∧ r₀ < a ∧ a < R δ ∧ c < ρ ∧
      ContDiff ℝ ∞ γ ∧ γ 0 = compactPhase A B (ρ / 2) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (BryantPhase.field (γ t)) t ∧
        0 < (γ t).1 ∧ (γ t).1 < 1 / 2 ∧ 0 < (γ t).2 ∧
        (BryantPhase.field (γ t)).1 < 0 ∧
        BryantPhase.energy (γ t) ≤ BryantPhase.energy (γ 0) ∧
        BryantPhase.energy (γ t) < 1) ∧
      EqOn W (fun r => r * A (r ^ 2)) (Ioo r₀ (R δ)) ∧
      EqOn f (fun r => B (r ^ 2)) (Ioo r₀ (R δ)) ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ H ∧ (∀ s, 0 < G s) ∧
      G =ᶠ[𝓝 0] A ∧ H =ᶠ[𝓝 0] B ∧ G =ᶠ[𝓝 c] A ∧ H =ᶠ[𝓝 c] B ∧
      (∀ s ∈ Ioc (0 : ℝ) c, G s = A s ∧ H s = B s) ∧
      (∀ s ∈ Ioi c, G s = W (Real.sqrt s) / Real.sqrt s ∧ H s = f (Real.sqrt s)) ∧
      ∀ s : ℝ, 0 < s →
        radialSteadyRadialResidual G H s = 0 ∧ radialSteadyTangentialResidual G H s = 0 := by
  obtain ⟨ρ, δ, e, γ, hρ, hρd, hδ, hC, hr₀, ha, haδ, hγsm, hγ0,
      hγ, hfirst, _, _, _, _, hW, hf, _, htail, hdomain, hwm, hfm⟩ :=
    exists_physical_radial_overlap hd hA hB h0 hk hkneg heq
  let C := -36 * k
  let r₀ := Real.sqrt (ρ / 2)
  let R := BryantPhase.radialCoordinate C γ r₀
  let a := R (δ / 2)
  have hcρ : a ^ 2 < ρ := (hdomain a ⟨ha, haδ⟩).2.1.2
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (a ^ 2)) : 0 < A s :=
    lt_trans (by norm_num) (hfirst s ⟨hs.1, hs.2.trans hcρ.le⟩).1
  obtain ⟨G, H, hG, hH, hGp, hG0, hH0, hGc, hHc, hin, hout, hres⟩ :=
    exists_global_profiles_of_radial_overlap hd hr₀ ha haδ (hcρ.trans hρd)
      hA hB (by rw [h0]; norm_num) hp heq hW hf htail hwm hfm
  exact ⟨ρ, δ, γ, G, H, hρ, hρd, hδ, hC, hr₀, ha, haδ, hcρ, hγsm, hγ0,
    hγ, hwm, hfm, hG, hH, hGp, hG0, hH0, hGc, hHc, hin, hout, hres⟩

end BryantProfile
