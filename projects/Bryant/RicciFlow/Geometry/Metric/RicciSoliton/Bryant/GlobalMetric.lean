/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.GlobalProfiles
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Reconstruction

/-! # Actual global steady metrics from negative Bryant tip data

The global profiles and actual metric/potential constructors are outputs. No
complete metric, curvature positivity, asymptotics or steady flow is asserted.
-/
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace BryantProfile
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- For every negative original profile slope and arbitrary potential value,
actual globally smooth profiles construct a genuine steady soliton on the entire
three-dimensional space. The literal constructors and tip jets are retained so
consumers can inspect the actual tensors rather than an opaque existence shell. -/
theorem exists_global_steady_metric (k b : ℝ) (hk : k < 0)
    (hdim : Module.finrank ℝ E = 3) :
    ∃ (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
      (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0),
      (∀ s, 0 < A s) ∧ B 0 = b ∧ HasDerivAt A k 0 ∧ HasDerivAt B (6 * k) 0 ∧
      let g : SmoothRiemannianMetric 𝓘(ℝ, E) E := radialOriginMetric A hA h0 hne
      let f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := radialOriginPotential B hB
      (∀ (x u v : E), g.inner x u v = radialOriginBilinearField A x u v) ∧
      (∀ x : E, f x = B (‖x‖ ^ 2)) ∧ metricScalarAt g 0 = -36 * k ∧
      f 0 = b ∧ gradientRicciSoliton g f 0 := by
  obtain ⟨d, hd, A₀, B₀, hA₀, hB₀, h00, hB00, hAd₀, hBd₀, _, hres₀⟩ :=
    exists_local_profiles k b
  have heq (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) d) :=
    hres₀ s ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨_, _, _, A, B, _, _, _, _, _, _, _, _, _, _, _, _, _, hA, hB,
      hpos, hAg, hBg, _, _, _, _, hres⟩ :=
    exists_global_profiles hd hA₀ hB₀ h00 hAd₀.deriv hk heq
  have h0 : A 0 = 1 := hAg.eq_of_nhds.trans h00
  have hB0 : B 0 = b := hBg.eq_of_nhds.trans hB00
  have hAd : HasDerivAt A k 0 := hAd₀.congr_of_eventuallyEq hAg
  have hBd : HasDerivAt B (6 * k) 0 := hBd₀.congr_of_eventuallyEq hBg
  have hne (s : ℝ) (_ : 0 ≤ s) : A s ≠ 0 := ne_of_gt (hpos s)
  refine ⟨A, B, hA, hB, h0, hne, hpos, hB0, hAd, hBd, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x u v => radialOriginMetric_inner A hA h0 hne x u v
  · exact fun x => radialOriginPotential_apply B hB x
  · rw [radialOriginMetric_scalar_zero, hdim, hAd.deriv]
    norm_num
  · simpa only [radialOriginPotential_apply, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      using hB0
  · exact (radialOriginMetric_gradientRicciSoliton_zero_iff A B hA hB h0 hne hdim).2 hres

end BryantProfile
