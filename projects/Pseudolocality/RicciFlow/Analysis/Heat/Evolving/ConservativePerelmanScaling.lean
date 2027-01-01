/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConservativeAdjointScaling
import RicciFlow.Analysis.Heat.Evolving.KernelDiagonalScaling
import RicciFlow.Analysis.Entropy.SlicePerelmanScaling
import RicciFlow.Geometry.Integration.DensityScaling

/-! # Exact complete adjoint-kernel and Perelman scaling laws -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Entropy RicciFlow.Geometry.Integration
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same conservative adjoint kernel retains its analytic laws and exact
diagonal boundary on the full transformed slab, without compactness. -/
theorem IsConservativeAdjointKernel.parabolic_with_diagonal
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsConservativeAdjointKernel g a b K)
    (hdiag : DiagonalBoundaryLaw (E := E) K a b) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    IsConservativeAdjointKernel (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) (rescaledKernel (Module.finrank ℝ E) K c t₀) ∧
    DiagonalBoundaryLaw (E := E) (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (a - t₀)) (c * (b - t₀)) :=
  ⟨hK.parabolic_rescale c hc t₀, hdiag.parabolic_rescale c hc t₀⟩

/-- At every original terminal pole and positive backward time, explicit
parabolic scaling preserves the Perelman sign and its actual integral over the
corresponding moving ball. The original earliest face is included. -/
theorem IsConservativeAdjointKernel.parabolic_perelman
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsConservativeAdjointKernel g a b K)
    (c : ℝ) (hc : 0 < c) (t₀ : ℝ) {T τ : ℝ} (hT : T ∈ Ioc a b)
    (hτ : τ ∈ Ioc 0 (T - a)) (p : M) :
    let n := Module.finrank ℝ E
    let u := terminalDensity K p T τ
    let u' := terminalDensity (rescaledKernel n K c t₀) p (c * (T - t₀)) (c * τ)
    let q := g (T - τ)
    let q' := rescaledMetricFamily g c hc t₀ (c * (T - t₀) - c * τ)
    (∀ x, slicePerelmanV q' u' (c * τ) x =
      c ^ (-(n : ℝ) / 2) * slicePerelmanV q u τ x) ∧
    (∀ x, slicePerelmanV q' u' (c * τ) x ≤ 0 ↔ slicePerelmanV q u τ x ≤ 0) ∧
    (∀ r : ℝ,
      (∫ x in riemannianBallOf q' p (Real.sqrt c * r), slicePerelmanV q' u' (c * τ) x
        ∂riemannianVolumeMeasure I M q') =
      ∫ x in riemannianBallOf q p r, slicePerelmanV q u τ x
        ∂riemannianVolumeMeasure I M q) := by
  have hs : a ≤ T - τ := by linarith [hτ.2]
  have hst : T - τ < T := by linarith [hτ.1]
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T τ) := by
    have hh := (hK.smooth.contMDiffOn_fixed_pole hT.2 p).comp (s := univ)
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun y _ => ⟨⟨hs, hst⟩, mem_univ y⟩)
    exact contMDiffOn_univ.mp hh
  have hp : ∀ y, 0 < terminalDensity K p T τ y :=
    hK.positive _ _ hs hst hT.2 p
  have hmetric : rescaledMetricFamily g c hc t₀ (c * (T - t₀) - c * τ) =
      scaleMetric c hc (g (T - τ)) := by
    unfold rescaledMetricFamily
    congr 2
    field_simp
    ring
  have hdensity : terminalDensity (rescaledKernel (Module.finrank ℝ E) K c t₀) p
      (c * (T - t₀)) (c * τ) =
      fun y => c ^ (-(Module.finrank ℝ E : ℝ) / 2) * terminalDensity K p T τ y := by
    funext y
    exact terminalDensity_rescaledKernel _ K hc t₀ T τ p y
  dsimp only
  rw [hmetric, hdensity]
  have hV := fun x => slicePerelmanV_scaled_density (g (T - τ)) hu hp hc hτ.1 x
  refine ⟨hV, ?_, ?_⟩
  · intro x
    rw [hV x]
    simpa only [mul_zero] using
      (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hc _) :
        c ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          slicePerelmanV (g (T - τ)) (terminalDensity K p T τ) τ x ≤
          c ^ (-(Module.finrank ℝ E : ℝ) / 2) * 0 ↔ _)
  · intro r
    simp_rw [hV]
    exact ballIntegral_inverse_volume_scaled_density (g (T - τ)) hc
      (slicePerelmanV (g (T - τ)) (terminalDensity K p T τ) τ) p r

end RicciFlow.Analysis.Heat.Evolving
