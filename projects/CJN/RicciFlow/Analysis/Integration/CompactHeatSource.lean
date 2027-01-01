/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Integration.CompactSmoothFamily
import RicciFlow.Geometry.Operator.CompactGreen

/-! The rigorous compact-test integral identity for a smooth inhomogeneous heat
equation on an arbitrary smooth manifold without boundary. -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The source term of a jointly smooth heat equation is spatially continuous.
This derives regularity from the actual PDE, rather than adding it as an input. -/
theorem heatSource_continuous (g : SmoothRiemannianMetric I M)
    {F S : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (Ioi 0 ×ˢ univ))
    (hPDE : ∀ s, 0 < s → ∀ y,
      HasDerivAt (fun r => F r y) (laplacian (LeviCivita g) g (F s) y + S s y) s)
    {t : ℝ} (ht : 0 < t) : Continuous (S t) := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F t) := by
    rw [← contMDiffOn_univ]
    exact hF.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, trivial⟩)
  have hd : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => deriv (fun r => F r y) t) := by
    rw [← contMDiffOn_univ]
    exact (timeDeriv_joint_smooth isOpen_Ioi hF).comp
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, trivial⟩)
  have he : S t = fun y => deriv (fun r => F r y) t - laplacian (LeviCivita g) g (F t) y := by
    funext y
    rw [(hPDE t ht y).deriv]
    ring
  rw [he]
  exact hd.continuous.sub (laplacian_continuous g hs)

/-- Compact-test differentiation and Green's identity for the heat equation
with source. The common support, integrability and exchange of derivatives are
all proved. There is no compactness assumption on the ambient manifold. -/
theorem hasDerivAt_integral_cutoff_of_heat_source (g : SmoothRiemannianMetric I M)
    {F S : ℝ → M → ℝ} {φ : M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (Ioi 0 ×ˢ univ))
    (hPDE : ∀ s, 0 < s → ∀ y,
      HasDerivAt (fun r => F r y) (laplacian (LeviCivita g) g (F s) y + S s y) s)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ y, φ y * F s y ∂riemannianVolumeMeasure I M g)
      ((∫ y, F t y * laplacian (LeviCivita g) g φ y ∂riemannianVolumeMeasure I M g) +
        ∫ y, φ y * S t y ∂riemannianVolumeMeasure I M g) t := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F t) := by
    rw [← contMDiffOn_univ]
    exact hF.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, trivial⟩)
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => φ p.2 * F p.1 p.2) (Ioi 0 ×ˢ univ) :=
    (hφ.comp contMDiff_snd).contMDiffOn.mul hF
  have hder := hasDerivAt_integral_of_joint_smooth_compact_support μ isOpen_Ioi hc hj
    (fun s _ => (Function.support_mul_subset_left (φ) (F s)).trans (subset_tsupport φ)) ht
  apply hder.congr_deriv
  have hleft : Integrable (fun y => φ y * laplacian (LeviCivita g) g (F t) y) μ :=
    (hφ.continuous.mul (laplacian_continuous g hs)).integrable_of_hasCompactSupport hc.mul_right
  have hright : Integrable (fun y => φ y * S t y) μ :=
    (hφ.continuous.mul (heatSource_continuous g hF hPDE ht)).integrable_of_hasCompactSupport
      hc.mul_right
  calc
    (∫ y, deriv (fun s => φ y * F s y) t ∂μ) =
        ∫ y, φ y * laplacian (LeviCivita g) g (F t) y + φ y * S t y ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        dsimp only
        rw [((hPDE t ht y).const_mul (φ y)).deriv]
        ring)
    _ = _ := by
      rw [integral_add hleft hright, integral_compact_mul_laplacian g hφ hs hc]

end RicciFlow.Analysis
