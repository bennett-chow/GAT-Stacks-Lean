/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedEnds.Buffered

/-! The exact annular diffeomorphism and Cartesian supremum estimate of Theorem 8.6. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Metric.SplitCone DifferentialGeometry.Geometry
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "E" => Coordinates 4

/-- Uniform fixed-window existence for the exact model annulus, with the whole original
annulus in its image, a prescribed outer and inner image collar, and separate metric and
derivative suprema in Cartesian coordinates on the actual Euclidean covering space. -/
theorem exists_exact_C1_annulus_of_fixed_window {v a b ε ζ : ℝ} (hv : 0 < v)
    (ha : 0 < a) (hab : a < b) (hb : b < 4) (hζ : 0 < ζ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M]
      [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g)
      (p : M) (κ : ℝ), 0 ≤ κ → κ ≤ δ →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3*κ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      |logVolumeRatio g κ p 4 - logVolumeRatio g κ p (1/4)| ≤ δ →
      ∃ (Q : RoundSphereQuotient.{0,0} E 3)
        (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞),
        let d := fun y => (riemannianEDistOf g y p).toReal
        e.source = (fun z => z.1.val) ⁻¹' Ioo a b ∧ d ⁻¹' Ioo a b ⊆ e.target ∧
        e.target ⊆ d ⁻¹' Ioo (a-ζ) (b+ζ) ∧
        annulusCartesianMetricError
          (pullbackMetricCoefficients g (e ∘ roundShellCover Q)) a b < ε := by
  obtain ⟨t,u,γ,ht,hta,hbu,hu,hγ,H⟩ := exists_exact_shell_of_marked_charts ha hab hb hζ hε
  obtain ⟨δ,hδ,hδ₁,Hδ⟩ := exists_C1_roundShell_tolerance_of_fixed_window hv ht
    ((hta.trans hab).trans hbu).le hu hγ
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro M _ _ _ _ _ _ _ g hg p κ hκ hκδ hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol hpin
  obtain ⟨Q,e,he⟩ := Hδ M g hg p κ hκ hκδ hRic hvol hpin
  exact ⟨Q,H M g p Q e he⟩

/-- Theorem 8.6(2), on its nonempty annulus, with the exact endpoint and norm
conventions in the paper. The displayed group is the deck group of the finite round
spherical quotient. -/
theorem exists_annular_diffeomorphism_theorem_8_6 {v ε : ℝ} (hv : 0 < v)
    (hε : 0 < ε) (hε₂ : ε < 2) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M]
      [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g)
      (p : M) (κ : ℝ), 0 ≤ κ → κ ≤ δ →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3*κ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      |logVolumeRatio g κ p 4 - logVolumeRatio g κ p (1/4)| ≤ δ →
      ∃ (Q : RoundSphereQuotient.{0,0} E 3)
        (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞),
        let d := fun y => (riemannianEDistOf g y p).toReal
        e.source = (fun z => z.1.val) ⁻¹' Ioo ε 2 ∧ d ⁻¹' Ioo ε 2 ⊆ e.target ∧
        e.target ⊆ d ⁻¹' Ioo (ε/2) (2+ε) ∧
        annulusCartesianMetricError
          (pullbackMetricCoefficients g (e ∘ roundShellCover Q)) ε 2 < ε := by
  obtain ⟨δ,hδ,hδ₁,H⟩ := exists_exact_C1_annulus_of_fixed_window hv hε hε₂ (by norm_num)
    (half_pos hε) hε
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro M _ _ _ _ _ _ _ g hg p κ hκ hκδ hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol hpin
  obtain ⟨Q,e,hs,hin,hout,hmetric⟩ := H M g hg p κ hκ hκδ hRic hvol hpin
  refine ⟨Q,e,hs,hin,fun z hz => ?_,hmetric⟩
  obtain ⟨hl,hr⟩ := hout hz
  constructor <;> dsimp at * <;> linarith

end DifferentialGeometry.FourManifold
