/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckTheorem.Terminal
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindowModel.Tolerance

/-! Lemma 8.39 with its original fixed-window hypotheses and outer model
for every qualifying endpoint. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius Metric.SplitCone
  DifferentialGeometry.Geometry VolumeScales
local notation "V" => Coordinates 4
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- The normalized finite single-scale catalogue on the band required for gluing,
including the sharp group-order bound from the original noncollapse. -/
theorem exists_measured_fixedWindow_catalogue {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0, 0} V 3),
      (∀ Q ∈ models, (Nat.card Q.Γ : ℝ)*v ≤ euclideanUnitBallVolume 4) ∧
      HasMeasuredFixedWindowCatalogue v models := by
  obtain ⟨models,horder,H⟩ := exists_finite_round_shell_models_of_fixed_window hv
  refine ⟨models,horder,?_⟩
  intro ε hε
  obtain ⟨t,ht,_,Ht⟩ := H (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1/4:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) < 4) hε
  refine ⟨t,ht,?_⟩
  intro M _ _ _ _ _ _ _ g hg x κ hκ hκt hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvp hd
  obtain ⟨Q,hQ,hG,hs,hV,_⟩ := Ht M g hg x κ hκ hκt hRic hvp (by
    simpa only [annularVolumeDrop,mul_one,one_div] using hd.le)
  exact ⟨Q,hQ,hG,hV,hs⟩

/-- Cheeger–Naber Lemma 8.39 and (8.40). At every original good scale, one
corresponding round quotient is marked before all possible inner endpoints. Every
qualifying endpoint gives an exact smooth neck with that very model. -/
theorem exists_exact_quotient_neck_at_good_scale {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0, 0} V 3),
      (∀ Q ∈ models, (Nat.card Q.Γ : ℝ)*(Real.exp (-6) / 4 ^ 4 * v) ≤ euclideanUnitBallVolume 4) ∧
      ∀ ε > (0:ℝ),
    ∃ δ₀ > (0:ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) M g (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ α : ℕ, annularVolumeDrop g δ x (dyadicRadius α) < δ →
      ∃ Q ∈ models, IsMeasuredDyadicModel g hg δ x α Q ε ∧ ∀ N : ℕ,
        Real.log (Nat.card Q.Γ) - δ ≤ logVolumeRatio g δ x (dyadicRadius (α + N) / 4) →
        ∃ P, IsDyadicQuotientNeck g x Q α N ε P := by
  obtain ⟨models,horder,H⟩ := exists_measured_fixedWindow_catalogue
    (show 0 < Real.exp (-6) / 4 ^ 4 * v by positivity)
  exact ⟨models,horder,fun _ hε => H.terminal hε⟩

end DifferentialGeometry.FourManifold
