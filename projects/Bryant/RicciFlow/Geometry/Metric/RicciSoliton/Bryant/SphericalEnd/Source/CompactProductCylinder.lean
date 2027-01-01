/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CompactShrinkFactor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits
import DifferentialGeometry.Geometry.Metric.Pullback.Product
import DifferentialGeometry.Geometry.Metric.PullbackScaling

/-! # Scale and potential of the cylindrical product at a negative tangent time -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
local notation "D₃" => DifferentialGeometry.Topology.Morse.MorseModel 3
local notation "J₃" => 𝓘(ℝ,D₃)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable {N : Type*} [TopologicalSpace N] [ChartedSpace D₃ N] [IsManifold J₃ ∞ N]
  [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- An actual product shrinker with compact simply connected three-dimensional
factor has the time-calibrated round cylinder metric. The additive constant and
axial center in its given potential are obtained from its own soliton equation. -/
theorem compact_product_shrinker_is_round (h : SmoothRiemannianMetric J₃ N)
    (t : Iio (0 : ℝ)) (f : C^∞⟮(J₃).prod 𝓘(ℝ), N × ℝ; ℝ⟯)
    (hf : gradientRicciSoliton (h.prod (euclideanMetric (E := ℝ))) f (1 / (-(t : ℝ)))) :
    ∃ D : RoundLink ≃ₘ⟮𝓡 3,J₃⟯ N, ∃ a c : ℝ,
      let T := D.prodCongrCross (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
      Diffeomorph.pullbackMetricCross (h.prod (euclideanMetric (E := ℝ))) T =
        cylinderSliceMetric t ∧
      ∀ z : RoundCylinder, f (T z) = c + (z.2-a)^2 / (4 * (-(t : ℝ))) := by
  let σ := 1 / (-(t : ℝ))
  have hσ : 0 < σ := one_div_pos.mpr (neg_pos.mpr t.2)
  obtain ⟨a,ψ,hfψ,hψ⟩ := gradientRicciSoliton_prod_real_line_potential_splitting hf hσ
  obtain ⟨k,hn⟩ := gradientRicciSoliton_exists_normalized (RiemannianMetricComplete.of_compact h)
    hψ hσ
  have hclass := normalizedGradientRicciSoliton_solitonModelCovering_trichotomy hn (by simp)
  obtain ⟨D,hD,hconstant⟩ := isometric_round_factor_of_compact_simplyConnected hclass
  let T := D.prodCongrCross (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  refine ⟨D,a,3/2-k/σ,?_,?_⟩
  · have hlink : Diffeomorph.pullbackMetricCross h D = scaleMetric (-4*(t : ℝ))
        (by linarith [show (t : ℝ) < 0 from t.2]) (roundMetric (E := Euc 4) (n := 3)) := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      rw [Diffeomorph.pullbackMetricCross_scaleMetric] at hD
      have heq := congrArg (fun g : SmoothRiemannianMetric (𝓡 3) RoundLink => g.inner x v w) hD
      simp only [roundThreeSphereShrinkerMetric,roundSphereShrinkerMetric,
        scaleMetric_inner,roundSphereShrinkerRadius_three] at heq
      rw [scaleMetric_inner]
      change (1 / (-(t : ℝ))) * _ = 2^2 * _ at heq
      field_simp [ne_of_lt (mem_Iio.mp t.2)] at heq
      linarith only [heq]
    rw [Diffeomorph.pullbackMetricCross_prodCongrCross,Diffeomorph.pullbackMetricCross_refl,hlink]
    rfl
  · intro z
    have heq := hconstant (D z.1)
    change ψ (D z.1) + k / σ = 3 / 2 at heq
    rw [hfψ]
    change ψ (D z.1) + ((1 / (-(t : ℝ))) / 4) * (z.2 - a)^2 = _
    rw [show ψ (D z.1) = 3 / 2 - k / σ by linarith]
    ring

end BryantBlueprint.SphericalEnd
