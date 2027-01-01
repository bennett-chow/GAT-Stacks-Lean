import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.ScaleComparison
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Tube

/-! # Transferring harmonic-radius tube bounds to the original curvature scale -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle
  HarmonicRadius RegularityScale

universe u
variable {n : ℕ}
local notation "E" => Coordinates n

theorem exists_ricciJet_regularityScale_tube_of_ellipticHarmonicRadius
    (hn : 0 < n) (D : ℝ) {m L s A : ℝ} (hm : 0 < m) (hL : 0 < L) (hs : 0 ≤ s) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      HasRicciJetBoundOn g univ ((n : ℝ) - 1) D →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      (∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | ellipticHarmonicRadius g m L x ≤ ENNReal.ofReal r})) ≤
          ENNReal.ofReal A * ENNReal.ofReal (r ^ s)) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | regularityScale g x ≤ r})) ≤
          ENNReal.ofReal C * ENNReal.ofReal (r ^ s) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simpa using hn.ne'⟩
  obtain ⟨b, hb, hb1, H⟩ :=
    exists_regularityScale_ge_ellipticHarmonicRadius_of_ricciJet.{u} (n := n) hm hL ((n : ℝ) - 1) D
  let K := max A (radiusTwoVolumeUpper n) * b⁻¹ ^ s
  have hk : 0 ≤ K :=
    mul_nonneg (hA.trans (le_max_left ..)) (Real.rpow_nonneg (inv_nonneg.mpr hb.le) _)
  refine ⟨K + 1, by linarith, ?_⟩
  intro M _ _ _ _ _ g hg p hJ
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hT r hr hr1
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let U := riemannianBallOf g p 1
  let ρ := ellipticHarmonicRadius g m L
  have hcomp (x : M) : cappedInteriorRadius ρ b⁻¹ x ≤ ENNReal.ofReal (regularityScale g x) := by
    have hab := H g x 1 zero_lt_one le_rfl (hJ.mono (subset_univ _))
    simpa only [cappedInteriorRadius, ENNReal.ofReal_inv_of_pos hb, div_eq_mul_inv, inv_inv,
      ENNReal.ofReal_one, mul_comm (ENNReal.ofReal b)] using hab
  have hsub : riemannianTube g r (U ∩ {x | regularityScale g x ≤ r}) ⊆ riemannianTube g r
      (U ∩ {x | cappedInteriorRadius ρ b⁻¹ x ≤ ENNReal.ofReal r}) := by
    rintro y ⟨x, ⟨hx, hxr⟩, hy⟩
    exact ⟨x, ⟨hx, (hcomp x).trans (ENNReal.ofReal_le_ofReal hxr)⟩, hy⟩
  have ht := tube_bound_cappedInteriorRadius g μ U ρ ((one_le_inv₀ hb).mpr hb1) hs
    (ENNReal.ofReal A) (ENNReal.ofReal (radiusTwoVolumeUpper n))
    (volume_unitTube_unitBall_le hn g hg p (fun y => hJ.ricci y (mem_univ y))) hT hr hr1
  apply ((measure_mono hsub).trans ht).trans
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_max, ← ENNReal.ofReal_mul (hA.trans (le_max_left ..))]
  exact ENNReal.ofReal_le_ofReal (by change K ≤ K + 1; linarith)

end DifferentialGeometry
