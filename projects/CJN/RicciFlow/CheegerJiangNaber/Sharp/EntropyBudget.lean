/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.HeatPoissonSourceBall
import RicciFlow.CheegerJiangNaber.Entropy.LocalFromGaussian
import RicciFlow.CheegerJiangNaber.Entropy.Setup

/-! The source-ball sharp Poisson output with its actual entropy-drop budget.
The correction constant is chosen before the manifold, center and scale.
Gaussian estimates, a small actual entropy drop and the preliminary
heat-potential distance approximation remain explicit analytic inputs. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure
universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A single entropy correction constant works before every geometry. The
proved local dissipation estimate gives the actual entropy-drop budget for
the same kernel/cutoff, and the resulting Poisson witness satisfies all five
frozen outputs. No heat-kernel existence or cone approximation is inferred. -/
theorem exists_sharpPoisson_entropy_constant (n : ℕ) (hn : 2 ≤ n)
    (C Ccut : ℝ) (hC : 0 ≤ C) (hCcut : 0 ≤ Ccut) :
    ∃ Cerror : ℝ, 0 < Cerror ∧ ∀ δ : ℝ, 0 < δ → ∀ v ε : ℝ, 0 < v → 0 < ε →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M)
      (A : LocalEntropySetup g p δ Ccut),
      δ ≤ observationScaleThreshold n v →
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
      (letI : MeasurableSpace M := borel M
       letI : BorelSpace M := ⟨rfl⟩
       v * (δ⁻¹) ^ n ≤ (riemannianVolumeMeasure (𝓡 n) M g).real
         (riemannianBallOf g p δ⁻¹)) →
      ∀ r : ℝ, 0 < r → ∀ x : M,
      riemannianBallOf g x r ⊆ riemannianBallOf g p 5 →
      (∀ t ∈ Ioc 0 ((δ⁻¹) ^ 2), ∀ y ∈ riemannianBallOf g p (3 * δ⁻¹),
        GaussianLogBoundsAt g n A.kernel.density C t x y) →
      |A.entropy n Cerror (r ^ 2) x - A.entropy n Cerror (2 * r ^ 2) x| ≤ 1 →
      |A.entropy n Cerror (r ^ 2) x - A.entropy n Cerror (2 * r ^ 2) x| ≤
        heatPoissonCorrectionThreshold n C (observationVolumeCoefficient n v) (ε / 4) →
      (∀ s ∈ Icc (r ^ 2) (2 * r ^ 2), ∀ y ∈ riemannianBallOf g x (2 * r),
        |normalizedHeatPotential g n A.kernel.density s x y -
          (riemannianEDistOf g x y).toReal ^ 2| ≤ (ε / 2) * r ^ 2) →
      ∃ h : M → ℝ, IsSharpPoissonRegularization g n δ ε
        (heatPoissonRegularizationConstant n C (observationVolumeCoefficient n v)) r x
        (ENNReal.ofReal |A.entropy n Cerror (r ^ 2) x -
          A.entropy n Cerror (2 * r ^ 2) x|) h := by
  obtain ⟨Cerror, herror, hlocal⟩ := exists_uniform_local_entropy_constant.{u}
    n (by omega) C Ccut hC hCcut
  refine ⟨Cerror, herror, ?_⟩
  intro δ hδ v ε hv hε M _ _ _ _ _ _ _ g hg p A hsmall hRic hvol r hr x hsub
    hlog hη1 hηsmall hmodel
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hdim : Module.finrank ℝ (Euc n) = n := by simp
  have hn' : 2 ≤ Module.finrank ℝ (Euc n) := by simpa using hn
  have hRic' : RicciBoundedBelow g (-((Module.finrank ℝ (Euc n) : ℝ) - 1) * δ ^ 2) := by
    simpa using hRic
  have hsmall' : δ ≤ observationScaleThreshold (Module.finrank ℝ (Euc n)) v := by
    simpa using hsmall
  have hvol' : v * (δ⁻¹) ^ Module.finrank ℝ (Euc n) ≤
      (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p δ⁻¹) := by
    simpa using hvol
  have hgeo := observationScale_geometry g hg hδ hv hr hsmall' hRic' p hvol' hsub
  have hinv : 400 ≤ δ⁻¹ := by
    have hδ400 : δ ≤ 1 / 400 := hsmall.trans (min_le_left _ _)
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hx5 : x ∈ riemannianBallOf g p 5 := by
    apply hsub
    change riemannianEDistOf g x x < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hx : x ∈ riemannianBallOf g p (δ⁻¹ / 2) :=
    (show riemannianEDistOf g p x < ENNReal.ofReal 5 from hx5).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  have htime : 2 * r ^ 2 ≤ (δ⁻¹) ^ 2 := by
    have hupper : r ^ 2 ≤ 100 := by nlinarith only [hr, hgeo.1]
    nlinarith only [hupper, hinv, sq_nonneg (δ⁻¹ - 400)]
  have hT : 0 < (δ⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hδ)
  have hscale : δ ^ 2 * (δ⁻¹) ^ 2 ≤ 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow]
  obtain ⟨_, _, hdrop⟩ := hlocal δ hδ M g hg p A.kernel A.cutoff hRic
    ((δ⁻¹) ^ 2) hT hscale x hx hlog
  let η := |A.entropy n Cerror (r ^ 2) x - A.entropy n Cerror (2 * r ^ 2) x|
  have hbudget : (∫ s in r ^ 2..2 * r ^ 2, 2 * s *
      localizedCorrectedDissipation g (Module.finrank ℝ (Euc n))
        A.kernel.density A.cutoff.value δ s x) ≤ η := by
    have hb := hdrop (r ^ 2) (2 * r ^ 2) (sq_pos_of_pos hr)
      (by nlinarith only [sq_nonneg r]) htime
    simpa only [η, hdim, LocalEntropySetup.entropy]
      using hb.trans (le_abs_self _)
  have hobslog : ∀ s ∈ Icc (r ^ 2) (2 * r ^ 2),
      ∀ y ∈ riemannianBallOf g x (12 * Real.sqrt s),
      GaussianLogBoundsAt g (Module.finrank ℝ (Euc n)) A.kernel.density C s x y := by
    intro s hs y hy
    have hy' : y ∈ riemannianBallOf g p (3 * δ⁻¹) :=
      riemannianBallOf_mono g p (by linarith) ((hgeo.2 s hs).2.1 hy)
    simpa using hlog s ⟨(sq_pos_of_pos hr).trans_le hs.1, hs.2.trans htime⟩ y hy'
  have hmodel' : ∀ s ∈ Icc (r ^ 2) (2 * r ^ 2), ∀ y ∈ riemannianBallOf g x (2 * r),
      |normalizedHeatPotential g (Module.finrank ℝ (Euc n)) A.kernel.density s x y -
        (riemannianEDistOf g x y).toReal ^ 2| ≤ (ε / 2) * r ^ 2 := by simpa using hmodel
  have hsmallη' : η ≤ heatPoissonCorrectionThreshold (Module.finrank ℝ (Euc n)) C
      (observationVolumeCoefficient (Module.finrank ℝ (Euc n)) v) (ε / 4) := by
    simpa only [hdim] using hηsmall
  simpa only [hdim] using
    A.cutoff.exists_sharpPoisson_of_heat_bounds A.kernel hg hn' hδ hC hv hr hε
      hsmall' hRic' hvol' hsub hobslog ⟨abs_nonneg _, hη1⟩ hsmallη' hbudget hmodel'

end CheegerJiangNaber
