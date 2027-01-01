/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.EntropyBudget
import RicciFlow.CheegerJiangNaber.Entropy.ConstructedCutoff
import RicciFlow.CheegerJiangNaber.Heat.EstimatesContract

/-! One common entropy setup from the open complete Gaussian estimates and
actual curvature-scale noncollapse. The same kernel and geometrically
constructed cutoff serve every tested source ball and requested error. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure
universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Conditional on the complete Gaussian theorem, source noncollapse constructs
one actual kernel and cutoff before every tested scale and center. All five
Poisson outputs then use the same actual entropy drop. The small-drop and
preliminary cone-distance inputs are retained explicitly. -/
theorem exists_common_setup_sharpPoisson_of_heatEstimates (n : ℕ) (hn : 2 ≤ n)
    (v : ℝ) (hv : 0 < v)
    (hheat : GaussianHeatKernelEstimates.{u} n (observationVolumeCoefficient n v) 2) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ Cerror : ℝ, 0 < Cerror ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
      (letI : MeasurableSpace M := borel M
       letI : BorelSpace M := ⟨rfl⟩
       v * (δ⁻¹) ^ n ≤ (riemannianVolumeMeasure (𝓡 n) M g).real
         (riemannianBallOf g p δ⁻¹)) →
      ∃ A : LocalEntropySetup g p δ (entropyCutoffConstant n),
        (∀ t ∈ Ioc 0 ((δ⁻¹) ^ 2), ∀ x ∈ riemannianBallOf g p (δ⁻¹ / 2),
          ∀ y ∈ riemannianBallOf g p (3 * δ⁻¹),
            GaussianLogBoundsAt g n A.kernel.density Cg t x y) ∧
        ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∀ x : M,
        riemannianBallOf g x r ⊆ riemannianBallOf g p 5 →
        |A.entropy n Cerror (r ^ 2) x - A.entropy n Cerror (2 * r ^ 2) x| ≤ 1 →
        |A.entropy n Cerror (r ^ 2) x - A.entropy n Cerror (2 * r ^ 2) x| ≤
          heatPoissonCorrectionThreshold n Cg (observationVolumeCoefficient n v) (ε / 4) →
        (∀ s ∈ Icc (r ^ 2) (2 * r ^ 2), ∀ y ∈ riemannianBallOf g x (2 * r),
          |normalizedHeatPotential g n A.kernel.density s x y -
            (riemannianEDistOf g x y).toReal ^ 2| ≤ (ε / 2) * r ^ 2) →
        ∃ h : M → ℝ, IsSharpPoissonRegularization g n δ ε
          (heatPoissonRegularizationConstant n Cg (observationVolumeCoefficient n v)) r x
          (ENNReal.ofReal |A.entropy n Cerror (r ^ 2) x -
            A.entropy n Cerror (2 * r ^ 2) x|) h := by
  obtain ⟨Cg, hCg, hK⟩ := hheat
  obtain ⟨Cerror, herror, hPoisson⟩ := exists_sharpPoisson_entropy_constant.{u}
    n hn Cg (entropyCutoffConstant n) hCg.le (entropyCutoffConstant_pos (by omega)).le
  refine ⟨Cg, hCg, Cerror, herror, observationScaleThreshold n v,
    observationScaleThreshold_pos n hv, ?_⟩
  intro δ hδ hsmall M _ _ _ _ _ _ _ g hg p hRic hvol
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hn' : 2 ≤ Module.finrank ℝ (Euc n) := by simpa using hn
  have hRic' : RicciBoundedBelow g
      (-((Module.finrank ℝ (Euc n) : ℝ) - 1) * δ ^ 2) := by simpa using hRic
  have hRicNat : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ ^ 2) := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using hRic
  have hvol' : v * (δ⁻¹) ^ Module.finrank ℝ (Euc n) ≤
      (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p δ⁻¹) := by
    simpa using hvol
  have hAll : ∀ r : ℝ, 0 < r → r ≤ δ⁻¹ →
      observationVolumeCoefficient n v * r ^ n ≤
        (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p r) := by
    intro r hr hrδ
    have hd : riemannianEDistOf g p p ≤ ENNReal.ofReal δ⁻¹ := by
      rw [riemannianEDistOf_self]; exact bot_le
    have hb := ball_volume_lower_of_curvature_scale_noncollapse g hg hδ hv.le
      hRic' p p hd hvol' hr (hrδ.trans (by linarith [inv_pos.mpr hδ]))
    simpa [observationVolumeCoefficient] using hb
  obtain ⟨K, hKg⟩ := hK δ hδ M g p hg hRicNat hAll
  let φ : EntropyCutoff g p δ (entropyCutoffConstant n) := by
    simpa using constructedEntropyCutoff g hg hn' p hδ hRic'
  let A : LocalEntropySetup g p δ (entropyCutoffConstant n) := ⟨K, φ⟩
  have hlog : ∀ t ∈ Ioc 0 ((δ⁻¹) ^ 2), ∀ x ∈ riemannianBallOf g p (δ⁻¹ / 2),
      ∀ y ∈ riemannianBallOf g p (3 * δ⁻¹),
        GaussianLogBoundsAt g n A.kernel.density Cg t x y := by
    intro t ht x hx y hy
    have hi : 0 < δ⁻¹ := inv_pos.mpr hδ
    have hx10 := riemannianBallOf_mono g p (by linarith : δ⁻¹ / 2 ≤ 10 * δ⁻¹) hx
    have hy10 := riemannianBallOf_mono g p (by linarith : 3 * δ⁻¹ ≤ 10 * δ⁻¹) hy
    obtain ⟨⟨hlo, hup⟩, hgrad, hlaplo, hlapup⟩ :=
      hKg t ht.1 (by nlinarith only [ht.2, sq_nonneg δ⁻¹]) x hx10 y hy10
    constructor
    · simpa only [show (4 : ℝ) + 2 = 6 by norm_num] using hlo
    · simpa only [show (4 : ℝ) - 2 = 2 by norm_num] using hup
    · simpa only [show (4 : ℝ) - 2 = 2 by norm_num, normGradSqFun_def] using hgrad
    · simpa only [show (4 : ℝ) + 2 = 6 by norm_num] using hlaplo
    · simpa only [show (4 : ℝ) - 2 = 2 by norm_num] using hlapup
  refine ⟨A, hlog, ?_⟩
  intro ε hε r hr x hsub hη1 hηsmall hmodel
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
    riemannianBallOf_mono g p (by linarith) hx5
  exact hPoisson δ hδ v ε hv hε M g hg p A hsmall hRic hvol r hr x hsub
    (fun t ht y hy => hlog t ht x hx y hy) hη1 hηsmall hmodel

end CheegerJiangNaber
