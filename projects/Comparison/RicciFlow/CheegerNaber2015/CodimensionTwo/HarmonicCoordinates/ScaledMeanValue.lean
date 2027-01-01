import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.UnitMeanValue
import RicciFlow.CheegerNaber2015.CodimensionTwo.Selection.Restriction
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Curvature.RicciLowerScaling
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.UnitBallGeometricEnergyExcess

/-! Scaling the geometric mean-value estimate on the same original ball. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

/-- An L² mean-value estimate on any sufficiently small ball for Ricci curvature
and zeroth-order potential with bounded scale-invariant size. -/
theorem exists_scaled_mean_value_constant_of_ricci (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) (p : M) (f : M → ℝ)
      {r K κ : ℝ}, 0 < r → r ^ 2 * K ≤ 1 → r ^ 2 * κ ≤ 1 →
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * K) →
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g p (2 * r)) →
      (∀ z ∈ riemannianBallOf g p (2 * r), 0 < f z) →
      (∀ z ∈ riemannianBallOf g p (2 * r), -κ * f z ≤ laplacian (LeviCivita g) g f z) →
      IntegrableOn (fun z => f z ^ 2) (riemannianBallOf g p (2 * r))
        (riemannianVolumeMeasure (𝓡 n) M g) →
      ∀ η : ℝ, 0 ≤ η → (∫ z in riemannianBallOf g p (2 * r), f z ^ 2
        ∂riemannianVolumeMeasure (𝓡 n) M g)
        ≤ η * (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p (2 * r)) →
      f p ≤ C * Real.sqrt η := by
  obtain ⟨C, hC, hunit⟩ := exists_unit_mean_value_constant_of_ricci.{u} n hn
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p f r K κ hr hK hκ hRic hf hpos hΔ hint η hη hmass
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let c := r⁻¹ ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
  have hinv : c⁻¹ = r ^ 2 := by simp [c]
  let g' := scaleMetric c hc g
  have hball : riemannianBallOf g' p 2 = riemannianBallOf g p (2 * r) := by
    have hh := riemannianBallOf_scaleMetric c hc g p (2 * r)
    rwa [show Real.sqrt c = r⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hr.le),
      show r⁻¹ * (2 * r) = 2 by field_simp] at hh
  have hRic' := hRic.scaleMetric c hc
  rw [div_eq_mul_inv, hinv, show -((n - 1 : ℕ) : ℝ) * K * r ^ 2 =
    -((n - 1 : ℕ) : ℝ) * (r ^ 2 * K) by ring] at hRic'
  have hR1 := hRic'.weaken_dimension_tolerance hK
  let W := ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ (Euc n)
  have hW : W ≠ ⊤ := by dsimp [W]; finiteness
  have hvol : riemannianVolumeMeasure (𝓡 n) M g' = W • riemannianVolumeMeasure (𝓡 n) M g :=
    volume_scaleMetric c hc g
  refine hunit M g' (hg.scaleMetric c hc) p f (fun z _ v => by simpa only [mul_one] using hR1 z v)
    (hball ▸ hf) (hball ▸ hpos) ?_ ?_ η hη ?_
  · intro z hz
    rw [hball] at hz
    have hreg := hf.contMDiffAt ((isOpen_lt (continuous_riemannianEDist g p)
      continuous_const).mem_nhds hz)
    change _ ≤ laplacian (LeviCivita (scaleMetric c hc g)) (scaleMetric c hc g) f z
    have hcconn : LeviCivita (scaleMetric c hc g) = LeviCivita g := lcConn_scaleMetric c hc g
    rw [hcconn, laplacian_scaleMetric c hc (LeviCivita g) g
      ((gradientFun_contMDiffAt g hreg).mdifferentiableAt (by simp)), hinv]
    have h := mul_le_mul_of_nonneg_left (hΔ z hz) (sq_nonneg r)
    nlinarith only [h, mul_le_mul_of_nonneg_right hκ (hpos z hz).le]
  · rw [hball, hvol, IntegrableOn, Measure.restrict_smul]
    exact hint.smul_measure hW
  · rw [hball, hvol, Measure.restrict_smul, integral_smul_measure,
      measureReal_ennreal_smul_apply, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hmass (ENNReal.toReal_nonneg (a := W))]

end DifferentialGeometry
