import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalRicciGeometricMeanValue
import RicciFlow.CheegerNaber2015.VolumeScales.Geometry
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio

/-! A center estimate in terms of the normalized second moment on the original two-ball. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Analysis Analysis.Parabolic.Moser Geometry.Operator Geometry.Connection Geometry.Riemannian
  Integral.Measure Geometry.Riemannian.VolumeComparison
universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

/-- A positive smooth subsolution of Δf≥−f has a dimension-only center bound
by its L² average on B₂. The volume comparison uses the same original metric. -/
theorem exists_unit_mean_value_constant_of_ricci (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) (p : M) (f : M → ℝ),
      ricciBoundedBelowOn g (riemannianBallOf g p 2) (-((n - 1 : ℕ) : ℝ)) →
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g p 2) →
      (∀ z ∈ riemannianBallOf g p 2, 0 < f z) →
      (∀ z ∈ riemannianBallOf g p 2, -f z ≤ laplacian (LeviCivita g) g f z) →
      IntegrableOn (fun z => f z ^ 2) (riemannianBallOf g p 2) (riemannianVolumeMeasure (𝓡 n) M g) →
      ∀ η : ℝ, 0 ≤ η → (∫ z in riemannianBallOf g p 2, f z ^ 2 ∂riemannianVolumeMeasure (𝓡 n) M g)
        ≤ η * (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 2) →
      f p ≤ C * Real.sqrt η := by
  let a := Real.exp (-(1 * ((n - 1 : ℕ) : ℝ) * 2)) * ((1 / 2 : ℝ) / (2 * 2)) ^ n
  have ha : 0 < a := by dsimp only [a]; positivity
  let K := ricciMoserMeanValueBound n (1 / 4) (1 / 2) 1
    (2 * (localRicciSobolevBound n (1 / 60)) ^ 2)
  refine ⟨(|K| + 1) * Real.sqrt a⁻¹,
    mul_pos (by positivity) (Real.sqrt_pos.mpr (inv_pos.mpr ha)), ?_⟩
  intro M _ _ _ _ _ _ _ g hg p f hRic hf hpos hΔ hint η hη hmass
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let V := μ.real (riemannianBallOf g p (1 / 2))
  let V2 := μ.real (riemannianBallOf g p 2)
  have hV : 0 < V := riemannianBall_volume_real_pos g hg p (by norm_num)
  have hV2 : 0 < V2 := riemannianBall_volume_real_pos g hg p (by norm_num)
  have hc := riemannianBallOf_volume_ratio_ge_of_ricci_lower g hg p (q := 1)
    (r := 1 / 2) (R := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx v => by simpa using hRic x hx v)
  have hc' : ENNReal.ofReal a * μ (riemannianBallOf g p 2) ≤ μ (riemannianBallOf g p (1 / 2)) := by
    simpa only [μ, a, finrank_euclideanSpace_fin] using hc
  have hreal := ENNReal.toReal_mono (ENNReal.toReal_pos_iff.mp hV).2.ne hc'
  change _ ≤ V at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at hreal
  change a * V2 ≤ V at hreal
  have hcoef : V2 ≤ a⁻¹ * V := by
    rwa [inv_mul_eq_div, le_div_iff₀ ha, mul_comm]
  let I := ∫ z in riemannianClosedBallOf g p (1 / 2), f z ^ 2 ∂μ
  have hI : I ≤ η * V2 := by
    apply le_trans _ hmass
    apply setIntegral_mono_set hint (ae_of_all _ fun z => sq_nonneg (f z))
    exact ae_of_all _ (fun z hz => (show riemannianEDistOf g p z ≤ ENNReal.ofReal (1 / 2) from hz)
      |>.trans_lt (by norm_num : ENNReal.ofReal (1 / 2) < ENNReal.ofReal 2))
  have hrat : I / V ≤ a⁻¹ * η := by
    apply (div_le_iff₀ hV).mpr
    calc
      _ ≤ η * (a⁻¹ * V) := hI.trans (mul_le_mul_of_nonneg_left hcoef hη)
      _ = _ := by ring
  have hm := le_sqrt_normalized_integral_sq_of_local_ricci g hg (by simpa using hn) p
    (a := 1 / 4) (b := 1 / 2) (κ := 1)
    (by norm_num) (by norm_num) le_rfl zero_le_one (by simpa using hRic) hf hpos
    (fun z hz => by simpa using hΔ z hz) p (by
      change riemannianEDistOf g p p < ENNReal.ofReal (1 / 4)
      rw [riemannianEDistOf_self]; norm_num)
  simp only [finrank_euclideanSpace_fin, ← Real.sqrt_eq_rpow] at hm
  change f p ≤ K * Real.sqrt (I / V) at hm
  calc
    _ ≤ (|K| + 1) * Real.sqrt (I / V) :=
      hm.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (Real.sqrt_nonneg _))
    _ ≤ (|K| + 1) * Real.sqrt (a⁻¹ * η) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrat) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (inv_nonneg.mpr ha.le), mul_assoc]

end DifferentialGeometry
