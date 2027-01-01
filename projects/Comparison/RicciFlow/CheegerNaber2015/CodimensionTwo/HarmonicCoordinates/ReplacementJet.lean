import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.PoissonKato
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.ScaledMeanValue
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BoundedSmoothBallHarmonicReplacement

/-! A pointwise first-derivative estimate for harmonic replacements of smooth compact data. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure Integral.L2
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

/-- If the Laplacian of the original smooth data is small throughout a ball, an
actual harmonic replacement has first derivative close to the original one at
the center. The forcing-gradient bound enters only in the admissible radius. -/
theorem exists_harmonic_replacement_with_first_jet_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) (p y : M)
      (f : compactlySupportedSmoothFunctions (𝓡 n) M) {A q r B s d : ℝ},
      0 ≤ A → (∀ x, |f.val x| ≤ A) → 0 ≤ q →
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * q ^ 2) →
      0 < r → 4 * r ≤ (riemannianEDistOf g p y).toReal → 0 ≤ B → 0 < s → 0 ≤ d →
      r ^ 2 * q ^ 2 ≤ 1 → r ^ 2 * (((n - 1 : ℕ) : ℝ) * q ^ 2 + B / s) ≤ 1 →
      (∀ z ∈ riemannianBallOf g p (2 * r), |laplacian (LeviCivita g) g f.val z| ≤ d) →
      (∀ z ∈ riemannianBallOf g p (2 * r),
        Real.sqrt (normGradSqFun g (laplacian (LeviCivita g) g f.val) z) ≤ B) →
      ∃ b : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g p (2 * r)) ∧
        (∀ z ∈ riemannianBallOf g p (2 * r), laplacian (LeviCivita g) g b z = 0) ∧
        Real.sqrt (normGradSqFun g (fun z => f.val z - b z) p) ≤
          C * Real.sqrt (s ^ 2 + 2 * A * d) := by
  obtain ⟨C, hC, hmean⟩ := exists_scaled_mean_value_constant_of_ricci.{u} n hn
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p y f A q r B s d hA hfA hq hRic hr hy hB hs hd hR hκ hΔ hF
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let U := riemannianBallOf g p (2 * r)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hμ : μ U ≠ ⊤ := (ENNReal.toReal_pos_iff.mp
    (riemannianBall_volume_real_pos g hg p (by positivity : 0 < 2 * r))).2.ne
  obtain ⟨_, b, _, hb, _, hbh, _, _, _, hi, henergy⟩ :=
    exists_bounded_smooth_ball_harmonic_replacement g hg (by simpa using hn) p y
      (show 0 < 2 * r by positivity) hq (by linarith)
      (fun z _ v => by simpa only [finrank_euclideanSpace_fin, mul_neg, neg_mul] using hRic z v)
      f hA hfA
  let w := fun z => f.val z - b z
  let e := normGradSqFun g w
  let F := laplacian (LeviCivita g) g f.val
  let Q := fun z => Real.sqrt (s ^ 2 + e z)
  have hw : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ w U := f.val.contMDiff.contMDiffOn.sub hb
  have he : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ e U := contMDiffOn_inner_gradFun g hU hw hw
  have hE (z) : 0 ≤ e z := normGradSqFun_nonneg g w z
  have hsm : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ Q U := by
    intro z hz
    have hpos := add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (hE z)
    exact (Real.contDiffAt_sqrt hpos.ne').contMDiffAt
      |>.comp_contMDiffWithinAt z (contMDiffWithinAt_const.add (he z hz))
  have heq (z) : Q z ^ 2 = s ^ 2 + e z := Real.sq_sqrt (add_nonneg (sq_nonneg _) (hE z))
  have hfun : (fun z => Q z ^ 2) = fun z => s ^ 2 + e z := funext heq
  have hci : IntegrableOn (fun _ : M => s ^ 2) U μ := integrableOn_const hμ
  have hqi : IntegrableOn (fun z => Q z ^ 2) U μ := hfun ▸ hci.add hi
  have hFcont : Continuous F := (contMDiff_laplacian_leviCivita g f.val.contMDiff).continuous
  have hFi : IntegrableOn (fun z => |F z|) U μ := by
    apply Integrable.mono' (g := fun _ : M => d) (integrableOn_const hμ)
      hFcont.abs.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    simpa only [Real.norm_eq_abs, abs_abs] using hΔ z hz
  have hFi' : (∫ z in U, |F z| ∂μ) ≤ μ.real U * d := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact integral_mono_ae hFi (integrableOn_const hμ)
      ((ae_restrict_mem hU.measurableSet).mono hΔ)
  have havg : (∫ z in U, Q z ^ 2 ∂μ) ≤ (s ^ 2 + 2 * A * d) * μ.real U := by
    rw [hfun, integral_add hci hi, setIntegral_const, smul_eq_mul]
    change (∫ z in U, e z ∂μ) ≤ 2 * A * ∫ z in U, |F z| ∂μ at henergy
    nlinarith only [henergy, mul_le_mul_of_nonneg_left hFi' (by positivity : 0 ≤ 2 * A)]
  have hforce (z) (hz : z ∈ U) : laplacian (LeviCivita g) g w z = F z := by
    rw [show w = _ from rfl, laplacian_sub_at_of_contMDiffAt (LeviCivita g) g
      f.val.contMDiff.contMDiffAt (hb.contMDiffAt (hU.mem_nhds hz)), hbh z hz, sub_zero]
  have hQ := hmean M g hg p Q hr hR hκ hRic hsm
    (fun z _ => Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (hE z)))
    (fun z hz => laplacian_regularized_gradient_ge_of_local_poisson g hU hw hforce
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hB hs
      (fun y _ v => by simpa only [neg_mul] using hRic y v) hF hz)
    hqi _ (by positivity) havg
  refine ⟨b, hb, hbh, le_trans (Real.sqrt_le_sqrt ?_) hQ⟩
  change e p ≤ s ^ 2 + e p
  linarith [sq_nonneg s]

end DifferentialGeometry
