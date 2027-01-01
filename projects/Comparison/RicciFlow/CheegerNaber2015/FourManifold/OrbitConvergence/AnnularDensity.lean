import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.EuclideanLocalBall
import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.VolumeCriterion

/-! # Original-volume lower density off the vertex of a flat quotient limit in §8.53 -/
noncomputable section
open Set Metric Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation "V" => EuclideanSpace ℝ (Fin 4)
universe u

/-- Any density strictly below the Euclidean density holds eventually at every original
center in a fixed annulus. The radius threshold is uniform in the smooth sequence. -/
theorem exists_uniform_annular_lower_volume_radius
    (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Fintype Γ]
    (hfree : ∀ A : Γ, A ≠ 1 → ∀ x : V, A.val x = x → x = 0)
    {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (hcω : c < euclideanUnitBallVolume 4) :
    ∃ s₀ > (0 : ℝ), ∀ s, 0 < s → s ≤ s₀ → ∀ (M : ℕ → Type u)
      [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)]
      [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 4) (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (_ : ∀ i, RiemannianMetricComplete (g i))
      (p : ∀ i, M i), (∀ d : ℝ, 0 < d → ∀ᶠ i in atTop,
        RicciBoundedBelow (g i) (((4 - 1 : ℕ) : ℝ) * (-d))) →
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 4) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      TendstoPointedGromovHausdorff M p (orbitProjection Γ 0) →
        ∀ᶠ i in atTop, ∀ x : M i, t ≤ dist x (p i) → dist x (p i) ≤ 2 →
          ENNReal.ofReal (c * s ^ 4) ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
            (riemannianBallOf (g i) x s) := by
  classical
  obtain ⟨R, hR, d, hd, hd₁, H⟩ := exists_euclidean_ball_volume_criterion.{u} hc hcω
  have hRp : 0 < R := zero_lt_one.trans hR
  have hN : 0 < (Fintype.card Γ : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨t / (8 * R * (Fintype.card Γ : ℝ)), by positivity, ?_⟩
  intro s hs hsmall M _ _ _ _ _ _ _ g hg p hRic
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ProperSpace (euclideanOrbitSpace Γ) := properSpace_euclideanOrbitSpace Γ
  intro hlim
  by_contra hno
  obtain ⟨φ, hφ, hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hno)
  push Not at hfail
  choose x hxnear hxfar hbad using hfail
  have hseq := hlim.comp hφ.tendsto_atTop
  obtain ⟨σ, y, hσ, hy, _, hcenter⟩ := hseq.exists_subseq_at_annular_points
    (q := x) (fun i => ⟨hxnear i, hxfar i⟩)
  let ε := d * s / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεR : ε < R * s := by
    have hh := mul_le_mul_of_nonneg_right hd₁ hs.le
    have hh' := mul_lt_mul_of_pos_right hR hs
    dsimp [ε]
    linarith
  have hrad : 4 * (2 * (R * s)) * (Fintype.card Γ : ℝ) ≤ dist y (orbitProjection Γ 0) := by
    apply le_trans _ hy
    have hh := (le_div_iff₀ (show 0 < 8 * R * (Fintype.card Γ : ℝ) by positivity)).mp hsmall
    convert hh using 1
    ring
  have hmodel := hasOpenBallApproximation_of_orbit_interior Γ hfree
    (by positivity : 0 < 2 * (R * s))
    hε.le hrad
  have hnear := hcenter.eventually_hasOpenBallApproximation (by positivity : 0 < 2 * (R * s)) hε
  have hcurv := (hφ.comp hσ).tendsto_atTop.eventually (hRic (d / s ^ 2) (by positivity))
  obtain ⟨i, hi, hRic'⟩ := (hnear.and hcurv).exists
  have hA := hi.comp (mul_pos hRp hs) hε hεR hmodel
  have he : 4 * ε = d * s := by dsimp [ε]; ring
  rw [he] at hA
  apply (hbad (σ i)).not_ge
  apply H _ (g (φ (σ i))) (hg (φ (σ i))) (x (σ i)) s hs _ hA
  rw [show -3 * d / s ^ 2 = (((4 - 1 : ℕ) : ℝ) * (-(d / s ^ 2))) by norm_num; ring]
  exact hRic'

end DifferentialGeometry.FourManifold
