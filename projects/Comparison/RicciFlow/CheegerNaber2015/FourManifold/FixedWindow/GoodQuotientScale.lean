import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Original
import RicciFlow.CheegerNaber2015.Stratification.VolumeEnergy

/-! # A uniformly bounded depth suffices to find a genuine round quotient observation -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Geometry.Curvature Tensor0SBundle
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3 + 1) := ⟨by simp⟩

/-- Disjoint successive multiplicative windows of breadth L have a small drop at a finite,
uniformly bounded depth whenever the profile starts below C and stays nonnegative. -/
theorem exists_good_multiplicative_window {s L C η : ℝ} (hs : 0 < s) (hL : 1 ≤ L)
    (hη : 0 < η) : ∃ b > (0 : ℝ), ∀ P : ℝ → ℝ, P (L*s) ≤ C → (∀ r > 0, 0 ≤ P r) →
      ∃ r, b ≤ r ∧ r ≤ s ∧ P (L*r) - P (r/L) ≤ η := by
  have hLp := zero_lt_one.trans_le hL
  let a := L⁻¹ ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hLp.le) ((inv_le_one₀ hLp).mpr hL)
  let r (j : ℕ) := a ^ j * s
  obtain ⟨N,hN⟩ := exists_nat_gt (C/η)
  have hNp : C < (N : ℝ)*η := (div_lt_iff₀ hη).mp hN
  have hr j : 0 < r j := by dsimp [r]; positivity
  have hmono : Antitone r := fun i j hij => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ha.le ha₁ hij) hs.le
  refine ⟨r N, hr N, ?_⟩
  intro P hP hnon
  by_contra! hbad
  have hg (j : ℕ) (hj : j < N) : η < P (L*r j) - P (L*r (j+1)) := by
    have he : L * r (j+1) = r j / L := by dsimp [r,a]; rw [pow_succ]; field_simp
    rw [he]
    exact hbad _ (hmono hj.le) (by simpa [r] using hmono (Nat.zero_le j))
  have hsum : ∀ k ≤ N, (k:ℝ)*η ≤ P (L*s) - P (L*r k) := by
    intro k hk
    induction k with
    | zero => simp [r]
    | succ k ih =>
      have h := ih (by omega)
      have hh := hg k (by omega)
      push_cast
      linarith
  have hzero := hnon (L*r N) (mul_pos hLp (hr N))
  linarith [hsum N le_rfl]

/-- At each original point of a noncollapsed four-ball there is a scale between b and A
with a based approximation on the radius-two ball to some genuine Euclidean quotient.
The lower bound b is uniform in the manifold, center, and its number of exceptional scales. -/
theorem exists_uniform_round_quotient_scale {v A ε : ℝ} (hv : 0 < v) (hA : 0 < A) (hε : 0 < ε) :
    ∃ b > (0 : ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∃ (s : ℝ) (hs : 0 < s), b ≤ s ∧ s ≤ A ∧ s ≤ 1 ∧
        ∃ Q : RoundSphereQuotient.{0,0} E 3, HasRoundQuotientApproximation
          (scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g)
          (hg.scaleMetric _ _) x Q 2 ε := by
  obtain ⟨_, _, H⟩ := exists_finite_quotient_approximations_of_pinched_volume_window hv
  obtain ⟨L,η,t,hL,hη,ht,hh⟩ := H 2 (by norm_num) ε hε
  have hLp := zero_lt_one.trans_le hL
  let s := min A (min 1 (min t L⁻¹))
  have hs : 0 < s := lt_min hA (lt_min zero_lt_one (lt_min ht (inv_pos.mpr hLp)))
  have hsA : s ≤ A := min_le_left ..
  have hs₁ : s ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hst : s ≤ t := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hsL : s ≤ L⁻¹ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  let C := Real.log (modelVolume (-1) 4 2 / v)
  obtain ⟨b,hb,W⟩ := exists_good_multiplicative_window (C := C) hs hL hη
  refine ⟨b,hb,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  intro p hvol x hx
  have hlower : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-1)) :=
    by simpa using ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic
  have htwo : L*s ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hsL hLp.le
    rw [mul_inv_cancel₀ hLp.ne'] at h
    linarith
  have hC := logVolumeRatio_le_log_model_div_noncollapse g hg zero_le_one hv hlower p hvol hx
    (mul_pos hLp hs) htwo
  obtain ⟨r,hbr,hrs,hr⟩ := W (logVolumeRatio g 1 x) (by simpa [C] using hC)
    (fun z hz => logVolumeRatio_nonneg g hg zero_le_one hlower x hz)
  have hrp := hb.trans_le hbr
  obtain ⟨Q,_,hQ⟩ := hh M g hg hRic p hvol x hx r hrp (hrs.trans hst) hr
  exact ⟨r,hrp,hbr,hrs.trans hsA,hrs.trans hs₁,Q,hQ⟩

end DifferentialGeometry.FourManifold
