import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.SharpTube
import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse
import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.Unrestricted

/-! # A scale-independent packing bound on the original four-manifolds -/
noncomputable section
open Manifold Set Metric MeasureTheory
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius
universe u
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- At each radius below one, a separated family of points having small harmonic radius
has bounded cardinality. The bound is independent of the scale and of the manifold. -/
theorem exists_packing_bound_for_small_harmonic_radius {v : ℝ} (hv : 0 < v) :
    ∃ N : ℕ, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      letI : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
      letI := Manifold.metrizableSpace (𝓡 4) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ (J : Type u) [Fintype J] (x : J → M) (r : ℝ), 0 < r → r ≤ 1 →
        (∀ j, x j ∈ ball p 1) →
        (∀ j, ellipticHarmonicRadius g (1/2) 2 (x j) ≤ ENNReal.ofReal r) →
        (∀ a b, a ≠ b → 2 * r ≤ dist (x a) (x b)) → Fintype.card J ≤ N := by
  obtain ⟨C, hC, HC⟩ := exists_sharp_ellipticHarmonicRadius_tube_constant hv
  let a := Real.exp (-2 * (4 - 1 : ℕ)) / (4 : ℝ) ^ (4 : ℕ)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (a * v))
  refine ⟨N, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvp J _ x r hr hr1 hx hsmall hsep
  classical
  let μ := riemannianVolumeMeasure (𝓡 4) M g
  let U := riemannianBallOf g p 1
  let T := riemannianTube g r (U ∩ {z | ellipticHarmonicRadius g (1/2) 2 z ≤ ENNReal.ofReal r})
  have H : μ T ≤ ENNReal.ofReal C * ENNReal.ofReal (r ^ 4) := HC M g hg p hRic hvp r hr hr1
  have hV : ENNReal.ofReal v ≤ μ U :=
    (ENNReal.ofReal_le_ofReal hvp).trans ENNReal.ofReal_toReal_le
  have hlow : RicciBoundedBelow g (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) :=
    ricciBoundedBelow_of_metricRicci_norm_le g _ (by simpa using hRic)
  have hball (z : M) (s : ℝ) : riemannianBallOf g z s = ball z s :=
    riemannianBallOf_eq_toPseudoMetricSpace_ball g z s
  have hD (j : J) : ENNReal.ofReal ((a * v) * r ^ 4) ≤ μ (ball (x j) r) := by
    have hy : x j ∈ U := by simpa only [U, hball] using hx j
    have HH := volume_ball_lower_of_moving_center g hg p hV hlow hy hr (by linarith : r ≤ 2)
    simpa only [finrank_euclideanSpace_fin, movingCenterVolumeConstant, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (mul_nonneg ha.le hv.le), hball, a] using HH
  have hdis : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint (fun j => ball (x j) r) := by
    intro i _ j _ hij
    exact ball_disjoint_ball (by simpa only [two_mul] using hsep i j hij)
  have hsub : (⋃ j ∈ (Finset.univ : Finset J), ball (x j) r) ⊆ T := by
    refine iUnion₂_subset fun j _ y hy => ⟨x j, ⟨?_, hsmall j⟩, ?_⟩
    · simpa only [U, hball] using hx j
    · simpa only [hball] using hy
  have hsum := (measure_mono (μ := μ) hsub).trans H
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at hsum
  have hnum := (Finset.sum_le_sum (s := Finset.univ) fun j _ => hD j).trans hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hnum
  rw [← ENNReal.ofReal_mul hC.le] at hnum
  have hh := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (pow_nonneg hr.le _)) hnum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc] at hh
  have hcount := (mul_le_mul_iff_left₀ (pow_pos hr 4)).mp hh
  have hlt := ((le_div_iff₀ (mul_pos ha hv)).mpr hcount).trans_lt hN
  exact_mod_cast hlt.le

end DifferentialGeometry.FourManifold
