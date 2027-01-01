/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.RiemannianProjectionDistortion
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.RiemannianLevelProjectionDensity
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.SourceRadialBallApproximation

/-! Closed-ball GH comparison with the actual bounded zero-level product. -/
noncomputable section
open Bundle Manifold Set Metric GromovHausdorff
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

private theorem level_product_proper
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M) :
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    ProperSpace M := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  by_cases hn : Module.finrank ℝ E = 0
  · let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
    infer_instance
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
    let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
    let : T2Space (TangentBundle I M) := inferInstance
    exact hg.properSpace_toPseudoMetricSpace

private theorem level_product_compact
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (T : ℝ) (hT : 0 ≤ T) (f : M → ℝ)
    (hf : ContinuousOn f (riemannianClosedBallOf g o T)) :
    CompactSpace {y : M // y ∈ riemannianClosedBallOf g o T ∧ f y = 0} := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : ProperSpace M := level_product_proper g hg o
  have hs : riemannianClosedBallOf g o T = closedBall o T := by
    ext y
    change edist o y ≤ ENNReal.ofReal T ↔ dist y o ≤ T
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hT, dist_comm]
  have hc : IsClosed (riemannianClosedBallOf g o T) := hs.symm ▸ isClosed_closedBall
  have hz := hf.preimage_isClosed_of_isClosed hc (isClosed_singleton (x := (0 : ℝ)))
  apply isCompact_iff_compactSpace.mp
  exact (hs.symm ▸ isCompact_closedBall o T).of_isClosed_subset hz inter_subset_left

private theorem level_product_paths
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o x : M) :
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    ∃ γ : Path o x, ∀ s t, dist (γ s) (γ t) = dist s t * dist o x := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let D := (riemannianEDistOf g o x).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  obtain ⟨γ, h0, h1, _, hd⟩ := exists_distance_parametrized_minimizer_of_complete g hg o x
  let F : unitInterval → M := fun t => γ (D * (t : ℝ))
  have hmem (t : unitInterval) : D * (t : ℝ) ∈ Icc 0 D :=
    ⟨mul_nonneg hD t.property.1, mul_le_of_le_one_right hD t.property.2⟩
  have hFd (s t : unitInterval) : dist (F s) (F t) = dist s t * dist o x := by
    change (riemannianEDistOf g (γ (D * (s : ℝ))) (γ (D * (t : ℝ)))).toReal = _
    rw [hd _ (hmem s) _ (hmem t), ENNReal.toReal_ofReal (abs_nonneg _)]
    change |D * (s : ℝ) - D * (t : ℝ)| = |(s : ℝ) - (t : ℝ)| * D
    rw [← mul_sub, abs_mul, abs_of_nonneg hD, mul_comm]
  have hLip : LipschitzWith (Real.toNNReal (dist o x)) F := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hFd, Real.coe_toNNReal _ dist_nonneg, mul_comm]
  exact ⟨⟨⟨F, hLip.continuous⟩, by simpa [F] using h0,
    by simpa [F, D] using h1⟩, hFd⟩

/-- Two actual distance approximations and a based bounded zero-level projection
with product-distance error give a based approximation of exact closed balls. The target
is the canonical Euclidean product with the actual zero-level subtype, carrying
its inherited Riemannian distance. Image density and boundary control are proved,
and no geodesic or length-space structure on that zero level is assumed. -/
theorem exists_coordinate_closedBall_level_product_of_projection
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o qMinus qPlus : M) {R ν ε cMinus cPlus : ℝ}
    (hν : 0 ≤ ν) (hνR : 2 * ν ≤ R) (hεR : ε ≤ R)
    (hfarMinus : 3 * R ≤ (riemannianEDistOf g o qMinus).toReal)
    (hfarPlus : 3 * R ≤ (riemannianEDistOf g o qPlus).toReal)
    {f : M → ℝ} (hf0 : f o = 0)
    (hf : ContinuousOn f (riemannianClosedBallOf g o (9 * R)))
    (hcloseMinus : ∀ y ∈ riemannianClosedBallOf g o (3 * R),
      |f y - ((riemannianEDistOf g qMinus y).toReal - cMinus)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianClosedBallOf g o (3 * R),
      |-f y - ((riemannianEDistOf g qPlus y).toReal - cPlus)| ≤ ν)
    (proj : riemannianClosedBallOf g o (3 * R) →
      {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0})
    (hfix : ∀ x : riemannianClosedBallOf g o (3 * R),
      f x = 0 → (proj x : M) = (x : M))
    (herror : ∀ x y : riemannianClosedBallOf g o (3 * R),
      |(riemannianEDistOf g (x : M) (y : M)).toReal -
        Real.sqrt ((f x - f y) ^ 2 +
          (riemannianEDistOf g (proj x : M) (proj y : M)).toReal ^ 2)| ≤ ε) :
    let hR : 0 ≤ R := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν).trans hνR
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    let : ProperSpace M := level_product_proper g hg o
    let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0}
    let : CompactSpace Y := level_product_compact g hg o (9 * R) (by positivity) f hf
    let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, ⟨o, by
      constructor
      · change riemannianEDistOf g o o ≤ _
        rw [riemannianEDistOf_self]
        exact bot_le
      · exact hf0⟩)
    let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR⟩⟩
    let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR⟩⟩
    ∃ F : closedBall o R → closedBall p R,
      F ⟨o, mem_closedBall_self hR⟩ = ⟨p, mem_closedBall_self hR⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3 * ε) ∧
      (∀ y, ∃ x, dist (F x) y ≤
        2 * Real.sqrt ((2 * ν + ε) * (2 * R + 2 * ν + ε)) + 3 * ε) ∧
      ∀ x, |(F x : WithLp 2 (ℝ × Y)).fst - f x| ≤ 2 * ε := by
  classical
  have hR : 0 ≤ R := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν).trans hνR
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : ProperSpace M := level_product_proper g hg o
  let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0}
  let : CompactSpace Y := level_product_compact g hg o (9 * R) (by positivity) f hf
  let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, ⟨o, by
    constructor
    · change riemannianEDistOf g o o ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le
    · exact hf0⟩)
  let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR⟩⟩
  let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR⟩⟩
  have hd (x y : M) : (riemannianEDistOf g x y).toReal = dist x y := rfl
  have hclosed (T : ℝ) (hT : 0 ≤ T) : riemannianClosedBallOf g o T = closedBall o T := by
    ext y
    change edist o y ≤ ENNReal.ofReal T ↔ dist y o ≤ T
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hT, dist_comm]
  have h3 : 0 ≤ 3 * R := by positivity
  let lift : closedBall o (3 * R) → riemannianClosedBallOf g o (3 * R) :=
    fun x => ⟨x, (hclosed _ h3).symm ▸ x.property⟩
  let Φ : closedBall o (3 * R) → WithLp 2 (ℝ × Y) :=
    fun x => WithLp.toLp 2 (f x, proj (lift x))
  have hΦ0 : Φ ⟨o, mem_closedBall_self h3⟩ = p := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · exact hf0
    · apply Subtype.ext
      exact hfix (lift ⟨o, mem_closedBall_self h3⟩) hf0
  have hformula (x y : closedBall o (3 * R)) :
      dist (Φ x) (Φ y) = Real.sqrt ((f x - f y) ^ 2 +
        dist (proj (lift x) : M) (proj (lift y) : M) ^ 2) := by
    have hh := WithLp.prod_dist_sq_eq_of_L2 (Φ x) (Φ y)
    change dist (Φ x) (Φ y) ^ 2 = |f x - f y| ^ 2 +
      dist (proj (lift x) : M) (proj (lift y) : M) ^ 2 at hh
    rw [sq_abs] at hh
    rw [← hh, Real.sqrt_sq dist_nonneg]
  have hΦd (x y : closedBall o (3 * R)) : |dist (Φ x) (Φ y) - dist x y| ≤ ε := by
    rw [hformula, abs_sub_comm]
    exact herror (lift x) (lift y)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hΦd ⟨o, mem_closedBall_self h3⟩
    ⟨o, mem_closedBall_self h3⟩)
  have hden : ∀ z ∈ closedBall p R, ∃ x, dist (Φ x) z ≤
      Real.sqrt ((2 * ν + ε) * (2 * R + 2 * ν + ε)) := by
    intro z hz
    have hzR : dist z p ≤ R := hz
    have ha : |z.fst| ≤ R := by
      have hh := (WithLp.dist_fst_le z p).trans hzR
      change |z.fst - 0| ≤ R at hh
      simpa only [sub_zero] using hh
    have hpo : dist o (z.snd : M) ≤ R := by
      have hh := (WithLp.dist_snd_le z p).trans hzR
      change dist (z.snd : M) o ≤ R at hh
      simpa only [dist_comm] using hh
    let proj₀ : riemannianClosedBallOf g o (3 * R) → {y : M // f y = 0} :=
      fun x => ⟨proj x, (proj x).property.2⟩
    have hf3 : ContinuousOn f (riemannianClosedBallOf g o (3 * R)) :=
      hf.mono (riemannianClosedBallOf_mono g o (by linarith : 3 * R ≤ 9 * R))
    obtain ⟨y, hy, _, hpy⟩ := exists_riemannian_level_preimage_of_product_distance_bound
      g hg o qMinus qPlus (z.snd : M) (a := z.fst) hν hfarMinus hfarPlus
      z.snd.property.2 (by rw [hd]; linarith) hf3 hcloseMinus hclosePlus
      proj₀ hfix herror
    let y₀ : closedBall o (3 * R) := ⟨y, hclosed _ h3 ▸ y.property⟩
    have hlift : lift y₀ = y := Subtype.ext rfl
    have hdist : dist (Φ y₀) z = dist (proj y : M) (z.snd : M) := by
      have hh := WithLp.prod_dist_sq_eq_of_L2 (Φ y₀) z
      change dist (Φ y₀) z ^ 2 = |f y - z.fst| ^ 2 +
        dist (proj (lift y₀) : M) (z.snd : M) ^ 2 at hh
      rw [hlift, hy, sub_self, abs_zero, zero_pow (by decide), zero_add] at hh
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hh
    refine ⟨y₀, hdist.le.trans ?_⟩
    apply (show dist (proj y : M) (z.snd : M) ≤
      Real.sqrt ((2 * ν + ε) * (2 * |z.fst| + 2 * ν + ε)) from hpy).trans
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨F, hF0, hFd, hFden, hFnear⟩ :=
    Metric.exists_closedBall_approximation_near_of_source_radial_geodesics
      o p hR (by linarith) hεR (level_product_paths g hg o) Φ hΦ0 hΦd hden
  refine ⟨F, hF0, hFd, hFden, ?_⟩
  intro x
  exact (WithLp.dist_fst_le (F x : WithLp 2 (ℝ × Y))
    (Φ ⟨x, closedBall_subset_closedBall (by linarith) x.property⟩)).trans (hFnear x)



/-- Two actual distance approximations and a based bounded zero-level projection
with product-distance error give a based approximation of exact closed balls. The target
is the canonical Euclidean product with the actual zero-level subtype, carrying
its inherited Riemannian distance. Image density and boundary control are proved,
and no geodesic or length-space structure on that zero level is assumed. -/
theorem exists_based_closedBall_level_product_of_projection
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o qMinus qPlus : M) {R ν ε cMinus cPlus : ℝ}
    (hν : 0 ≤ ν) (hνR : 2 * ν ≤ R) (hεR : ε ≤ R)
    (hfarMinus : 3 * R ≤ (riemannianEDistOf g o qMinus).toReal)
    (hfarPlus : 3 * R ≤ (riemannianEDistOf g o qPlus).toReal)
    {f : M → ℝ} (hf0 : f o = 0)
    (hf : ContinuousOn f (riemannianClosedBallOf g o (9 * R)))
    (hcloseMinus : ∀ y ∈ riemannianClosedBallOf g o (3 * R),
      |f y - ((riemannianEDistOf g qMinus y).toReal - cMinus)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianClosedBallOf g o (3 * R),
      |-f y - ((riemannianEDistOf g qPlus y).toReal - cPlus)| ≤ ν)
    (proj : riemannianClosedBallOf g o (3 * R) →
      {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0})
    (hfix : ∀ x : riemannianClosedBallOf g o (3 * R),
      f x = 0 → (proj x : M) = (x : M))
    (herror : ∀ x y : riemannianClosedBallOf g o (3 * R),
      |(riemannianEDistOf g (x : M) (y : M)).toReal -
        Real.sqrt ((f x - f y) ^ 2 +
          (riemannianEDistOf g (proj x : M) (proj y : M)).toReal ^ 2)| ≤ ε) :
    let hR : 0 ≤ R := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν).trans hνR
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    let : ProperSpace M := level_product_proper g hg o
    let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0}
    let : CompactSpace Y := level_product_compact g hg o (9 * R) (by positivity) f hf
    let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, ⟨o, by
      constructor
      · change riemannianEDistOf g o o ≤ _
        rw [riemannianEDistOf_self]
        exact bot_le
      · exact hf0⟩)
    let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR⟩⟩
    let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR⟩⟩
    ∃ F : closedBall o R → closedBall p R,
      F ⟨o, mem_closedBall_self hR⟩ = ⟨p, mem_closedBall_self hR⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3 * ε) ∧
      ∀ y, ∃ x, dist (F x) y ≤
        2 * Real.sqrt ((2 * ν + ε) * (2 * R + 2 * ν + ε)) + 3 * ε := by
  obtain ⟨F, hF0, hFd, hFden, _⟩ := exists_coordinate_closedBall_level_product_of_projection
    g hg o qMinus qPlus hν hνR hεR hfarMinus hfarPlus hf0 hf hcloseMinus hclosePlus
    proj hfix herror
  exact ⟨F, hF0, hFd, hFden⟩

/-- Two actual distance approximations and a based bounded zero-level projection
with product-distance error give a GH bound for exact closed balls. The target
is the canonical Euclidean product with the actual zero-level subtype, carrying
its inherited Riemannian distance. Image density and boundary control are proved,
and no geodesic or length-space structure on that zero level is assumed. -/
theorem ghDist_riemannian_closedBall_level_product_le_of_projection
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o qMinus qPlus : M) {R ν ε cMinus cPlus : ℝ}
    (hν : 0 ≤ ν) (hνR : 2 * ν ≤ R) (hεR : ε ≤ R)
    (hfarMinus : 3 * R ≤ (riemannianEDistOf g o qMinus).toReal)
    (hfarPlus : 3 * R ≤ (riemannianEDistOf g o qPlus).toReal)
    {f : M → ℝ} (hf0 : f o = 0)
    (hf : ContinuousOn f (riemannianClosedBallOf g o (9 * R)))
    (hcloseMinus : ∀ y ∈ riemannianClosedBallOf g o (3 * R),
      |f y - ((riemannianEDistOf g qMinus y).toReal - cMinus)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianClosedBallOf g o (3 * R),
      |-f y - ((riemannianEDistOf g qPlus y).toReal - cPlus)| ≤ ν)
    (proj : riemannianClosedBallOf g o (3 * R) →
      {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0})
    (hfix : ∀ x : riemannianClosedBallOf g o (3 * R),
      f x = 0 → (proj x : M) = (x : M))
    (herror : ∀ x y : riemannianClosedBallOf g o (3 * R),
      |(riemannianEDistOf g (x : M) (y : M)).toReal -
        Real.sqrt ((f x - f y) ^ 2 +
          (riemannianEDistOf g (proj x : M) (proj y : M)).toReal ^ 2)| ≤ ε) :
    let hR : 0 ≤ R := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν).trans hνR
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    let : ProperSpace M := level_product_proper g hg o
    let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0}
    let : CompactSpace Y := level_product_compact g hg o (9 * R) (by positivity) f hf
    let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, ⟨o, by
      constructor
      · change riemannianEDistOf g o o ≤ _
        rw [riemannianEDistOf_self]
        exact bot_le
      · exact hf0⟩)
    let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR⟩⟩
    let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR⟩⟩
    ghDist (closedBall o R) (closedBall p R) ≤
      2 * Real.sqrt ((2 * ν + ε) * (2 * R + 2 * ν + ε)) + 9 * ε / 2 := by
  classical
  have hR : 0 ≤ R := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν).trans hνR
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : ProperSpace M := level_product_proper g hg o
  let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0}
  let : CompactSpace Y := level_product_compact g hg o (9 * R) (by positivity) f hf
  let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, ⟨o, by
    constructor
    · change riemannianEDistOf g o o ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le
    · exact hf0⟩)
  let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR⟩⟩
  let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR⟩⟩
  obtain ⟨F, _, hFd, hFden⟩ := exists_based_closedBall_level_product_of_projection
    g hg o qMinus qPlus hν hνR hεR hfarMinus hfarPlus hf0 hf
    hcloseMinus hclosePlus proj hfix herror
  have hh : ghDist (closedBall o R) (closedBall p R) ≤
      0 + (3 * ε) / 2 +
        (2 * Real.sqrt ((2 * ν + ε) * (2 * R + 2 * ν + ε)) + 3 * ε) := by
    apply ghDist_le_of_approx_subsets (s := univ) (fun x => F x.val)
    · intro x
      exact ⟨x, mem_univ _, le_of_eq (dist_self x)⟩
    · intro y
      obtain ⟨x, hx⟩ := hFden y
      exact ⟨⟨x, mem_univ _⟩, (dist_comm y (F x)).trans_le hx⟩
    · intro x y
      change |dist x.val y.val - dist (F x.val) (F y.val)| ≤ 3 * ε
      rw [abs_sub_comm]
      exact hFd x.val y.val
  linarith

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open _root_.MeasureTheory
open scoped ProbabilityTheory
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M] in
private theorem level_product_buffer_continuous
    (g : SmoothRiemannianMetric I M) (o : M) {R : ℝ} (hR : 0 < R)
    {U K₀ : Set M} (hKU : K₀ ⊆ U)
    (hballK : riemannianBallOf g o (9 * (4 * (3 * R))) ⊆ K₀)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ContinuousOn f (riemannianClosedBallOf g o (9 * R)) := by
  apply hf.continuousOn.mono
  intro y hy
  apply hKU (hballK ?_)
  exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))

/-- Small normalized Hessian energy and actual opposite distance approximations
give an explicit based approximation of an actual Riemannian closed ball by the
Euclidean product of the scalar axis and its actual bounded zero level. This
constructs the projection and its image coverage from the geometric inputs. -/
theorem exists_coordinate_closedBall_level_product_of_hessian_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o qMinus qPlus : M)
    {q R ρ ε ν ζ : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ ≤ 3 * R)
    (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hζ : 0 ≤ ζ) (hνR : 2 * ν ≤ R)
    (hfarMinus : 9 * R ≤ (riemannianEDistOf g o qMinus).toReal)
    (hfarPlus : 9 * R ≤ (riemannianEDistOf g o qPlus).toReal)
    {U K₀ : Set M} (hU : IsOpen U) (hK : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hballK : riemannianBallOf g o (9 * (4 * (3 * R))) ⊆ K₀)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * (4 * (3 * R))))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf0 : f o = 0) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hgrad : ∀ y ∈ riemannianBallOf g o (3 * (4 * (3 * R))),
      g.inner y (gradFun g f y) (gradFun g f y) ≤ 1 + ε)
    (hcloseMinus : ∀ y ∈ riemannianBallOf g o (4 * (3 * R)),
      |f y - ((riemannianEDistOf g qMinus y).toReal -
        (riemannianEDistOf g qMinus o).toReal)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianBallOf g o (4 * (3 * R)),
      |-f y - ((riemannianEDistOf g qPlus y).toReal -
        (riemannianEDistOf g qPlus o).toReal)| ≤ ν)
    (henergy : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (9 * (4 * (3 * R)))]) ≤ ζ ^ 2)
    {η : ℝ≥0}
    (hsmall :
      let r := 4 * (3 * R)
      let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
      let J := (V (9 * r) / V r) * (V (2 * r) / V ρ)
      let K := fun s : ℝ => (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * s)) * (2 * s)
      2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < η)
    (herrorSmall :
      let r := 4 * (3 * R)
      let D := 6 * ν + 4 * ρ
      let Q := 2 * (Real.sqrt (1 + ε) * max 1 (2 * r) * η +
        4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε))) +
        16 * r * (2 + ε) * ρ
      Real.sqrt (2 * Q) ≤ R) :
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    let : ProperSpace M := level_product_proper g hg o
    let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0}
    let : CompactSpace Y := level_product_compact g hg o (9 * R) (by positivity) f
      (level_product_buffer_continuous g o hR hKU hballK hf)
    let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, ⟨o, by
      constructor
      · change riemannianEDistOf g o o ≤ _
        rw [riemannianEDistOf_self]
        exact bot_le
      · exact hf0⟩)
    let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR.le⟩⟩
    let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR.le⟩⟩
    let r := 4 * (3 * R)
    let D := 6 * ν + 4 * ρ
    let Q := 2 * (Real.sqrt (1 + ε) * max 1 (2 * r) * η +
      4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε))) +
      16 * r * (2 + ε) * ρ
    let e := Real.sqrt (2 * Q)
    ∃ F : closedBall o R → closedBall p R,
      F ⟨o, mem_closedBall_self hR.le⟩ = ⟨p, mem_closedBall_self hR.le⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3 * e) ∧
      (∀ y, ∃ x, dist (F x) y ≤
        2 * Real.sqrt ((2 * ν + e) * (2 * R + 2 * ν + e)) + 3 * e) ∧
      ∀ x, |(F x : WithLp 2 (ℝ × Y)).fst - f x| ≤ 2 * e := by
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  have hf9 := level_product_buffer_continuous g o hR hKU hballK hf
  have h3 : riemannianClosedBallOf g o (3 * R) ⊆
      riemannianBallOf g o (4 * (3 * R)) := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  obtain ⟨proj, _, hfix, herr⟩ := exists_riemannian_level_projection_with_hessian_distance_bound
    g hg hn o qMinus qPlus hq (by positivity : 0 < 3 * R) hρ hρR hε hν hζ
    (by linarith) (by simpa only [show 3 * (3 * R) = 9 * R by ring] using hfarMinus)
    (by simpa only [show 3 * (3 * R) = 9 * R by ring] using hfarPlus)
    hU hK hKU hballK hRic hf hgrad hcloseMinus hclosePlus henergy hsmall
  have h9 : 3 * (3 * R) = 9 * R := by ring
  let proj₉ : riemannianClosedBallOf g o (3 * R) →
      {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0} :=
    fun x => ⟨proj x, by simpa only [h9] using (proj x).property⟩
  exact exists_coordinate_closedBall_level_product_of_projection
    g hg o qMinus qPlus hν hνR herrorSmall (by linarith) (by linarith)
    hf0 hf9 (fun y hy => hcloseMinus y (h3 hy))
    (fun y hy => hclosePlus y (h3 hy)) proj₉ hfix herr

/-- Small normalized Hessian energy and actual opposite distance approximations
give an explicit based approximation of an actual Riemannian closed ball by the
Euclidean product of the scalar axis and its actual bounded zero level. This
constructs the projection and its image coverage from the geometric inputs. -/
theorem exists_based_closedBall_level_product_of_hessian_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o qMinus qPlus : M)
    {q R ρ ε ν ζ : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ ≤ 3 * R)
    (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hζ : 0 ≤ ζ) (hνR : 2 * ν ≤ R)
    (hfarMinus : 9 * R ≤ (riemannianEDistOf g o qMinus).toReal)
    (hfarPlus : 9 * R ≤ (riemannianEDistOf g o qPlus).toReal)
    {U K₀ : Set M} (hU : IsOpen U) (hK : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hballK : riemannianBallOf g o (9 * (4 * (3 * R))) ⊆ K₀)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * (4 * (3 * R))))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf0 : f o = 0) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hgrad : ∀ y ∈ riemannianBallOf g o (3 * (4 * (3 * R))),
      g.inner y (gradFun g f y) (gradFun g f y) ≤ 1 + ε)
    (hcloseMinus : ∀ y ∈ riemannianBallOf g o (4 * (3 * R)),
      |f y - ((riemannianEDistOf g qMinus y).toReal -
        (riemannianEDistOf g qMinus o).toReal)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianBallOf g o (4 * (3 * R)),
      |-f y - ((riemannianEDistOf g qPlus y).toReal -
        (riemannianEDistOf g qPlus o).toReal)| ≤ ν)
    (henergy : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (9 * (4 * (3 * R)))]) ≤ ζ ^ 2)
    {η : ℝ≥0}
    (hsmall :
      let r := 4 * (3 * R)
      let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
      let J := (V (9 * r) / V r) * (V (2 * r) / V ρ)
      let K := fun s : ℝ => (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * s)) * (2 * s)
      2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < η)
    (herrorSmall :
      let r := 4 * (3 * R)
      let D := 6 * ν + 4 * ρ
      let Q := 2 * (Real.sqrt (1 + ε) * max 1 (2 * r) * η +
        4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε))) +
        16 * r * (2 + ε) * ρ
      Real.sqrt (2 * Q) ≤ R) :
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    let : ProperSpace M := level_product_proper g hg o
    let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0}
    let : CompactSpace Y := level_product_compact g hg o (9 * R) (by positivity) f
      (level_product_buffer_continuous g o hR hKU hballK hf)
    let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, ⟨o, by
      constructor
      · change riemannianEDistOf g o o ≤ _
        rw [riemannianEDistOf_self]
        exact bot_le
      · exact hf0⟩)
    let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR.le⟩⟩
    let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR.le⟩⟩
    let r := 4 * (3 * R)
    let D := 6 * ν + 4 * ρ
    let Q := 2 * (Real.sqrt (1 + ε) * max 1 (2 * r) * η +
      4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε))) +
      16 * r * (2 + ε) * ρ
    let e := Real.sqrt (2 * Q)
    ∃ F : closedBall o R → closedBall p R,
      F ⟨o, mem_closedBall_self hR.le⟩ = ⟨p, mem_closedBall_self hR.le⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3 * e) ∧
      ∀ y, ∃ x, dist (F x) y ≤
        2 * Real.sqrt ((2 * ν + e) * (2 * R + 2 * ν + e)) + 3 * e := by
  obtain ⟨F, hF0, hFd, hFden, _⟩ := exists_coordinate_closedBall_level_product_of_hessian_energy
    g hg hn o qMinus qPlus hq hR hρ hρR hε hν hζ hνR hfarMinus hfarPlus
    hU hK hKU hballK hRic hf0 hf hgrad hcloseMinus hclosePlus henergy hsmall herrorSmall
  exact ⟨F, hF0, hFd, hFden⟩

/-- Small normalized Hessian energy and actual opposite distance approximations
give an explicit GH comparison of an actual Riemannian closed ball with the
Euclidean product of the scalar axis and its actual bounded zero level. This
constructs the projection and its image coverage from the geometric inputs. -/
theorem ghDist_riemannian_closedBall_level_product_le_of_hessian_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o qMinus qPlus : M)
    {q R ρ ε ν ζ : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ ≤ 3 * R)
    (hε : 0 ≤ ε) (hν : 0 ≤ ν) (hζ : 0 ≤ ζ) (hνR : 2 * ν ≤ R)
    (hfarMinus : 9 * R ≤ (riemannianEDistOf g o qMinus).toReal)
    (hfarPlus : 9 * R ≤ (riemannianEDistOf g o qPlus).toReal)
    {U K₀ : Set M} (hU : IsOpen U) (hK : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hballK : riemannianBallOf g o (9 * (4 * (3 * R))) ⊆ K₀)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * (4 * (3 * R))))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf0 : f o = 0) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hgrad : ∀ y ∈ riemannianBallOf g o (3 * (4 * (3 * R))),
      g.inner y (gradFun g f y) (gradFun g f y) ≤ 1 + ε)
    (hcloseMinus : ∀ y ∈ riemannianBallOf g o (4 * (3 * R)),
      |f y - ((riemannianEDistOf g qMinus y).toReal -
        (riemannianEDistOf g qMinus o).toReal)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianBallOf g o (4 * (3 * R)),
      |-f y - ((riemannianEDistOf g qPlus y).toReal -
        (riemannianEDistOf g qPlus o).toReal)| ≤ ν)
    (henergy : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (9 * (4 * (3 * R)))]) ≤ ζ ^ 2)
    {η : ℝ≥0}
    (hsmall :
      let r := 4 * (3 * R)
      let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
      let J := (V (9 * r) / V r) * (V (2 * r) / V ρ)
      let K := fun s : ℝ => (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * s)) * (2 * s)
      2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < η)
    (herrorSmall :
      let r := 4 * (3 * R)
      let D := 6 * ν + 4 * ρ
      let Q := 2 * (Real.sqrt (1 + ε) * max 1 (2 * r) * η +
        4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε))) +
        16 * r * (2 + ε) * ρ
      Real.sqrt (2 * Q) ≤ R) :
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    let : ProperSpace M := level_product_proper g hg o
    let Y := {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0}
    let : CompactSpace Y := level_product_compact g hg o (9 * R) (by positivity) f
      (level_product_buffer_continuous g o hR hKU hballK hf)
    let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, ⟨o, by
      constructor
      · change riemannianEDistOf g o o ≤ _
        rw [riemannianEDistOf_self]
        exact bot_le
      · exact hf0⟩)
    let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR.le⟩⟩
    let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR.le⟩⟩
    let r := 4 * (3 * R)
    let D := 6 * ν + 4 * ρ
    let Q := 2 * (Real.sqrt (1 + ε) * max 1 (2 * r) * η +
      4 * r * Real.sqrt (4 * r * D + 4 * r ^ 2 * ε * (1 + ε))) +
      16 * r * (2 + ε) * ρ
    let e := Real.sqrt (2 * Q)
    ghDist (closedBall o R) (closedBall p R) ≤
      2 * Real.sqrt ((2 * ν + e) * (2 * R + 2 * ν + e)) + 9 * e / 2 := by
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  have hf9 := level_product_buffer_continuous g o hR hKU hballK hf
  have h3 : riemannianClosedBallOf g o (3 * R) ⊆
      riemannianBallOf g o (4 * (3 * R)) := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  obtain ⟨proj, _, hfix, herr⟩ := exists_riemannian_level_projection_with_hessian_distance_bound
    g hg hn o qMinus qPlus hq (by positivity : 0 < 3 * R) hρ hρR hε hν hζ
    (by linarith) (by simpa only [show 3 * (3 * R) = 9 * R by ring] using hfarMinus)
    (by simpa only [show 3 * (3 * R) = 9 * R by ring] using hfarPlus)
    hU hK hKU hballK hRic hf hgrad hcloseMinus hclosePlus henergy hsmall
  have h9 : 3 * (3 * R) = 9 * R := by ring
  let proj₉ : riemannianClosedBallOf g o (3 * R) →
      {y : M // y ∈ riemannianClosedBallOf g o (9 * R) ∧ f y = 0} :=
    fun x => ⟨proj x, by simpa only [h9] using (proj x).property⟩
  exact ghDist_riemannian_closedBall_level_product_le_of_projection
    g hg o qMinus qPlus hν hνR herrorSmall (by linarith) (by linarith)
    hf0 hf9 (fun y hy => hcloseMinus y (h3 hy))
    (fun y hy => hclosePlus y (h3 hy)) proj₉ hfix herr
end DifferentialGeometry
