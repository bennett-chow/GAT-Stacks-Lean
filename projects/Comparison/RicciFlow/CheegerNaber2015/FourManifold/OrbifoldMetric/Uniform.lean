import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.LocalBounds

/-! Uniform convergence of the original lifted metrics on each compact interior disk. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold InnerProductSpace NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- A common Lipschitz constant on an eventual tail promotes pointwise convergence on a
compact set to uniform convergence along an arbitrary nontrivial filter. -/
theorem tendstoUniformlyOn_of_eventual_lipschitz {X Y I : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {l : Filter I} [NeBot l]
    {K : Set X} (hK : IsCompact K) {F : I → X → Y} {f : X → Y} {C : ℝ≥0}
    (h : ∀ x ∈ K, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hLip : ∀ᶠ i in l, LipschitzOnWith C (F i) K) : TendstoUniformlyOn F f l K := by
  have hL : LipschitzOnWith C f K := LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
    le_of_tendsto ((h x hx).dist (h y hy)) (hLip.mono fun _ hi => hi.dist_le_mul _ hx _ hy)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε/(4*((C:ℝ)+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨T,hTK,hT,hcov⟩ := hK.finite_cover_balls hδ
  have hp (z : X) (hz : z ∈ T) : ∀ᶠ i in l, dist (F i z) (f z) < ε/4 :=
    (tendsto_iff_dist_tendsto_zero.mp (h z (hTK hz))).eventually_lt_const (by positivity)
  filter_upwards [hLip,(eventually_all_finite hT).mpr hp] with i hi hnet x hx
  obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp (hcov hx)
  have hh := (lt_div_iff₀ (by positivity : 0 < 4*((C:ℝ)+1))).mp (mem_ball.mp hxt)
  have h₁ := hL.dist_le_mul _ hx _ (hTK ht)
  have h₂ := hi.dist_le_mul _ hx _ (hTK ht)
  calc
    _ ≤ dist (f x) (f t) + dist (f t) (F i t) + dist (F i t) (F i x) :=
      (dist_triangle (f x) (F i t) (F i x)).trans
        (add_le_add (dist_triangle (f x) (f t) (F i t)) le_rfl)
    _ < ε := by
      rw [dist_comm (f t) (F i t),dist_comm (F i t) (F i x)]
      nlinarith [hnet t ht,dist_nonneg (x:=x) (y:=t)]

variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] {Q : RoundSphereQuotient V 3}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {p : ∀ i, M i} {a : ℕ → ℝ} {b ε : ℝ}
    {P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞}
    {U : Ultrafilter ℕ} {G : V → MetricCoefficients 4}

theorem IsInwardCoefficientLimit.uniformOn_closedBall
    (H : ∀ i, IsInwardQuotientChart (g i) (p i) Q (a i) b ε (P i))
    (ha : Tendsto a atTop (𝓝 0)) (L : IsInwardCoefficientLimit g P U b G)
    (hU : (U : Filter ℕ) ≤ atTop) {x : V} {r : ℝ} (hr : r < ‖x‖) (hb : ‖x‖ + r < b) :
    TendstoUniformlyOn (fun i => pullbackMetricCoefficients (g i) (P i ∘ roundShellCover Q))
      G (U : Filter ℕ) (closedBall x r) := by
  refine tendstoUniformlyOn_of_eventual_lipschitz (isCompact_closedBall _ _) ?_
    (hU (eventually_lipschitz_inward_coefficients H ha hr hb))
  intro z hz
  have hdiff := abs_norm_sub_norm_le z x
  rw [←dist_eq_norm] at hdiff
  exact L z (norm_pos_iff.mp (by linarith [(abs_le.mp hdiff).1,mem_closedBall.mp hz]))
    (by linarith [(abs_le.mp hdiff).2,mem_closedBall.mp hz])

end DifferentialGeometry.FourManifold
