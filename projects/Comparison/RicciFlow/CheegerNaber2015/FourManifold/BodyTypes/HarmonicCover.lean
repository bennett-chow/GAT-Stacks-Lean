import RicciFlow.CheegerNaber2015.FourManifold.BoundedSingularSet.BallNets
import RicciFlow.CheegerNaber2015.HarmonicRadius.IntrinsicScale

/-! A uniformly finite, buffered harmonic atlas from the original four-dimensional body data. -/
noncomputable section
open Set Metric Filter Manifold Function
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Convert a net on an ambient ball to one with centers on an arbitrary marked subset. -/
theorem exists_subset_centered_net {X : Type*} [MetricSpace X] (p : X) {R s : ℝ} {N : ℕ}
    {K : Set X} (hK : K ⊆ closedBall p R) (h : HasBallNet p R s N) :
    ∃ T : Finset K, T.card ≤ N ∧ ∀ y ∈ K, ∃ z ∈ T, dist y (z : X) < 2*s := by
  classical
  obtain ⟨F,hN,hnet⟩ := h
  let T := F.filter (fun t => ∃ x : K, dist (x : X) t.val < s)
  have hT (t : T) : ∃ x : K, dist (x : X) t.val.val < s := (Finset.mem_filter.mp t.property).2
  let z (t : T) := (hT t).choose
  refine ⟨T.attach.image z,(Finset.card_image_le.trans ?_).trans hN,fun y hy => ?_⟩
  · rw [Finset.card_attach]
    exact Finset.card_filter_le _ _
  obtain ⟨t,ht,hd⟩ := hnet ⟨y,hK hy⟩
  have ht' : t ∈ T := Finset.mem_filter.mpr ⟨ht,⟨⟨y,hy⟩,hd⟩⟩
  let j : T := ⟨t,ht'⟩
  refine ⟨z j,Finset.mem_image_of_mem _ (Finset.mem_attach ..),?_⟩
  have hdist : dist (z j : X) t.val < s := (hT j).choose_spec
  change dist y t.val < s at hd
  linarith [dist_triangle_right y (z j : X) t.val]

/-- The entire half-radius tube of a marked body lies in the small coordinate windows of
uniformly many actual harmonic charts; the larger windows still lie in its full tube. -/
theorem exists_four_body_harmonic_cover {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
    [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (K : Set M) {κ R r : ℝ} (hκ : 0 ≤ κ)
    (hR : 0 ≤ R) (hr : 0 < r) (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (3 * (-(κ ^ 2)))) (hreg : ∀ x ∈ K, ENNReal.ofReal r < harmonicRadius g x) :
    letI := Manifold.metrizableSpace (𝓡 4) M
    letI := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    K ⊆ closedBall p R → ∃ (T : Finset K) (φ : T → OpenPartialHomeomorph E M),
      T.card ≤ ricciBallCoverNumber 4 κ R (r/32) ∧
      (∀ j : T, IsChart g j.val.val r (φ j)) ∧
      (⋃ x ∈ K, ball x (r/2)) ⊆ ⋃ j : T, φ j '' ball 0 (3*r/4) ∧
      (⋃ j : T, φ j '' ball 0 (9*r/10)) ⊆ ⋃ x ∈ K, ball x r := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  intro hK
  have hlow : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(κ ^ 2))) := by
    simpa using hRic
  have hnet := hasBallNet_of_ricci_lower_at_radius g hg p hκ hlow hR
    (show 0 < r/32 by positivity)
  obtain ⟨T,hT,hcov⟩ := exists_subset_centered_net p hK hnet
  choose φ hφ using fun j : T => hasChart_of_lt_harmonicRadius hr (hreg _ j.val.property)
  let m := Real.sqrt (1 - (4 : ℝ)/1000)
  let L := Real.sqrt (1 + (4 : ℝ)/1000)
  have hm : (9 : ℝ)/10 < m := by
    dsimp [m]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hL : L < (11 : ℝ)/10 := by
    dsimp [L]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨T,φ,by simpa using hT,hφ,?_,?_⟩
  · rintro y hy
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨z,hz,hxz⟩ := hcov x hx
    let j : T := ⟨z,hz⟩
    have hd : dist y j.val.val < 3*r/4*m := by
      have hd₁ := dist_triangle y x z.val
      have hd₂ := mem_ball.mp hy
      change dist y z.val < _
      nlinarith [mul_lt_mul_of_pos_left hm hr]
    have hdist : riemannianEDistOf g ((φ j) 0) y < ENNReal.ofReal (3*r/4*m) := by
      rw [(hφ j).center]
      change edist j.val.val y < _
      rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3*r/4*m),dist_comm]
      exact hd
    obtain ⟨hi,_⟩ := (hφ j).mem_image_and_edist_symm_of_edist_lt
      ((hφ j).elliptic_of_dim_lt (by decide)) 0 (by positivity : 0 < 3*r/4)
        (by simpa using (show 3*r/4 < r by linarith)) hdist
    exact mem_iUnion.mpr ⟨j,hi⟩
  · rintro y hy
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
    refine mem_iUnion₂.mpr ⟨j.val.val,j.val.property,?_⟩
    have he := (hφ j).edist_map_le ((hφ j).elliptic_of_dim_lt (by decide))
      (ball_subset_ball (by linarith : 9*r/10 ≤ r) hz) (mem_ball_self hr)
    rw [(hφ j).center] at he
    change edist ((φ j) z) j.val.val ≤ ENNReal.ofReal L * edist z 0 at he
    rw [edist_dist,edist_dist,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at he
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ L * dist z 0)).mp he
    have hdist := mem_ball.mp hz
    exact mem_ball.mpr (by nlinarith [mul_le_mul_of_nonneg_right hL.le (dist_nonneg (x:=z) (y:=0))])

end DifferentialGeometry.FourManifold
