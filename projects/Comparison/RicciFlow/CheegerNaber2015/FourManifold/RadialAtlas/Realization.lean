import RicciFlow.CheegerNaber2015.FourManifold.RadialAtlas.MarkedMaps
import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.Compactness
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Realization

/-! Realizing the limiting marked potential on prescribed ambient Gromov–Hausdorff balls. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {o : ∀ i, M i} {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
  {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
  {G : C(coordinateBall n r, MetricCoefficients n)}

/-- A coefficient chart in the prescribed limit simultaneously realizes all its pair distances
and the marked distance to the original volume center, even when its center lies away from
that mark. -/
theorem IsSobolevChartLimit.exists_marked_metricCoefficientChart (H : IsSobolevChartLimit h σ G)
    {s a : ℝ} (ha : 0 < a) (has : a < s) (hsr : s < r) (hmargin : L * a < s * m / 3)
    (p : ∀ i, M i) {B : ℝ} (hB : ∀ i, (riemannianEDistOf (g i) (p i) (o i)).toReal ≤ B)
    {d : Coordinates n → ℝ} (hd : ∀ z ∈ closedBall 0 a, Tendsto (fun i =>
      (riemannianEDistOf (g (σ i)) (p (σ i)) (φ (σ i) z)).toReal) atTop (𝓝 (d z)))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (b y : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b, Tendsto (fun i => C.map i (o i)) atTop (𝓝 y) →
      ∃ P : MetricCoefficientChart G hsr.le y (a*m),
        ∀ z : P.source, d z = dist (P.chart z : Y) b := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C hy
  let K := closedBall (0 : Coordinates n) a
  let O : K := ⟨0,mem_closedBall_self ha.le⟩
  let f (i : ℕ) (z : K) := φ (σ i) z.val
  let C' := C.reindex σ H.strictMono
  have hm := (h 0).ellipticity.lower_pos
  have hL := (h 0).ellipticity.upper_nonneg
  have hin (z : K) : z.val ∈ ball (0 : Coordinates n) r :=
    closedBall_subset_ball (has.trans hsr) z.property
  have hlip i : LipschitzWith (Real.toNNReal L) (f i) := fun z w =>
    (h (σ i)).chart.edist_map_le (h (σ i)).ellipticity (hin z) (hin w)
  have hbound i (z : K) : dist (f i z) (p (σ i)) ≤ B + L*a := by
    rw [dist_comm]
    exact ((h _).dist_to_mark_le (p _) (has.trans hsr) z.property).trans
      (add_le_add (hB _) le_rfl)
  obtain ⟨τ,F,hτ,hF,hlim⟩ := C'.exists_uniform_limit_of_source_maps f hlip
    (Eventually.of_forall hbound)
  let D := C'.reindex τ hτ
  let S := σ ∘ τ
  have hS := H.strictMono.comp hτ
  have hcen : Tendsto (fun i => D.map i (o (S i))) atTop (𝓝 y) := hy.comp hS.tendsto_atTop
  have hbase : F O = y := tendsto_nhds_unique (hlim.tendsto_at O)
    (hcen.congr fun i => congrArg (D.map i) (h (S i)).chart.center.symm)
  have hmark (z : K) : d z = dist (F z) b := by
    have hp : Tendsto (fun i => D.map i (p (S i))) atTop (𝓝 b) := by
      exact (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := b)).congr
        (fun i => (D.base i).symm)
    have hi := D.tendsto_dist_of_convergent_lifts (Eventually.of_forall fun i => hbound (τ i) z)
      (A := B + L*a) (B := 0) (Eventually.of_forall fun _ => (dist_self _).le)
      (hlim.tendsto_at z) hp
    exact tendsto_nhds_unique ((hd z z.property).comp hτ.tendsto_atTop)
      (hi.congr fun i => dist_comm _ _)
  have hD (z w : K) : edist (F z) (F w) =
      coefficientEDist G hsr.le (innerParameter has z) (innerParameter has w) := by
    have hmar (v : K) : L * ‖(innerParameter has v).val‖ < s*m/3 :=
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.property) hL).trans_lt hmargin
    have he := (H.tendsto_coordinateEDist (ha.trans has) hsr (innerParameter has z)
      (innerParameter has w)).congr (fun i => (h (σ i)).coordinateEDist_eq_ambient
        (ha.trans has) hsr _ _ (hmar z) (hmar w))
    have hh := D.tendsto_dist_of_convergent_lifts (Eventually.of_forall fun i => hbound (τ i) z)
      (Eventually.of_forall fun i => hbound (τ i) w) (hlim.tendsto_at z) (hlim.tendsto_at w)
    have hh' : Tendsto (fun i => edist (f (τ i) z) (f (τ i) w)) atTop
        (𝓝 (edist (F z) (F w))) := by
      simpa only [edist_dist,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hh
    exact tendsto_nhds_unique hh' (he.comp hτ.tendsto_atTop)
  have hcov : ball y (a*m) ⊆ range F := by
    apply D.ball_subset_range_of_uniform_limit (fun i => f (τ i)) hF.continuous hlim
      (B := B) (Eventually.of_forall fun i => by rw [dist_comm]; exact hB (S i)) hcen
    intro i w hw
    have hdist : riemannianEDistOf (g (S i)) (φ (S i) 0) w < ENNReal.ofReal (a*m) := by
      rw [(h (S i)).chart.center]
      change edist (o (S i)) w < _
      rwa [edist_comm,edist_lt_ofReal]
    obtain ⟨z,hz,hzw⟩ := ((h (S i)).chart.mem_image_and_edist_symm_of_edist_lt
      (h (S i)).ellipticity 0 ha (by simpa using has.trans hsr) hdist).1
    exact ⟨⟨z,ball_subset_closedBall hz⟩,hzw⟩
  have lower (z w : K) := edist_le_inv_mul_coefficientEDist hsr.le G hm
    (fun q v => (H.elliptic q v).1) (innerParameter has z) (innerParameter has w)
  have hinj : Function.Injective F := by
    intro z w he
    have hh := lower z w
    rw [← hD,he,edist_self,mul_zero] at hh
    exact Subtype.ext (edist_le_zero.mp hh)
  let V : Opens Y := ⟨ball y (a*m),isOpen_ball⟩
  have hinterior (z : K) (hz : F z ∈ V) : z.val ∈ ball (0 : Coordinates n) a := by
    have hh := lower z O
    rw [← hD,hbase] at hh
    have hi := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _)) hh
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le),← dist_edist,← dist_edist,
      inv_mul_eq_div] at hi
    exact hi.trans_lt ((div_lt_iff₀ hm).mpr hz)
  obtain ⟨U,hU,h0,J,hJ,hJF⟩ := exists_open_parameter_homeomorph (0 : Coordinates n) ha F
    (hF.continuous.isClosedEmbedding hinj).isEmbedding V hcov y
    (mem_ball_self (mul_pos ha hm)) hbase hinterior
  let P : MetricCoefficientChart G hsr.le y (a*m) :=
    ⟨U,hU.trans (ball_subset_ball has.le),h0,J,congrArg Subtype.val hJ,fun z w => by
      rw [hJF,hJF]; exact hD _ _⟩
  refine ⟨P,fun z => ?_⟩
  change d (z : Coordinates n) = dist (J z : Y) b
  rw [hJF]
  exact hmark ⟨z,ball_subset_closedBall (hU z.property)⟩

end DifferentialGeometry.HarmonicRadius
