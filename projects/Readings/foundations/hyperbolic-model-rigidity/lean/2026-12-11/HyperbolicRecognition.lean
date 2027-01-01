import DifferentialGeometry.Geometry.Hyperbolic.TruncationStability
import DifferentialGeometry.Geometry.Hyperbolic.IsometryDiffeomorph
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition

/-! # A smooth metric isometry or strictly fewer cusp ends -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold Topology ContDiff ENNReal

namespace RicciFlowStacksProject.ModelRecognition

universe u v
abbrev Model := FiniteVolumeHyperbolicModel
local notation "vol" => Integral.Measure.riemannianVolumeMeasure (𝓡 3)

structure ModelIsometry (H : Model.{u}) (N : Model.{v}) where
  map : H.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier
  pullback : Diffeomorph.pullbackMetricCross N.metric map = H.metric

theorem ModelIsometry.distances {H N : Model} (e : ModelIsometry H N) (x y : H.Carrier) :
    riemannianEDistOf N.metric (e.map x) (e.map y) = riemannianEDistOf H.metric x y := by
  rw [← e.pullback]
  exact (riemannianEDistOf_pullbackMetricCross N.metric e.map x y).symm

theorem ModelIsometry.volumes {H N : Model} (e : ModelIsometry H N) :
    vol H.Carrier H.metric univ = vol N.Carrier N.metric univ := by
  let : MeasurableSpace H.Carrier := borel _
  have : BorelSpace H.Carrier := ⟨rfl⟩
  let : MeasurableSpace N.Carrier := borel _
  have : BorelSpace N.Carrier := ⟨rfl⟩
  rw [← e.pullback, Integral.Measure.riemannianVolumeMeasure_pullback_cross,
    MeasureTheory.Measure.map_apply e.map.symm.continuous.measurable MeasurableSet.univ]
  rfl

theorem ModelIsometry.cusps {H N : Model} (e : ModelIsometry H N)
    (T : HyperbolicTruncation H) (S : HyperbolicTruncation N) : T.count = S.count := by
  have he := DifferentialGeometry.Geometry.Topology.endCount_homeomorph e.map.toHomeomorph
  rw [T.endCount_eq_count, S.endCount_eq_count] at he
  exact_mod_cast he

/-- The compact core exhausts a model with zero cusps. Conversely, a compact
manifold has no ends and hence no torus cusps in any truncation. -/
theorem no_cusps_iff_compact (H : Model) (T : HyperbolicTruncation H) :
    T.count = 0 ↔ CompactSpace H.Carrier := by
  constructor
  · intro hz
    let : IsEmpty (Fin T.count) := ⟨fun i => (Fin.cast hz i).elim0⟩
    have hcore := T.exhausts
    simp only [iUnion_of_empty, union_empty] at hcore
    exact isCompact_univ_iff.mp (hcore ▸ isCompact_range T.inclusion.continuous)
  · intro hc
    have he := T.endCount_eq_count
    rw [DifferentialGeometry.Geometry.Topology.endCount_eq_zero_of_compact] at he
    exact_mod_cast he.symm

private theorem curvature_identity (H : Model) (x : H.Carrier) (v w : TangentSpace (𝓡 3) x) :
    Geometry.Curvature.metricRm04StandardAt H.metric x v w w v =
      (-1 / 4 : ℝ) * (H.metric.inner x v v * H.metric.inner x w w -
        H.metric.inner x v w * H.metric.inner x v w) := by
  simpa only [neg_div] using Geometry.Curvature.metricRm04StandardAt_eq_of_sectionalCurvature_eq
    H.metric (-(1 / 4 : ℝ)) x (H.curvature x) v w

/-- Pointwise control is measured in the metric of the target hyperbolic model. -/
def followsChart {H N : Model} (e : ModelIsometry H N) (o : H.Carrier)
    {Ω : Set H.Carrier} (f : Ω → N.Carrier) (r δ : ℝ) : Prop :=
  ∀ x : Ω, x.val ∈ riemannianClosedBallOf H.metric o r →
    riemannianEDistOf N.metric (e.map x) (f x) < ENNReal.ofReal δ

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A single sufficiently precise chart on a sufficiently large ball already
determines the global model, unless the target has strictly fewer cusps. -/
theorem smooth_match_or_fewer_cusps (H : Model.{u}) (o : H.Carrier)
    (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ n : ℕ, r < (n : ℝ) + 1 ∧
      ∀ (N : Model.{v}) (T : HyperbolicTruncation H) (S : HyperbolicTruncation N)
        (Ω : Set H.Carrier) (f : Ω → N.Carrier),
        isMetricApproximationOnBall f H.metric N.metric o ((n : ℝ) + 1) (n + 1)
          (1 / ((n : ℝ) + 1)) →
        S.count < T.count ∨ ∃ e : ModelIsometry H N,
          followsChart e o f r δ ∧ T.count = S.count ∧
            vol H.Carrier H.metric univ = vol N.Carrier N.metric univ := by
  let : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
  let : PseudoMetricSpace H.Carrier := H.metric.toPseudoMetricSpace
  let : MetricSpace H.Carrier := MetricSpace.ofT0PseudoMetricSpace H.Carrier
  let η := min δ (r + 1)⁻¹
  have hη : 0 < η := lt_min hδ (by positivity)
  have hηδ : η ≤ δ := min_le_left _ _
  have hsize : r < η⁻¹ := by
    calc r < r + 1 := by linarith
         _ = ((r + 1)⁻¹)⁻¹ := (inv_inv _).symm
         _ ≤ η⁻¹ := inv_anti₀ hη (min_le_right _ _)
  obtain ⟨ξ,hξ,n,hn,hbuffer,recognize⟩ :=
    H.exists_isometry_close_of_truncation_count_le.{u,v} o hη
  have hnpos : 0 < (n:ℝ) + 1 := by positivity
  have hinv : ξ⁻¹ = (n:ℝ) + 1 := by rw [hn, one_div, inv_inv]
  refine ⟨n, (hsize.trans hbuffer).trans_eq hinv, ?_⟩
  intro N T S Ω f hf
  by_cases hdrop : S.count < T.count
  · exact Or.inl hdrop
  have hcount := Nat.le_of_not_gt hdrop
  let : TopologicalSpace.MetrizableSpace N.Carrier := Manifold.metrizableSpace (𝓡 3) N.Carrier
  let : PseudoMetricSpace N.Carrier := N.metric.toPseudoMetricSpace
  let : MetricSpace N.Carrier := MetricSpace.ofT0PseudoMetricSpace N.Carrier
  have happrox : isMetricApproximationOnBall f H.metric N.metric o ξ⁻¹ (n + 1) ξ := by
    rwa [hinv, hn]
  obtain ⟨a,ha⟩ := recognize N T S hcount Ω f happrox
  obtain ⟨d,hd,hmetric⟩ := exists_diffeomorph_eq_isometryEquiv_of_constant_negative_curvature
    H.metric N.metric (-1/4) (by norm_num) H.complete N.complete
    (curvature_identity H) (curvature_identity N) a
  let e : ModelIsometry H N := ⟨d, by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact (Diffeomorph.pullbackMetricCross_inner N.metric d x v w).trans (hmetric x v w)⟩
  refine Or.inr ⟨e, ?_, e.cusps T S, e.volumes⟩
  let B := Metric.closedBall o η⁻¹
  have hball : riemannianClosedBallOf H.metric o η⁻¹ = B := by
    ext x
    change edist o x ≤ ENNReal.ofReal η⁻¹ ↔ dist x o ≤ η⁻¹
    rw [edist_dist, dist_comm, ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hη.le)]
  have hK : IsCompact B := hball ▸ H.complete.closedEBall_isCompact o η⁻¹
  have hsub : B ⊆ riemannianClosedBallOf H.metric o ξ⁻¹ := by
    rw [← hball]
    exact riemannianClosedBallOf_mono _ _ hbuffer.le
  obtain ⟨Φ,hΦ,heq⟩ := happrox.2.2
  have hcont : ContinuousOn (Φ : H.Carrier → N.Carrier) B :=
    Φ.contMDiffOn_toFun.continuousOn.mono (hsub.trans hΦ.1)
  have hbound : BddAbove ((fun x : Ω => dist (a x) (f x)) '' (Subtype.val ⁻¹' B)) := by
    refine (hK.bddAbove_image (continuous_dist.comp_continuousOn (a.continuous.continuousOn.prodMk hcont))).mono ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.val,hx, congrArg (dist (a x)) (heq (hsub hx))⟩
  intro x hx
  have hxB : x.val ∈ B := by
    rw [← hball]
    exact riemannianClosedBallOf_mono _ _ hsize.le hx
  have hclose := (le_csSup hbound (mem_image_of_mem _ (show x ∈ Subtype.val ⁻¹' B from hxB))).trans_lt ha
  change edist (d x) (f x) < ENNReal.ofReal δ
  rw [hd, edist_dist]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr (hclose.trans_le hηδ)

/-- Improving local charts on each fixed ball give the alternative at every
sufficiently late index. The target manifolds may change with the index. -/
theorem eventually_match_or_drop (H : Model.{u}) (o : H.Carrier) (T : HyperbolicTruncation H)
    (N : ℕ → Model.{v}) (S : ∀ i, HyperbolicTruncation (N i))
    (Ω : ℕ → Set H.Carrier) (f : ∀ i, Ω i → (N i).Carrier)
    (hchart : ∀ n : ℕ, ∀ᶠ i in atTop,
      isMetricApproximationOnBall (f i) H.metric (N i).metric o ((n : ℝ) + 1)
        (n + 1) (1/((n:ℝ)+1))) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, (S i).count < T.count ∨ ∃ e : ModelIsometry H (N i),
      followsChart e o (f i) r δ ∧ T.count = (S i).count ∧
        vol H.Carrier H.metric univ = vol (N i).Carrier (N i).metric univ := by
  obtain ⟨n, _, step⟩ := smooth_match_or_fewer_cusps.{u,v} H o r δ hr hδ
  filter_upwards [hchart n] with i hi using step (N i) T (S i) (Ω i) (f i) hi

/-- For a one-cusped source the only alternative is a closed hyperbolic target. -/
theorem one_cusp_alternative (H : Model.{u}) (o : H.Carrier) (T : HyperbolicTruncation H)
    (hT : T.count = 1) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ n : ℕ, r < (n : ℝ) + 1 ∧ ∀ (N : Model.{v}) (S : HyperbolicTruncation N)
      (Ω : Set H.Carrier) (f : Ω → N.Carrier),
      isMetricApproximationOnBall f H.metric N.metric o ((n : ℝ) + 1) (n + 1)
        (1/((n:ℝ)+1)) →
      (S.count = 0 ∧ CompactSpace N.Carrier) ∨
        ∃ e : ModelIsometry H N, S.count = 1 ∧ followsChart e o f r δ := by
  obtain ⟨n,hn,step⟩ := smooth_match_or_fewer_cusps.{u,v} H o r δ hr hδ
  refine ⟨n, hn, ?_⟩
  intro N S Ω f hf
  rcases step N T S Ω f hf with h | ⟨e, he, hc, _⟩
  · have hz : S.count = 0 := by omega
    exact Or.inl ⟨hz, (no_cusps_iff_compact N S).mp hz⟩
  · exact Or.inr ⟨e, hc.symm.trans hT, he⟩


/-- The chosen model has the fewest cusps among the possible targets. Thus a
change of chart changes neither the limit metric nor its number of cusps. -/
theorem least_cusp_model_persists (H : Model.{u}) (o : H.Carrier) (T : HyperbolicTruncation H)
    (N : ℕ → Model.{v}) (S : ∀ i, HyperbolicTruncation (N i))
    (Ω : ℕ → Set H.Carrier) (f : ∀ i, Ω i → (N i).Carrier)
    (fewest : ∀ᶠ i in atTop, T.count ≤ (S i).count)
    (hchart : ∀ n : ℕ, ∀ᶠ i in atTop,
      isMetricApproximationOnBall (f i) H.metric (N i).metric o ((n:ℝ)+1) (n+1) (1/((n:ℝ)+1)))
    (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ e : ModelIsometry H (N i),
      followsChart e o (f i) r δ ∧ T.count = (S i).count ∧
        vol H.Carrier H.metric univ = vol (N i).Carrier (N i).metric univ := by
  filter_upwards [eventually_match_or_drop H o T N S Ω f hchart r δ hr hδ, fewest] with i hi hmin
  exact hi.resolve_left (Nat.not_lt_of_ge hmin)

/-- An actual metric-preserving diffeomorphism gives an exact chart on each
closed ball, at every derivative order and positive tolerance. -/
theorem isometry_supplies_chart {H N : Model} (e : ModelIsometry H N)
    (o : H.Carrier) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (k : ℕ) :
    isMetricApproximationOnBall (fun p : (Set.univ : Set H.Carrier) => e.map p)
      H.metric N.metric o r k δ := by
  let Φ := e.map.toPartialDiffeomorph
  let U : TopologicalSpace.Opens H.Carrier := ⟨Φ.source, Φ.open_source⟩
  have hpull : DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn Φ U Subset.rfl N.metric =
      H.metric.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn_inner,
      SmoothRiemannianMetric.restrictOpen_inner, ← e.pullback]
    exact (Diffeomorph.pullbackMetricCross_inner N.metric e.map x.val v w).symm
  refine ⟨hr, subset_univ _, Φ, ⟨subset_univ _, ?_⟩, fun _ _ => rfl⟩
  change CheegerGromovCompactness.metricCkENormOn _ k
    (DifferentialGeometry.PartialDiffeomorph.pullbackMetricOn Φ U Subset.rfl N.metric)
    (H.metric.restrictOpen U) (H.metric.restrictOpen U) < _
  rw [hpull, CheegerGromovCompactness.metricCkENormOn_self]
  exact ENNReal.ofReal_pos.mpr hδ

end RicciFlowStacksProject.ModelRecognition
