import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.KL70B3Cone_O39
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.KL70B1Ray_O47
import DifferentialGeometry.Geometry.Neck.ScalarDistanceBarrier
import DifferentialGeometry.Geometry.Curvature.OperatorScaling
import DifferentialGeometry.Geometry.Metric.Segment

/-!
# Curvature at the distance scale of a finite escape ray

A genuine ε-neck is defined on an axial interval of half-length ε⁻¹ in
scalar-curvature units. A point of much larger scalar curvature must lie
outside all strictly shorter slabs. The full length yields a quantitative
lower bound along every neck center on an isometric ray with scalar escape.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.EscapeRay

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- The full normalized half-length of a neck bounds the distance to every
point whose scalar exceeds the chart's scalar upper bound. -/
theorem distance_to_higher_scalar (g : SmoothRiemannianMetric ThreeModel M)
    {eps : ℝ} {x y : M} (N : SpatialNeck g eps x)
    (hh : (1 + 4323 * eps) * metricScalarAt g x < metricScalarAt g y) :
    ENNReal.ofReal (eps⁻¹ * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)) ≤
      riemannianEDistOf g x y := by
  let k := Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)
  have hk : 0 < k := div_pos (Real.sqrt_pos.mpr (by linarith [N.eps_small]))
    (Real.sqrt_pos.mpr N.Q_pos)
  have hk' : eps⁻¹ * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x) = eps⁻¹ * k := by
    dsimp [k]; ring
  rw [hk']
  by_contra! hshort
  let d := (riemannianEDistOf g x y).toReal
  have hfinite := ne_top_of_lt hshort
  have hupper : d < eps⁻¹ * k := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hshort
    rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr N.eps_pos.le) hk.le)] at h
  obtain ⟨r,hdr,hr⟩ := exists_between ((div_lt_iff₀ hk).mpr hupper)
  have hrp : 0 < r := (div_nonneg ENNReal.toReal_nonneg hk.le).trans_lt hdr
  have hx : y ∈ riemannianBallOf g x
      (r * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)) := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal _
    rw [show r * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x) = r * k by dsimp [k]; ring,
      ← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hrp hk)).mpr ((div_lt_iff₀ hk).mp hdr)
  have hslab := N.ball_subset_image_slab hrp hr hx
  have inNeck : y ∈ N.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
    apply image_mono _ hslab
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1,hz.2.2]⟩
  exact (not_lt_of_ge (N.scalar_bounds_on_image_window inNeck).2) hh

/-- A unit-speed isometric ray ending at a finite parameter. -/
def UnitRay (g : SmoothRiemannianMetric ThreeModel M) (γ : ℝ → M) (b : ℝ) : Prop :=
  ∀ s ∈ Ico (0 : ℝ) b, ∀ t ∈ Ico (0 : ℝ) b,
    riemannianEDistOf g (γ s) (γ t) = ENNReal.ofReal |s - t|

/-- At any ε-neck on a finite ray with unbounded terminal scalar, the
remaining length is strictly larger than the neck half-length measured
in the unscaled metric. In particular the scaled scalar exceeds
(1−ε)/ε² at every such center. -/
theorem scalar_times_remaining_distance_sq (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b eps s : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (hs : s ∈ Ico (0 : ℝ) b) (N : SpatialNeck g eps (γ s)) :
    (1 - eps) / eps ^ 2 < metricScalarAt g (γ s) * (b - s) ^ 2 := by
  have hsafter : ∀ᶠ t in 𝓝[<] b, s < t :=
    (eventually_gt_nhds hs.2).filter_mono nhdsWithin_le_nhds
  have hbefore : ∀ᶠ t in 𝓝[<] b, t < b := self_mem_nhdsWithin
  have hhigh := hblow.eventually (eventually_gt_atTop ((1 + 4323 * eps) * metricScalarAt g (γ s)))
  obtain ⟨t,⟨hst,htb⟩,hR⟩ := ((hsafter.and hbefore).and hhigh).exists
  have hit := distance_to_higher_scalar g N hR
  rw [hray s hs t ⟨hs.1.trans hst.le,htb⟩, abs_of_nonpos (sub_nonpos.mpr hst.le),
    neg_sub] at hit
  have hdist := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hst.le)).mp hit
  have hk := Real.sqrt_pos.mpr N.Q_pos
  have hlen := (div_lt_iff₀ hk).mp (hdist.trans_lt (sub_lt_sub_right htb s))
  have he : 0 < eps := N.eps_pos
  have hunit : 0 < 1 - eps := by linarith [N.eps_small]
  have hleft : 0 ≤ eps⁻¹ * Real.sqrt (1 - eps) := by positivity
  have hsq := pow_lt_pow_left₀ hlen hleft (by norm_num : 2 ≠ 0)
  rw [mul_pow, mul_pow, Real.sq_sqrt hunit.le, Real.sq_sqrt N.Q_pos.le] at hsq
  calc (1 - eps) / eps ^ 2 = eps⁻¹ ^ 2 * (1 - eps) := by rw [inv_pow]; ring
    _ < metricScalarAt g (γ s) * (b - s) ^ 2 := by linarith only [hsq]

/-- The mark in the metric divided by its squared remaining distance has
positive scalar with a bound determined by the actual neck accuracy. -/
theorem scalar_in_endpoint_units (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b eps s : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (hs : s ∈ Ico (0 : ℝ) b) (N : SpatialNeck g eps (γ s)) :
    (1 - eps) / eps ^ 2 < metricScalarAt
      (scaleMetric ((b - s) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hs.2))) g) (γ s) := by
  rw [metricScalarAt_scaleMetric, inv_inv]
  simpa only [mul_comm] using scalar_times_remaining_distance_sq g γ hray hblow hs N

/-- The remaining unit-speed length really is the distance to a single point
of the metric completion. Scalar escape excludes every smooth point of the
original manifold as this endpoint. Each neck on the original ray yields
the quantitative bound using distance in the completion itself. -/
theorem missing_endpoint_and_scalar_bound
    {X : Type*} [MetricSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X]
    (g : SmoothRiemannianMetric ThreeModel X)
    (hmetric : ∀ x y : X, edist x y = riemannianEDistOf g x y)
    (γ : ℝ → X) {b : ℝ} (hb : 0 < b) (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop) :
    ∃ q : UniformSpace.Completion X,
      q ∉ range (fun x : X => (x : UniformSpace.Completion X)) ∧
      Tendsto (fun t : Ico (0 : ℝ) b => (γ t : UniformSpace.Completion X))
        (comap (Subtype.val : Ico (0 : ℝ) b → ℝ) (𝓝 b)) (𝓝 q) ∧
      ∀ s : Ico (0 : ℝ) b, dist (γ s : UniformSpace.Completion X) q = b - s ∧
        ∀ eps : ℝ, SpatialNeck g eps (γ s) →
          (1 - eps) / eps ^ 2 < metricScalarAt g (γ s) *
            dist (γ s : UniformSpace.Completion X) q ^ 2 := by
  have iso : Isometry (fun s : Ico (0 : ℝ) b => γ s) := by
    apply Isometry.of_dist_eq
    intro s t
    have e := hray s s.2 t t.2
    rw [← hmetric] at e
    rw [dist_edist, e, Subtype.dist_eq, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
  let L := comap (Subtype.val : Ico (0 : ℝ) b → ℝ) (𝓝 b)
  have hmap : NeBot (map (Subtype.val : Ico (0 : ℝ) b → ℝ) L) := by
    dsimp [L]
    rw [map_comap_setCoe_val]
    exact right_nhdsWithin_Ico_neBot hb
  let _ : NeBot L := hmap.of_map
  have val : Tendsto (Subtype.val : Ico (0 : ℝ) b → ℝ) L (𝓝[<] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall fun s => s.2.2⟩
  obtain ⟨q, hq, hdist⟩ := Geometry.exists_completion_endpoint_of_isometry hb iso
  refine ⟨q, ?_, hq, ?_⟩
  · rintro ⟨z, hz⟩
    exact (UniformSpace.Completion.ne_coe_of_tendsto_atTop (f := metricScalarAt g)
      hq (hblow.comp val) z (metricScalar_smooth g).continuous.continuousAt) hz.symm
  · intro s
    rw [dist_comm, hdist s]
    exact ⟨rfl, fun _ N => scalar_times_remaining_distance_sq g γ hray hblow s.2 N⟩

end RicciFlow.Book.EscapeRay

noncomputable section

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal ENNReal


namespace RicciFlow.Book.EscapeRay

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

/-- On the actual regular escape limit of closed surgery slabs, the
remaining length satisfies a lower bound in scalar-curvature units.
The full chart estimate holds at every sufficiently
late center on the selected ray. -/
theorem marked_ray_from_scalar_escape
    (P : ℕ → OrientedThreeStage.{u}) (a s : ℕ → ℝ) (A : ∀ i, (P i).ClosedSlab (a i) (s i))
    (Ctime Cgrad : ℝ≥0) (q : ℕ → ℝ)
    (htime : ∀ i y, ∀ t ∈ Ioo (a i) (s i), q i < (A i).flow.scalar t y →
      |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤
        Ctime * (A i).flow.scalar t y ^ 2)
    (hgradient : ∀ i y, ∀ t ∈ Ioo (a i) (s i), q i < (A i).flow.scalar t y →
      ∀ v : TangentSpace ThreeModel y,
        |Perelman.CanonicalNeighborhood.scalarDifferential
            ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow t y v| ≤
          Cgrad * (A i).flow.scalar t y * Real.sqrt ((A i).flow.scalar t y) *
            Real.sqrt (((A i).flow.base.metric t).inner y v v))
    (x : ∀ i, ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (A i).flow.scalar (s i) (x i).val)
    (hqQ : ∀ i, q i ≤ (A i).flow.scalar (s i) (x i).val)
    (hqlim : Tendsto (fun i => q i / (A i).flow.scalar (s i) (x i).val) atTop (𝓝 0))
    {eps C1 C2 alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 11)
    (heps : 13000 * (13000 * eps) ≤
      min (neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    (hW : ∀ i y, q i < (A i).flow.scalar (s i) y →
      ∃ W : SpatialCanonicalWitness ((A i).flow.base.metric (s i)) eps C1 C2 y,
        W.capTubeHasNeckChart eps)
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (F : PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((A i).flow.scalar (s i) (x i).val)
              (zero_lt_one.trans_le (hQ i)) ((A i).endpointTerminalLimitMetric (P i)).metric } } :
        PointedRiemannianSeq.{u, 0, 0} ThreeModel) Pl f)
    (M : MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric).inner (F.map n y)
          (mfderiv ThreeModel ThreeModel (F.map n) y v)
          (mfderiv ThreeModel ThreeModel (F.map n) y v))
    (z : ∀ n, ((A (f n)).restrictIncoming le_rfl (A (f n)).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric (z n) /
        (A (f n)).flow.scalar (s (f n)) (x (f n)).val) atTop atTop) :
    let _ : EMetricSpace Pl.M := Pl.emetricSpace
    (∀ x y : Pl.M, edist x y ≠ ⊤) ∧
    ∃ γ : ℝ → Pl.M, γ 0 = Pl.basepoint ∧ UnitRay Pl.metric γ rho ∧
      Tendsto (fun t => metricScalarAt Pl.metric (γ t)) (𝓝[<] rho) atTop ∧
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < rho ∧ ∀ t ∈ Ico t₀ rho,
        Nonempty (SpatialNeck Pl.metric alpha (γ t)) ∧
        (1 - alpha) / alpha ^ 2 < metricScalarAt Pl.metric (γ t) * (rho - t) ^ 2 := by
  intro _
  obtain ⟨hfin, γ, hzero, hiso, hblow, t₀, ht₀, ht₀b, hneck⟩ :=
    GC.LongTime.Ch12.escape_ray_necks_O47 P a s A Ctime Cgrad q htime hgradient x
      hQ hqQ hqlim halpha halpha1 heps hW hrho f hf r hr hrlim Pl F M hcanonical
      hradial hcompact hcapture hlower z hfinite hdist hhigh
  refine ⟨hfin, γ, hzero, hiso, hblow, t₀, ht₀, ht₀b, ?_⟩
  intro t ht
  have hn := hneck t ht
  exact ⟨hn, scalar_times_remaining_distance_sq Pl.metric γ hiso hblow
    ⟨ht₀.trans ht.1, ht.2⟩ hn.some⟩

end RicciFlow.Book.EscapeRay

namespace RicciFlow.Book.EscapeRay

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian

/-- At the carefully chosen centers of the cone-end theorem, the marked
scalar in distance-to-end units has a finite, strictly positive subsequential
limit. The upper bound uses nonnegative sectional curvature and the
punctured-end theorem. The lower bound comes from the entire neck chart. -/
theorem finite_positive_scalar_subsequence
    {X : Type*} [MetricSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X]
    (g : SmoothRiemannianMetric ThreeModel X)
    (hmetric : ∀ x y : X, edist x y = riemannianEDistOf g x y)
    (hsec : ∀ x : X, SectionalBoundedBelowAt g x 0)
    {b : ℝ} (hb : 0 < b) (γ : ℝ → X) (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    {eps t₀ : ℝ} (he : 0 < eps) (hsmall : eps < 1 / 2000000) (ht₀ : t₀ < b)
    (hnecks : ∀ t ∈ Ico t₀ b, Nonempty (SpatialNeck g eps (γ t))) :
    ∃ s : ℕ → Ico (0 : ℝ) b, Tendsto (fun n => (s n : ℝ)) atTop (𝓝 b) ∧
      ∃ L : ℝ, (1 - eps) / eps ^ 2 ≤ L ∧
        Tendsto (fun n => metricScalarAt g (γ (s n)) * (b - s n) ^ 2) atTop (𝓝 L) := by
  obtain ⟨c, hc, _, _, W, _, rest⟩ :=
    GC.LongTime.Ch12.cone_end_of_ray_necks_O39 g hmetric hsec hb γ hray hblow he hsmall ht₀ hnecks
  obtain ⟨_, _, _, _, _, _, _, x, times, hx, htime, _, hd, _, _, ⟨B, _, hB⟩, _⟩ := rest
  have ht := htime.eventually (eventually_gt_nhds ht₀)
  have both : ∀ᶠ n in atTop, metricScalarAt g (γ (times n)) * (b - times n) ^ 2 ∈
      Icc ((1 - eps) / eps ^ 2) B := by
    filter_upwards [ht,hB] with n htn upper
    refine ⟨(scalar_times_remaining_distance_sq g γ hray hblow (times n).2
      (hnecks _ ⟨htn.le,(times n).2.2⟩).some).le, ?_⟩
    simpa only [hd n, metricScalarAt_restrictOpen, hx n, hc] using upper
  obtain ⟨L, hL, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' both.frequently
  exact ⟨times ∘ φ, htime.comp hφ.tendsto_atTop, L, hL.1, hlim⟩

end RicciFlow.Book.EscapeRay
