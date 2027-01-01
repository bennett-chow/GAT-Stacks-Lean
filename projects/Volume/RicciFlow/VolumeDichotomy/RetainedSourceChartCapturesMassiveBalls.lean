/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenterCaptureCompact
import RicciFlow.VolumeDichotomy.RegularComparisonCore
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # Uniform chart capture of neighborhoods of all positive-mass centers -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] {d : ℕ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D] [T2Space D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [T2Space D] in
/-- A terminal law exhausts its mass on images of increasing normalized source
balls. Only surjectivity of the physical identification and finiteness of the
normalized distances are needed, so the two slice metrics may have different scales. -/
theorem exists_source_ball_with_mass_near_one {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (g : SmoothRiemannianMetric (𝓡 d) D)
    (p : D) (φ : D → X) (onto : Surjective φ) (finite : ∀ x, riemannianEDistOf g p x ≠ ⊤)
    {η : ℝ} (pos : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ 1 - η < μ.toMeasure.real (φ '' riemannianClosedBallOf g p A) := by
  let B (n : ℕ) := φ '' riemannianClosedBallOf g p ((n : ℝ) + 1)
  have inc : Monotone B := by
    intro i j hij
    apply image_mono
    exact fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.succ_le_succ hij))
  have full : ⋃ n, B n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := onto y
    obtain ⟨n, hn⟩ := exists_nat_gt (riemannianEDistOf g p x).toReal
    refine mem_iUnion.mpr ⟨n, x, ?_, rfl⟩
    change riemannianEDistOf g p x ≤ ENNReal.ofReal ((n : ℝ) + 1)
    rw [← ENNReal.ofReal_toReal (finite x)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have cv := tendsto_measure_iUnion_atTop (μ := μ.toMeasure) inc
  rw [full, measure_univ] at cv
  have realCv : Tendsto (fun n => μ.toMeasure.real (B n)) atTop (𝓝 1) := by
    simpa only [Measure.real, ENNReal.toReal_one, comp_def] using
      (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp cv
  obtain ⟨n, hn⟩ := (realCv.eventually (lt_mem_nhds (sub_lt_self 1 pos))).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- One compact subset of one comparison chart contains every fixed-size closed
neighborhood of every center whose radius-`r` ball retains mass at least `η`,
on every sufficiently late chart row. The chart is chosen before the centers. -/
theorem exists_buffered_chart_capturing_massive_neighborhoods
    (g : SmoothRiemannianMetric (𝓡 d) D) (p : D)
    (compact : ∀ A, IsCompact (riemannianClosedBallOf g p A))
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (ν : ℕ → Measure N)
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i)) (m : Set D → ℝ)
    {η A : ℝ} (hA : 0 < A) (hmajor : 1 - η < m (riemannianClosedBallOf g p A))
    (σ : ℕ → ℕ) (hex : ∀ K : Set D, IsCompact K →
      ∃ c : RegularSliceComparison g p G ν m, K ⊆ c.domain ∧ ∃ o, c.seq = fun i => σ (i+o))
    (r L buffer : ℝ) (hr : 0 < r) (hL : 0 ≤ L) (hb : 0 ≤ buffer) :
    ∃ (c : RegularSliceComparison g p G ν m) (C : Set c.domain), IsCompact C ∧
      (C = Subtype.val ⁻¹' riemannianClosedBallOf g p (8 * (A + r + L + 1))) ∧
      riemannianClosedBallOf g p (8 * (A + r + L + 1) + buffer) ⊆ c.domain ∧
      (∃ o, c.seq = fun i => σ (i+o)) ∧ ∀ᶠ i in atTop, ∀ z : N,
        η ≤ (ν (c.seq i)).real (riemannianClosedBallOf (G (c.seq i)) z r) →
        riemannianClosedBallOf (G (c.seq i)) z L ⊆ c.embed i '' C := by
  let B := 8*(A+r+L+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hAB : A < B := by dsimp [B]; linarith
  obtain ⟨c,buffered,rows⟩ := hex _ (compact (B + buffer))
  have hwide : riemannianClosedBallOf g p B ⊆ c.domain := fun _ hx =>
    buffered (hx.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hb)))
  let p' : c.domain := ⟨p,c.contains⟩
  let K := (Subtype.val : c.domain → D) ⁻¹' riemannianClosedBallOf g p A
  let C := (Subtype.val : c.domain → D) ⁻¹' riemannianClosedBallOf g p B
  have hcore : riemannianClosedBallOf g p A ⊆ c.domain :=
    fun y hy => hwide (hy.trans (ENNReal.ofReal_le_ofReal hAB.le))
  have hK : IsCompact K := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (compact A) (fun y hy => ⟨⟨y,hcore hy⟩,rfl⟩)
  have hC : IsCompact C := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (compact B) (fun y hy => ⟨⟨y,hwide hy⟩,rfl⟩)
  have heq : Subtype.val '' K = riemannianClosedBallOf g p A := by
    ext y
    exact ⟨fun ⟨_,hy,he⟩ => he ▸ hy,fun hy => ⟨⟨y,hcore hy⟩,hy,rfl⟩⟩
  have hmass := c.compactMass K hK
  rw [heq] at hmass
  refine ⟨c,C,hC,rfl,buffered,rows,?_⟩
  filter_upwards [hmass.eventually (lt_mem_nhds hmajor), c.strict.tendsto_atTop.eventually prob,
    (c.metric C hC 0).eventually_quadratic_bounds hC (by norm_num : (0:ℝ)<1/2)] with i hi hprob hq
  intro z hz y hy
  let G' := G (c.seq i)
  let e := c.embed i
  have hbounds (x : c.domain) (hx : x.val ∈ riemannianClosedBallOf g p B)
      (v : TangentSpace (𝓡 d) x) :
      let w := mfderiv (𝓡 d) 𝓘(ℝ, E) e x v
      g.inner x.val v v ≤ (2:ℝ)^2 * G'.inner (e x) w w ∧
        G'.inner (e x) w w ≤ (2:ℝ)^2 * g.inner x.val v v := by
    obtain ⟨hl,hu⟩ := hq x hx v
    rw [localPullMetric_inner,SmoothRiemannianMetric.restrictOpen_inner] at hl hu
    dsimp only [G',e]
    constructor <;> linarith [metric_inner_self_nonneg g x.val v]
  have hinner := image_closedBall_subset_ball_of_metric_upper_on_opens G' g c.domain e
    (c.localDiffeo i) (c.injective i) p' hA hAB (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ)<3) hwide (fun x hx v => (hbounds x hx v).2)
  have houter := ball_subset_image_of_metric_lower_on_opens G' g c.domain e (c.localDiffeo i)
    (c.injective i) p' hB (by norm_num : (0:ℝ)<2) (compact B) hwide
    (fun x hx v => (hbounds x hx v).1)
  have hmeet : ∃ w ∈ e '' K, w ∈ riemannianClosedBallOf G' z r := by
    by_contra! hn
    have hs : riemannianClosedBallOf G' z r ⊆ (e '' K)ᶜ :=
      fun w hw he => hn w he hw
    have hm := measureReal_mono (μ := ν (c.seq i)) hs
    rw [measureReal_compl (hK.image (c.localDiffeo i).contMDiff.continuous).measurableSet,
      probReal_univ] at hm
    linarith
  obtain ⟨w,hw,hwz⟩ := hmeet
  apply houter
  have hzw : riemannianEDistOf G' w z ≤ ENNReal.ofReal r := by
    rw [riemannianEDistOf_comm]; exact hwz
  have hyz : riemannianEDistOf G' z y ≤ ENNReal.ofReal L := hy
  calc
    riemannianEDistOf G' (e p') y ≤ riemannianEDistOf G' (e p') w +
        (riemannianEDistOf G' w z + riemannianEDistOf G' z y) :=
      (riemannianEDistOf_triangle G' _ w _).trans
        (add_le_add le_rfl (riemannianEDistOf_triangle G' w z y))
    _ ≤ ENNReal.ofReal (3*A) + (ENNReal.ofReal r + ENNReal.ofReal L) :=
      add_le_add (hinner hw).le (add_le_add hzw hyz)
    _ = ENNReal.ofReal (3*A+(r+L)) := by
      rw [ENNReal.ofReal_add (by positivity : 0 ≤ 3*A) (by positivity : 0 ≤ r+L),
        ENNReal.ofReal_add hr.le hL]
    _ < ENNReal.ofReal (B/2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      dsimp [B]; linarith)

/-- One compact subset of one comparison chart contains every fixed-size closed
neighborhood of every center whose radius-`r` ball retains mass at least `η`,
on every sufficiently late chart row. The chart is chosen before the centers. -/
theorem exists_chart_capturing_massive_neighborhoods_in_controlled_radius
    (g : SmoothRiemannianMetric (𝓡 d) D) (p : D)
    (compact : ∀ A, IsCompact (riemannianClosedBallOf g p A))
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (ν : ℕ → Measure N)
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i)) (m : Set D → ℝ)
    {η A : ℝ} (hA : 0 < A) (hmajor : 1 - η < m (riemannianClosedBallOf g p A))
    (σ : ℕ → ℕ) (hex : ∀ K : Set D, IsCompact K →
      ∃ c : RegularSliceComparison g p G ν m, K ⊆ c.domain ∧ ∃ o, c.seq = fun i => σ (i+o))
    (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L) :
    ∃ (c : RegularSliceComparison g p G ν m) (C : Set c.domain), IsCompact C ∧
      (C = Subtype.val ⁻¹' riemannianClosedBallOf g p (8 * (A + r + L + 1))) ∧
      (∃ o, c.seq = fun i => σ (i+o)) ∧ ∀ᶠ i in atTop, ∀ z : N,
        η ≤ (ν (c.seq i)).real (riemannianClosedBallOf (G (c.seq i)) z r) →
        riemannianClosedBallOf (G (c.seq i)) z L ⊆ c.embed i '' C := by
  obtain ⟨c,C,hC,core,_,rows,capture⟩ := exists_buffered_chart_capturing_massive_neighborhoods
    g p compact G ν prob m hA hmajor σ hex r L 0 hr hL le_rfl
  exact ⟨c,C,hC,core,rows,capture⟩

/-- With only exhaustion of source mass, the compact core and the starting row
can still be chosen before the centers. -/
theorem exists_chart_capturing_all_positive_mass_neighborhoods
    (g : SmoothRiemannianMetric (𝓡 d) D) (p : D)
    (compact : ∀ A, IsCompact (riemannianClosedBallOf g p A))
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (ν : ℕ → Measure N)
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i)) (m : Set D → ℝ)
    {η : ℝ} (hmajor : ∃ A : ℝ, 0 < A ∧ 1 - η < m (riemannianClosedBallOf g p A))
    (σ : ℕ → ℕ) (hex : ∀ K : Set D, IsCompact K →
      ∃ c : RegularSliceComparison g p G ν m, K ⊆ c.domain ∧ ∃ o, c.seq = fun i => σ (i+o))
    (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L) :
    ∃ (c : RegularSliceComparison g p G ν m) (C : Set c.domain), IsCompact C ∧
      (∃ o, c.seq = fun i => σ (i+o)) ∧ ∀ᶠ i in atTop, ∀ z : N,
        η ≤ (ν (c.seq i)).real (riemannianClosedBallOf (G (c.seq i)) z r) →
        riemannianClosedBallOf (G (c.seq i)) z L ⊆ c.embed i '' C := by
  obtain ⟨A, hA, mass⟩ := hmajor
  obtain ⟨c, C, hc, _, rows, capture⟩ :=
    exists_chart_capturing_massive_neighborhoods_in_controlled_radius g p compact G ν prob m
      hA mass σ hex r L hr hL
  exact ⟨c, C, hc, rows, capture⟩

end RicciFlow.VolumeDichotomy
