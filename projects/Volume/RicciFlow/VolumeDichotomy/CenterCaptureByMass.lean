/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenterCaptureCompact
import RicciFlow.VolumeDichotomy.RegularComparisonCore
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # Recovering the scalar of an actual center on a complete smooth slice -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] {d : ℕ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D] [T2Space D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A closed center retaining at least half the probability in a fixed ball
lies in a fixed compact comparison image on a subsequence. Its limiting
scalar is attained on the smooth slice. -/
theorem exists_center_of_exhausting_mass_comparison [SigmaCompactSpace D]
    (g : SmoothRiemannianMetric (𝓡 d) D) (p : D) (hcompact : ∀ A, IsCompact
      (riemannianClosedBallOf g p A))
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (ν : ℕ → Measure N)
    [∀ i, IsProbabilityMeasure (ν i)] (m : Set D → ℝ)
    (hmajor : ∃ A : ℝ, 0 < A ∧ 1 / 2 < m (riemannianClosedBallOf g p A))
    (hex : ∀ C : Set D, IsCompact C → ∃ c : RegularSliceComparison g p G ν m, C ⊆ c.domain)
    (z : ℕ → N) {r L : ℝ} (hr : 0 < r)
    (hhalf : ∀ᶠ i in atTop, 1 / 2 ≤ (ν i).real (riemannianClosedBallOf (G i) (z i) r))
    (hscalar : Tendsto (fun i => metricScalarAt (G i) (z i)) atTop (𝓝 L)) :
    ∃ (c : RegularSliceComparison g p G ν m) (x : c.domain) (xᵢ : ℕ → c.domain) (l : ℕ → ℕ),
      StrictMono l ∧ Tendsto (xᵢ ∘ l) atTop (𝓝 x) ∧
      (∀ᶠ i in atTop, c.embed (l i) (xᵢ (l i)) = z (c.seq (l i))) ∧ metricScalarAt g x.val = L := by
  obtain ⟨A,hA,hmajor⟩ := hmajor
  let B := 8*(A+r+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hAB : A < B := by dsimp [B]; linarith
  obtain ⟨c,hwide⟩ := hex _ (hcompact B)
  let p' : c.domain := ⟨p,c.contains⟩
  let K := (Subtype.val : c.domain → D) ⁻¹' riemannianClosedBallOf g p A
  let C := (Subtype.val : c.domain → D) ⁻¹' riemannianClosedBallOf g p B
  have hcore : riemannianClosedBallOf g p A ⊆ c.domain :=
    fun y hy => hwide (hy.trans (ENNReal.ofReal_le_ofReal hAB.le))
  have hK : IsCompact K := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (hcompact A) (fun y hy => ⟨⟨y,hcore hy⟩,rfl⟩)
  have hC : IsCompact C := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (hcompact B) (fun y hy => ⟨⟨y,hwide hy⟩,rfl⟩)
  have heq : Subtype.val '' K = riemannianClosedBallOf g p A := by
    ext y
    exact ⟨fun ⟨_,hy,he⟩ => he ▸ hy,fun hy => ⟨⟨y,hcore hy⟩,hy,rfl⟩⟩
  have hmass := c.compactMass K hK
  rw [heq] at hmass
  refine ⟨c,?_⟩
  apply c.scalar_eq_of_compact_capture z hscalar C hC
  filter_upwards [hmass.eventually (lt_mem_nhds hmajor),c.strict.tendsto_atTop.eventually hhalf,
    (c.metric C hC 0).eventually_quadratic_bounds hC (by norm_num : (0:ℝ)<1/2)] with i hi hz hq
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
    (c.injective i) p' hB (by norm_num : (0:ℝ)<2) (hcompact B) hwide
    (fun x hx v => (hbounds x hx v).1)
  have hmeet : ∃ w ∈ e '' K, w ∈ riemannianClosedBallOf G' (z (c.seq i)) r := by
    by_contra! hn
    have hs : riemannianClosedBallOf G' (z (c.seq i)) r ⊆ (e '' K)ᶜ :=
      fun w hw he => hn w he hw
    have hm := measureReal_mono (μ := ν (c.seq i)) hs
    rw [measureReal_compl (hK.image (c.localDiffeo i).contMDiff.continuous).measurableSet,
      probReal_univ] at hm
    linarith
  obtain ⟨w,hw,hwz⟩ := hmeet
  apply houter
  have hzw : riemannianEDistOf G' w (z (c.seq i)) ≤ ENNReal.ofReal r := by
    rw [riemannianEDistOf_comm]; exact hwz
  calc
    riemannianEDistOf G' (e p') (z (c.seq i)) ≤
        riemannianEDistOf G' (e p') w + riemannianEDistOf G' w (z (c.seq i)) :=
      riemannianEDistOf_triangle G' _ _ _
    _ ≤ ENNReal.ofReal (3*A) + ENNReal.ofReal r := add_le_add (hinner hw).le hzw
    _ = ENNReal.ofReal (3*A+r) := (ENNReal.ofReal_add (by positivity) hr.le).symm
    _ < ENNReal.ofReal (B/2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
      dsimp [B]; linarith)

end RicciFlow.VolumeDichotomy
