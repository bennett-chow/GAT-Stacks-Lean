/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing horizontal estimate.
-/
import HorizontalLimit
import HorizontalTestInputs

/-! # Extending the horizontal estimate across the regular locus -/

noncomputable section

open Filter Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open Bundle
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {B : Type*} [TopologicalSpace B] [ChartedSpace K B] [IsManifold J ∞ B]
    [T2Space B] [CompactSpace B] [PreconnectedSpace B]

private local instance : MeasurableSpace M := borel M

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [PreconnectedSpace M] in
private theorem continuous_length (g : SmoothRiemannianMetric I M) :
    Continuous (fun p : TangentBundle I M => g.inner p.1 p.2 p.2) := by
  have cc := g.contMDiff.continuous.comp
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _))
  have both := Continuous.clm_bundle_apply₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ) (E₁ := TangentSpace I (M := M))
    (E₂ := TangentSpace I (M := M)) (E₃ := Bundle.Trivial M ℝ)
    (b := fun p : TangentBundle I M => p.1) (ψ := fun p => g.inner p.1)
    (v := fun p => p.2) (w := fun p => p.2) cc continuous_id continuous_id
  exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous).comp both

omit [I.Boundaryless] [PreconnectedSpace M] in
private theorem dense_push {G : Type*} [MeasurableSpace G] {μ : Measure G} {j : G → M}
    (g : SmoothRiemannianMetric I M)
    (h : MeasurePreserving j μ (riemannianVolumeMeasure I M g)) : DenseRange j := by
  let : BorelSpace M := ⟨rfl⟩
  let : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  rw [DenseRange, dense_iff_inter_open]
  intro U hu ne
  have pos := hu.measure_pos (riemannianVolumeMeasure I M g) ne
  rw [← h.map_eq, Measure.map_apply h.measurable hu.measurableSet] at pos
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero pos.ne'
  exact ⟨j x, hx, x, rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [PreconnectedSpace M] [T2Space B] [CompactSpace B] [PreconnectedSpace B] in
private theorem dense_pullback {G : Type*} {j : G → M} (hj : DenseRange j)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J B) (f : M → B)
    (hf : ContMDiff I J 1 f) (c : ℝ)
    (onLabels : ∀ y, ∀ v : TangentSpace I (j y),
      h.inner (f (j y)) (mfderiv I J f (j y) v) (mfderiv I J f (j y) v) ≤
        c * g.inner (j y) v v) (x : M) (v : TangentSpace I x) :
    h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ c * g.inner x v v := by
  have hd := Dense.preimage (show Dense (Set.range j) from hj)
    (FiberBundle.isOpenMap_proj E (fun x : M => TangentSpace I x))
  have left := (continuous_length h).comp (hf.continuous_tangentMap le_rfl)
  have right := (continuous_length g).const_mul c
  refine closure_minimal ?_ (isClosed_le left right) (hd ⟨x, v⟩)
  rintro ⟨y, w⟩ ⟨z, rfl⟩
  exact onLabels z w

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [PreconnectedSpace M] [T2Space B] [CompactSpace B] [PreconnectedSpace B] in
/-- The comparison is uniform in the tangent direction, including at
points outside the common smooth open. -/
theorem horizontal_tensor {G : Type*} [TopologicalSpace G]
    {g : ℝ → SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J B}
    {j : G → M} {f : M → B} (hj : DenseRange j) (hf : ContMDiff I J 1 f)
    {n : ℕ} {α K : ℝ} (hn : 0 < n) (hα : 0 < α) (hK : 0 ≤ K)
    (tests : HorizontalTests n α K g h j f) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x (v : TangentSpace I x),
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
        (C : ℝ) ^ 2 * (g t).inner x v v := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let c := α / n / 2
  have hc : 0 < c := half_pos (div_pos hα hn')
  let C : ℝ≥0 := ⟨Real.sqrt c⁻¹, Real.sqrt_nonneg _⟩
  have sq : (C : ℝ) ^ 2 = c⁻¹ := Real.sq_sqrt (inv_pos.mpr hc).le
  refine ⟨C, NNReal.coe_pos.mp (Real.sqrt_pos.mpr (inv_pos.mpr hc)), ?_⟩
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), K * t < c := by
    have lim : Tendsto (fun t : ℝ => K * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := (0 : ℝ))))
    exact lim.eventually (gt_mem_nhds hc)
  filter_upwards [tests, small, self_mem_nhdsWithin] with t ht near ht0
  obtain ⟨S, D, mesh, lines⟩ := ht
  have le : c ≤ α / n - K * t := by unfold c at *; linarith
  have short := sub_pos.mp (hc.trans_le le)
  apply dense_pullback hj (g t) h f hf
  intro y v
  obtain ⟨r, x, σ, u, p, hr, _, hσ, hp, center, conv, line⟩ := lines y v
  have lower := horizontal_limit G n α K t hn hα hK ht0 short r x σ
    ((g t).inner (j y) v v) u p hr hp center conv (by
      filter_upwards [mesh, line] with N nodes hN
      obtain ⟨hu, A, forms⟩ := hN
      exact ⟨hu, S N, D N, A, nodes, forms⟩)
  rw [hσ] at lower
  rw [sq, le_inv_mul_iff₀ hc]
  exact (mul_le_mul_of_nonneg_right le (metric_inner_self_nonneg _ _ _)).trans lower

/-- The volume pushforward gives density of the labels. Thus the very
same marking used in the distance comparison supplies finite centers. -/
theorem outgoing_grid_centers :
    HorizontalToCenters (I := I) (J := J) (M := M) (B := B) := by
  intro G Y _ _ _ _ _ Z _ _ π₀ a b onto incoming ha hb ι hi hj g h j f hf hfj
    n α K hn hα hK tests iso μ ν _ dom hpush S q hS hq sob upper
  obtain ⟨t, ht⟩ := hpush.exists
  obtain ⟨C, hC, quad⟩ := horizontal_tensor (dense_push (g t) ht) hf hn hα hK tests
  exact outgoing_marking_and_centers π₀ a b onto incoming ha hb ι hi hj g h j f hf hfj
    C hC quad iso μ ν dom hpush hS hq sob upper

end MMPCheck.Projective
