/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorConnectionEvolutionStability
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The actual native vector connection limit evolution

The true-L² limit of the produced bounded evolutions is a single contractive,
strongly continuous semigroup, independent of the positive divergent rate sequence.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private abbrev rate (n : ℕ) : ℝ := (n : ℝ)+1
private theorem rate_pos (n : ℕ) : 0 < rate n := by positivity
private theorem rate_top : Tendsto rate atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private def limitValue (g : SmoothRiemannianMetric I M) (t : ℝ≥0) (f : TensorL2 1 0 g) :=
  Classical.choose (cauchySeq_tendsto_of_complete
    (vectorConnectionBoundedEvolution_cauchySeq g rate rate_pos rate_top f t t.property))

private theorem limitValue_tendsto (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (f : TensorL2 1 0 g) :
    Tendsto (fun n => vectorConnectionBoundedEvolution g (rate n) (rate_pos n) t f)
      atTop (𝓝 (limitValue g t f)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete
    (vectorConnectionBoundedEvolution_cauchySeq g rate rate_pos rate_top f t t.property))

private theorem limitValue_add (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (f h : TensorL2 1 0 g) :
    limitValue g t (f+h) = limitValue g t f+limitValue g t h := by
  apply tendsto_nhds_unique (limitValue_tendsto g t (f+h))
  simpa only [map_add] using (limitValue_tendsto g t f).add (limitValue_tendsto g t h)

private theorem limitValue_smul (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (c : ℝ) (f : TensorL2 1 0 g) :
    limitValue g t (c • f) = c • limitValue g t f := by
  apply tendsto_nhds_unique (limitValue_tendsto g t (c • f))
  simpa only [map_smul] using (limitValue_tendsto g t f).const_smul c

private theorem limitValue_bound (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (f : TensorL2 1 0 g) : ‖limitValue g t f‖ ≤ ‖f‖ :=
  le_of_tendsto' (limitValue_tendsto g t f).norm fun n =>
    vectorConnectionBoundedEvolution_contract g (rate n) (rate_pos n) t t.property f

/-- The actual nonnegative-time limit continuous linear evolution on the native true vector L². -/
def vectorConnectionEvolution (g : SmoothRiemannianMetric I M) (t : ℝ≥0) :
    TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g :=
  ({ toFun := limitValue g t
     map_add' := limitValue_add g t
     map_smul' := limitValue_smul g t } : TensorL2 1 0 g →ₗ[ℝ] TensorL2 1 0 g).mkContinuous 1
    (fun f => by
      change ‖limitValue g t f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using limitValue_bound g t f)

/-- Every actual limit evolution is a contraction on every native true-L² vector. -/
theorem vectorConnectionEvolution_contract (g : SmoothRiemannianMetric I M)
    (t : ℝ≥0) (f : TensorL2 1 0 g) : ‖vectorConnectionEvolution g t f‖ ≤ ‖f‖ :=
  limitValue_bound g t f

/-- The produced limit operator has norm at most one, including degenerate tangent models. -/
theorem vectorConnectionEvolution_norm_le (g : SmoothRiemannianMetric I M) (t : ℝ≥0) :
    ‖vectorConnectionEvolution g t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => by
    simpa only [one_mul] using vectorConnectionEvolution_contract g t f

/-- Every positive divergent rate sequence converges uniformly on each finite time interval. -/
theorem vectorConnectionEvolution_uniform (g : SmoothRiemannianMetric I M)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (htr : Tendsto r atTop atTop)
    (f : TensorL2 1 0 g) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ≥0, t ≤ T →
      ‖vectorConnectionBoundedEvolution g (r n) (hr n) t f-
        vectorConnectionEvolution g t f‖ < ε := by
  obtain ⟨N,hN⟩ := vectorConnectionBoundedEvolution_uniform_cauchy
    g r rate hr rate_pos htr rate_top f T T.property (ε/2) (half_pos hε)
  refine ⟨N,fun n hn t ht => ?_⟩
  have hlim := ((tendsto_const_nhds
    (x := vectorConnectionBoundedEvolution g (r n) (hr n) t f)).sub
      (limitValue_tendsto g t f)).norm
  have hb : ‖vectorConnectionBoundedEvolution g (r n) (hr n) t f-
      vectorConnectionEvolution g t f‖ ≤ ε/2 := by
    apply le_of_tendsto hlim
    exact eventually_atTop.mpr ⟨N,fun m hm => (hN n hn m hm t ⟨t.property,ht⟩).le⟩
  exact hb.trans_lt (half_lt_self hε)

/-- All positive divergent rate sequences have the same actual pointwise strong limit. -/
theorem vectorConnectionEvolution_tendsto (g : SmoothRiemannianMetric I M)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (htr : Tendsto r atTop atTop)
    (f : TensorL2 1 0 g) (t : ℝ≥0) :
    Tendsto (fun n => vectorConnectionBoundedEvolution g (r n) (hr n) t f)
      atTop (𝓝 (vectorConnectionEvolution g t f)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := vectorConnectionEvolution_uniform g r hr htr f t ε hε
  exact ⟨N,fun n hn => by simpa only [dist_eq_norm] using hN n hn t le_rfl⟩

/-- At time zero the produced limit is the actual identity on true vector L². -/
theorem vectorConnectionEvolution_zero (g : SmoothRiemannianMetric I M) :
    vectorConnectionEvolution g 0 = ContinuousLinearMap.id ℝ (TensorL2 1 0 g) := by
  ext f
  apply tendsto_nhds_unique (limitValue_tendsto g 0 f)
  simpa only [NNReal.coe_zero,vectorConnectionBoundedEvolution_zero,
    ContinuousLinearMap.id_apply] using (tendsto_const_nhds (x := f))

/-- The produced true-L² evolution is strongly continuous in nonnegative time, including zero. -/
theorem vectorConnectionEvolution_continuous (g : SmoothRiemannianMetric I M)
    (f : TensorL2 1 0 g) : Continuous (fun t : ℝ≥0 => vectorConnectionEvolution g t f) := by
  have hl : TendstoLocallyUniformly
      (fun n (t : ℝ≥0) => vectorConnectionBoundedEvolution g (rate n) (rate_pos n) t f)
      (fun t => vectorConnectionEvolution g t f) atTop := by
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε t
    obtain ⟨N,hN⟩ := vectorConnectionEvolution_uniform g rate rate_pos rate_top f (t+1) ε hε
    refine ⟨Iio (t+1),Iio_mem_nhds (by simp),eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn u hu
    simpa only [dist_eq_norm,norm_sub_rev] using hN n hn u hu.le
  apply hl.continuous
  exact (Eventually.of_forall fun n =>
    (vectorConnectionBoundedEvolution_continuous g (rate n) (rate_pos n) f).comp
      NNReal.continuous_coe).frequently

/-- Joint strong continuity follows from the actual contraction and time continuity. -/
theorem vectorConnectionEvolution_joint_continuous (g : SmoothRiemannianMetric I M) :
    Continuous (fun p : ℝ≥0 × TensorL2 1 0 g => vectorConnectionEvolution g p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ := ((continuous_snd.tendsto p).sub_const p.2).norm
  have h₂ := (((vectorConnectionEvolution_continuous g p.2).comp continuous_fst).tendsto p)
    |>.sub_const (vectorConnectionEvolution g p.1 p.2) |>.norm
  have hb := h₁.add h₂
  simp only [Function.comp_def,sub_self,norm_zero,add_zero] at hb
  apply squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hb
  have htri := norm_sub_le_norm_sub_add_norm_sub (vectorConnectionEvolution g q.1 q.2)
    (vectorConnectionEvolution g q.1 p.2) (vectorConnectionEvolution g p.1 p.2)
  have hc := vectorConnectionEvolution_contract g q.1 (q.2-p.2)
  rw [map_sub] at hc
  exact htri.trans (add_le_add hc le_rfl)

/-- The actual limit family satisfies the same-family nonnegative-time semigroup law. -/
theorem vectorConnectionEvolution_add (g : SmoothRiemannianMetric I M) (t s : ℝ≥0) :
    vectorConnectionEvolution g (t+s) =
      (vectorConnectionEvolution g t).comp (vectorConnectionEvolution g s) := by
  ext f
  have h₁ := (limitValue_tendsto g s f).sub_const (vectorConnectionEvolution g s f) |>.norm
  have h₂ := (limitValue_tendsto g t (vectorConnectionEvolution g s f)).sub_const
    (vectorConnectionEvolution g t (vectorConnectionEvolution g s f)) |>.norm
  have hb := h₁.add h₂
  change Tendsto _ atTop (𝓝 (‖vectorConnectionEvolution g s f-
    vectorConnectionEvolution g s f‖ + ‖vectorConnectionEvolution g t
      (vectorConnectionEvolution g s f)-vectorConnectionEvolution g t
        (vectorConnectionEvolution g s f)‖)) at hb
  simp only [sub_self,norm_zero,add_zero] at hb
  have he : Tendsto (fun n => vectorConnectionBoundedEvolution g (rate n) (rate_pos n) t
      (vectorConnectionBoundedEvolution g (rate n) (rate_pos n) s f)) atTop
      (𝓝 (vectorConnectionEvolution g t (vectorConnectionEvolution g s f))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hb
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (vectorConnectionBoundedEvolution g (rate n) (rate_pos n) t
        (vectorConnectionBoundedEvolution g (rate n) (rate_pos n) s f))
      (vectorConnectionBoundedEvolution g (rate n) (rate_pos n) t
        (vectorConnectionEvolution g s f))
      (vectorConnectionEvolution g t (vectorConnectionEvolution g s f))
    have hc := vectorConnectionBoundedEvolution_contract g (rate n) (rate_pos n) t t.property
      (vectorConnectionBoundedEvolution g (rate n) (rate_pos n) s f-vectorConnectionEvolution g s f)
    rw [map_sub] at hc
    exact htri.trans (add_le_add hc le_rfl)
  apply tendsto_nhds_unique (limitValue_tendsto g (t+s) f)
  simpa only [NNReal.coe_add,vectorConnectionBoundedEvolution_add,
    ContinuousLinearMap.comp_apply] using he

/-- Canonical-rate convergence uniquely determines the whole produced family of native operators. -/
theorem vectorConnectionEvolution_unique (g : SmoothRiemannianMetric I M)
    (K : ℝ≥0 → (TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g))
    (hK : ∀ (t : ℝ≥0) (f : TensorL2 1 0 g),
      Tendsto (fun n : ℕ => vectorConnectionBoundedEvolution g ((n : ℝ)+1) (by positivity) t f)
        atTop (𝓝 (K t f))) : K = vectorConnectionEvolution g := by
  funext t
  ext f
  exact tendsto_nhds_unique (hK t f) (limitValue_tendsto g t f)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
