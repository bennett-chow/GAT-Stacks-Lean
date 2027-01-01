/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeBoundedEvolution
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Native relative evolution stability and the whole-rate limit

The actual rate-one native resolvent supplies the dense core. The same bounded
generators and their physical evolutions are used throughout.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual rate-one native approximation has dense range in the relative H¹ domain. -/
theorem scalarRelativeVariationalSolution_one_comp_denseRange
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    DenseRange ((scalarRelativeVariationalSolution g D 1 zero_lt_one).comp
      ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL)) := by
  rw [scalarRelativeVariationalSolution_one]
  let J := (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  have hi : Function.Injective (J.adjoint.comp J) :=
    J.adjoint_comp_self_injective_iff.mpr (scalarRelativeFormDomain_scalarH1ToL2_injective g D)
  have ha : (J.adjoint.comp J).adjoint = J.adjoint.comp J := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have h := (J.adjoint.comp J).orthogonal_ker
  rw [LinearMap.ker_eq_bot.mpr hi, Submodule.bot_orthogonal_eq_top, ha] at h
  exact (Submodule.dense_iff_topologicalClosure_eq_top (s := (J.adjoint.comp J).range)).mpr
    h.symm

/-- On the actual rate-one range the bounded generator has the exact native residual formula. -/
theorem scalarRelativeBoundedGenerator_rate_one
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    let a := scalarRelativeVariationalSolution g D 1 zero_lt_one (scalarH1ToL2 g b)
    scalarRelativeBoundedGenerator g D r hr a =
      scalarRelativeVariationalSolution g D r hr (r • scalarH1ToL2 g (b - a)) := by
  dsimp only
  have h := scalarRelativeVariationalSolution_smul_residual g D r hr (scalarH1ToL2 g b)
  dsimp only at h
  change r • (scalarRelativeVariationalSolution g D 1 zero_lt_one (scalarH1ToL2 g b) -
    scalarRelativeVariationalSolution g D r hr
      (r • scalarH1ToL2 g
        (scalarRelativeVariationalSolution g D 1 zero_lt_one (scalarH1ToL2 g b)))) = _
  rw [h]
  simp only [map_sub, map_smul]

/-- The bounded generators converge on the same dense rate-one native range. -/
theorem tendsto_scalarRelativeBoundedGenerator_rate_one
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D) :
    let a := scalarRelativeVariationalSolution g D 1 zero_lt_one (scalarH1ToL2 g b)
    Tendsto (fun r : Set.Ioi (0 : ℝ) => scalarRelativeBoundedGenerator g D r r.property a)
      atTop (𝓝 (b - a)) := by
  dsimp only
  convert tendsto_scalarRelativeVariationalSolution_smul g D
    (b - scalarRelativeVariationalSolution g D 1 zero_lt_one (scalarH1ToL2 g b)) using 1
  funext r
  exact scalarRelativeBoundedGenerator_rate_one g D r r.property b

/-- The original relative bounded generators commute at all positive rates. -/
theorem scalarRelativeBoundedGenerator_commute (g : SmoothRiemannianMetric I M)
    (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Commute (scalarRelativeBoundedGenerator g D r hr)
      (scalarRelativeBoundedGenerator g D s hs) := by
  let F := scalarRelativeToL2 g D
  let Kr := r • (ContinuousLinearMap.id ℝ (scalarRelativeL2Domain g D) -
    r • scalarRelativeImageResolvent g D r hr)
  let Ks := s • (ContinuousLinearMap.id ℝ (scalarRelativeL2Domain g D) -
    s • scalarRelativeImageResolvent g D s hs)
  have hc : Commute (scalarRelativeImageResolvent g D r hr)
      (scalarRelativeImageResolvent g D s hs) := scalarRelativeImageResolvent_commute g D r s hr hs
  have hk : Commute Kr Ks :=
    (((Commute.one_left _).sub_left
      ((Commute.one_right _).sub_right ((hc.smul_left r).smul_right s))).smul_left r).smul_right s
  have hFr (b : scalarRelativeFormDomain g D) :
      F (scalarRelativeBoundedGenerator g D r hr b) = Kr (F b) :=
    congrArg (fun A : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeL2Domain g D => A b)
      (scalarRelativeToL2_comp_boundedGenerator g D r hr)
  have hFs (b : scalarRelativeFormDomain g D) :
      F (scalarRelativeBoundedGenerator g D s hs b) = Ks (F b) :=
    congrArg (fun A : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeL2Domain g D => A b)
      (scalarRelativeToL2_comp_boundedGenerator g D s hs)
  apply ContinuousLinearMap.ext
  intro b
  apply scalarRelativeToL2_injective g D
  change F (scalarRelativeBoundedGenerator g D r hr
      (scalarRelativeBoundedGenerator g D s hs b)) =
    F (scalarRelativeBoundedGenerator g D s hs (scalarRelativeBoundedGenerator g D r hr b))
  rw [hFr, hFs, hFs, hFr]
  exact congrArg (fun A : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D => A (F b))
    hk.eq

/-- Every bounded generator commutes with each actual relative exponential. -/
theorem scalarRelativeBoundedGenerator_commute_evolution
    (g : SmoothRiemannianMetric I M) (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (t : ℝ) : Commute (scalarRelativeBoundedGenerator g D r hr)
      (scalarRelativeBoundedEvolution g D s hs t) := by
  let : NormedAlgebra ℚ (scalarRelativeFormDomain g D →L[ℝ]
      scalarRelativeFormDomain g D) := .restrictScalars ℚ ℝ _
  exact ((scalarRelativeBoundedGenerator_commute g D r s hr hs).smul_right (-t)).exp_right

private theorem hasDerivAt_scalarRelativeBoundedEvolution_interpolation
    (g : SmoothRiemannianMetric I M) (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (b : scalarRelativeFormDomain g D) (t x : ℝ) :
    HasDerivAt (fun y => scalarRelativeBoundedEvolution g D r hr (t - y)
      (scalarRelativeBoundedEvolution g D s hs y b))
      (scalarRelativeBoundedEvolution g D r hr (t - x)
        (scalarRelativeBoundedEvolution g D s hs x
          ((scalarRelativeBoundedGenerator g D r hr - scalarRelativeBoundedGenerator g D s hs) b)))
      x := by
  have hvr : HasDerivAt (fun y => scalarRelativeBoundedEvolution g D r hr (t - y))
      ((scalarRelativeBoundedEvolution g D r hr (t - x)).comp
        (scalarRelativeBoundedGenerator g D r hr)) x := by
    have h := (hasDerivAt_exp_smul_const (scalarRelativeBoundedGenerator g D r hr) (x - t)).scomp
      x ((hasDerivAt_id x).sub_const t)
    convert h using 1
    · funext y
      simp only [scalarRelativeBoundedEvolution, neg_sub, Function.comp_apply, id_eq]
    · simp only [scalarRelativeBoundedEvolution, neg_sub, one_smul]
      rfl
  have hc := (scalarRelativeBoundedGenerator_commute_evolution g D r s hr hs x).sub_left
    (scalarRelativeBoundedGenerator_commute_evolution g D s s hs hs x)
  have he := congrArg (fun A : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeFormDomain g D =>
    A b) hc.eq
  have h := hvr.clm_apply (hasDerivAt_scalarRelativeBoundedEvolution g D s hs b x)
  convert h using 1
  simpa only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
    sub_apply, map_sub, map_neg, add_apply, neg_apply, map_add, sub_eq_add_neg] using
      congrArg (scalarRelativeBoundedEvolution g D r hr (t - x)) he.symm

/-- Two bounded trajectories differ by at most time times the difference of their generators. -/
theorem norm_scalarRelativeBoundedEvolution_sub_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (b : scalarRelativeFormDomain g D) (t : ℝ) (ht : 0 ≤ t) :
    ‖scalarRelativeBoundedEvolution g D r hr t b - scalarRelativeBoundedEvolution g D s hs t b‖ ≤
      t * ‖(scalarRelativeBoundedGenerator g D r hr -
        scalarRelativeBoundedGenerator g D s hs) b‖ := by
  have hd := hasDerivAt_scalarRelativeBoundedEvolution_interpolation g D r s hr hs b t
  have hb : ∀ x ∈ Set.Ico (0 : ℝ) t,
      ‖scalarRelativeBoundedEvolution g D r hr (t - x)
        (scalarRelativeBoundedEvolution g D s hs x
          ((scalarRelativeBoundedGenerator g D r hr -
            scalarRelativeBoundedGenerator g D s hs) b))‖ ≤
        ‖(scalarRelativeBoundedGenerator g D r hr -
          scalarRelativeBoundedGenerator g D s hs) b‖ := by
    intro x hx
    have h1 := (scalarRelativeBoundedEvolution g D r hr (t - x)).le_of_opNorm_le
      (norm_scalarRelativeBoundedEvolution_le g D r hr (t - x) (by linarith [hx.2]))
      (scalarRelativeBoundedEvolution g D s hs x
        ((scalarRelativeBoundedGenerator g D r hr - scalarRelativeBoundedGenerator g D s hs) b))
    have h2 := (scalarRelativeBoundedEvolution g D s hs x).le_of_opNorm_le
      (norm_scalarRelativeBoundedEvolution_le g D s hs x hx.1)
      ((scalarRelativeBoundedGenerator g D r hr - scalarRelativeBoundedGenerator g D s hs) b)
    simpa only [one_mul] using h1.trans (by simpa only [one_mul] using h2)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (hd x).hasDerivWithinAt) hb t ⟨ht, le_rfl⟩
  simpa only [sub_self, sub_zero, scalarRelativeBoundedEvolution_zero,
    ContinuousLinearMap.id_apply, norm_sub_rev, mul_comm] using h

/-- The whole positive-rate family is uniformly Cauchy on every compact forward time interval. -/
theorem scalarRelativeBoundedEvolution_uniform_cauchy
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D)
    (Tmax ε : ℝ) (hT : 0 ≤ Tmax) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (r s : ℝ) (hr : 0 < r) (hs : 0 < s), R ≤ r → R ≤ s →
      ∀ t ∈ Set.Icc (0 : ℝ) Tmax,
        ‖scalarRelativeBoundedEvolution g D r hr t b -
          scalarRelativeBoundedEvolution g D s hs t b‖ < ε := by
  obtain ⟨a, ha⟩ := (scalarRelativeVariationalSolution_one_comp_denseRange g D).exists_dist_lt
    b (show 0 < ε / 8 by positivity)
  let v := scalarRelativeVariationalSolution g D 1 zero_lt_one (scalarH1ToL2 g a)
  change dist b v < ε / 8 at ha
  rw [dist_eq_norm] at ha
  let δ := ε / (8 * (Tmax + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc := tendsto_scalarRelativeBoundedGenerator_rate_one g D a
  change Tendsto (fun r : Set.Ioi (0 : ℝ) =>
    scalarRelativeBoundedGenerator g D r r.property v) atTop (𝓝 (a - v)) at hc
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hc) δ hδ)
  refine ⟨R, R.property, ?_⟩
  intro r s hr hs hRr hRs t ht
  have hBr := hR ⟨r, hr⟩ hRr
  have hBs := hR ⟨s, hs⟩ hRs
  rw [dist_eq_norm] at hBr hBs
  have hgen : ‖(scalarRelativeBoundedGenerator g D r hr -
      scalarRelativeBoundedGenerator g D s hs) v‖ ≤ 2 * δ := by
    change ‖scalarRelativeBoundedGenerator g D r hr v -
      scalarRelativeBoundedGenerator g D s hs v‖ ≤ _
    calc
      _ ≤ ‖scalarRelativeBoundedGenerator g D r hr v - (a - v)‖ +
          ‖(a - v) - scalarRelativeBoundedGenerator g D s hs v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ := by rw [norm_sub_rev (a - v)]; linarith
  have hv := norm_scalarRelativeBoundedEvolution_sub_le g D r s hr hs v t ht.1
  have hrv : ‖scalarRelativeBoundedEvolution g D r hr t (b - v)‖ ≤ ‖b - v‖ := by
    simpa only [one_mul] using (scalarRelativeBoundedEvolution g D r hr t).le_of_opNorm_le
      (norm_scalarRelativeBoundedEvolution_le g D r hr t ht.1) (b - v)
  have hsv : ‖scalarRelativeBoundedEvolution g D s hs t (b - v)‖ ≤ ‖b - v‖ := by
    simpa only [one_mul] using (scalarRelativeBoundedEvolution g D s hs t).le_of_opNorm_le
      (norm_scalarRelativeBoundedEvolution_le g D s hs t ht.1) (b - v)
  have he := norm_sub_le_norm_sub_add_norm_sub (scalarRelativeBoundedEvolution g D r hr t b)
    (scalarRelativeBoundedEvolution g D r hr t v)
    (scalarRelativeBoundedEvolution g D s hs t b)
  have he' := norm_sub_le_norm_sub_add_norm_sub (scalarRelativeBoundedEvolution g D r hr t v)
    (scalarRelativeBoundedEvolution g D s hs t v)
    (scalarRelativeBoundedEvolution g D s hs t b)
  rw [← map_sub] at he
  rw [norm_sub_rev (scalarRelativeBoundedEvolution g D s hs t v), ← map_sub] at he'
  have hb := mul_le_mul_of_nonneg_left hgen ht.1
  have hsmall : t * (2 * δ) ≤ ε / 4 := by
    have hid : δ * (8 * (Tmax + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr ht.2)]
  linarith

private theorem uniformCauchySeqOn_scalarRelativeBoundedEvolution
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D)
    (Tmax : NNReal) : UniformCauchySeqOn
      (fun (r : Set.Ioi (0 : ℝ)) (t : NNReal) =>
        scalarRelativeBoundedEvolution g D r r.property t b) atTop (Set.Iic Tmax) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨R, hR, h⟩ := scalarRelativeBoundedEvolution_uniform_cauchy g D b Tmax ε Tmax.property hε
  refine ⟨⟨R, hR⟩, ?_⟩
  intro r hr s hs t ht
  simpa only [dist_eq_norm] using h r s r.property s.property hr hs t ⟨t.property, ht⟩

private theorem tendsto_scalarRelativeBoundedEvolution_limUnder
    (g : SmoothRiemannianMetric I M) (D : Set M) (t : NNReal)
    (b : scalarRelativeFormDomain g D) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) => scalarRelativeBoundedEvolution g D r r.property t b)
      atTop (𝓝 (limUnder atTop
        (fun r : Set.Ioi (0 : ℝ) => scalarRelativeBoundedEvolution g D r r.property t b))) := by
  have hc : CauchySeq (fun r : Set.Ioi (0 : ℝ) =>
      scalarRelativeBoundedEvolution g D r r.property t b) :=
    (uniformCauchySeqOn_scalarRelativeBoundedEvolution g D b t).cauchySeq
      (x := t) (show t ∈ Set.Iic t from (le_rfl : t ≤ t))
  exact CauchySeq.tendsto_limUnder (β := Set.Ioi (0 : ℝ))
    (u := fun r => scalarRelativeBoundedEvolution g D r r.property t b) hc

/-- The relative evolution is the whole positive-rate limit on the original native H¹ carrier. -/
def scalarRelativeEvolution (g : SmoothRiemannianMetric I M) (D : Set M) (t : NNReal) :
    scalarRelativeFormDomain g D →L[ℝ] scalarRelativeFormDomain g D :=
  ContinuousLinearMap.ofTendstoOfBoundedRange
    (fun b => limUnder atTop (fun r : Set.Ioi (0 : ℝ) =>
      scalarRelativeBoundedEvolution g D r r.property t b))
    (fun r : Set.Ioi (0 : ℝ) => scalarRelativeBoundedEvolution g D r r.property t)
    (tendsto_pi_nhds.mpr (tendsto_scalarRelativeBoundedEvolution_limUnder g D t))
    (isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨r, rfl⟩
      exact norm_scalarRelativeBoundedEvolution_le g D r r.property t t.property⟩)

/-- The approximants converge pointwise to the actual constructed native evolution. -/
theorem tendsto_scalarRelativeBoundedEvolution (g : SmoothRiemannianMetric I M) (D : Set M)
    (t : NNReal) (b : scalarRelativeFormDomain g D) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) => scalarRelativeBoundedEvolution g D r r.property t b)
      atTop (𝓝 (scalarRelativeEvolution g D t b)) :=
  tendsto_scalarRelativeBoundedEvolution_limUnder g D t b

/-- Convergence to the native evolution is uniform on every compact forward time interval. -/
theorem tendstoUniformlyOn_scalarRelativeBoundedEvolution
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D)
    (Tmax : NNReal) : TendstoUniformlyOn
      (fun (r : Set.Ioi (0 : ℝ)) (t : NNReal) =>
        scalarRelativeBoundedEvolution g D r r.property t b)
      (fun t : NNReal => scalarRelativeEvolution g D t b) atTop (Set.Iic Tmax) :=
  (uniformCauchySeqOn_scalarRelativeBoundedEvolution g D b Tmax).tendstoUniformlyOn_of_tendsto
    (fun t _ => tendsto_scalarRelativeBoundedEvolution g D t b)

/-- The native evolution is the identity at zero. -/
@[simp] theorem scalarRelativeEvolution_zero (g : SmoothRiemannianMetric I M) (D : Set M) :
    scalarRelativeEvolution g D 0 = ContinuousLinearMap.id ℝ (scalarRelativeFormDomain g D) := by
  apply ContinuousLinearMap.ext
  intro b
  change scalarRelativeEvolution g D 0 b = b
  apply tendsto_nhds_unique (tendsto_scalarRelativeBoundedEvolution g D 0 b)
  convert (tendsto_const_nhds : Tendsto (fun _ : Set.Ioi (0 : ℝ) => b) atTop (𝓝 b)) using 1
  funext r
  exact congrArg (fun A : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeFormDomain g D =>
    A b) (scalarRelativeBoundedEvolution_zero g D r r.property)

/-- The limiting native evolution is contractive. -/
theorem norm_scalarRelativeEvolution_le (g : SmoothRiemannianMetric I M) (D : Set M)
    (t : NNReal) : ‖scalarRelativeEvolution g D t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro b
  apply le_of_tendsto (tendsto_scalarRelativeBoundedEvolution g D t b).norm
  exact Eventually.of_forall fun r =>
    (scalarRelativeBoundedEvolution g D r r.property t).le_of_opNorm_le
     (norm_scalarRelativeBoundedEvolution_le g D r r.property t t.property) b

/-- The native limit has the semigroup law on all nonnegative times. -/
theorem scalarRelativeEvolution_add (g : SmoothRiemannianMetric I M) (D : Set M)
    (s t : NNReal) : scalarRelativeEvolution g D (s + t) =
      (scalarRelativeEvolution g D s).comp (scalarRelativeEvolution g D t) := by
  apply ContinuousLinearMap.ext
  intro b
  have hzero : Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      scalarRelativeBoundedEvolution g D r r.property s
        (scalarRelativeBoundedEvolution g D r r.property t b - scalarRelativeEvolution g D t b))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _
      (show Tendsto (fun r : Set.Ioi (0 : ℝ) =>
        ‖scalarRelativeBoundedEvolution g D r r.property t b - scalarRelativeEvolution g D t b‖)
        atTop (𝓝 0) from by
          simpa only [sub_self, norm_zero] using
            ((tendsto_scalarRelativeBoundedEvolution g D t b).sub
              (tendsto_const_nhds (x := scalarRelativeEvolution g D t b))).norm)
    intro r
    simpa only [one_mul] using (scalarRelativeBoundedEvolution g D r r.property s).le_of_opNorm_le
       (norm_scalarRelativeBoundedEvolution_le g D r r.property s s.property) _
  have hlim := hzero.add
    (tendsto_scalarRelativeBoundedEvolution g D s (scalarRelativeEvolution g D t b))
  simp only [map_sub, sub_add_cancel, zero_add] at hlim
  change scalarRelativeEvolution g D (s + t) b =
    scalarRelativeEvolution g D s (scalarRelativeEvolution g D t b)
  apply tendsto_nhds_unique (tendsto_scalarRelativeBoundedEvolution g D (s + t) b)
  convert hlim using 1
  funext r
  exact congrArg (fun A : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeFormDomain g D =>
    A b) (scalarRelativeBoundedEvolution_add g D r r.property s t)

/-- Each native trajectory of the constructed limit is continuous, including at time zero. -/
theorem continuous_scalarRelativeEvolution (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) : Continuous (fun t : NNReal =>
      scalarRelativeEvolution g D t b) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc := (tendstoUniformlyOn_scalarRelativeBoundedEvolution g D b (t + 1)).continuousOn
    (Eventually.of_forall (fun r : Set.Ioi (0 : ℝ) =>
      ((continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_scalarRelativeBoundedEvolution g D r r.property b x).continuousAt).comp
          continuous_subtype_val).continuousOn)).frequently
  exact (hc.continuousWithinAt (by simp)).continuousAt (Iic_mem_nhds (by simp))

/-- The original physical mass, energy, and native norm decrease along the same limiting orbit. -/
theorem scalarRelativeEvolution_mass_energy_norm_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (b : scalarRelativeFormDomain g D)
    (s t : NNReal) (hst : s ≤ t) :
    ‖scalarH1ToL2 g (scalarRelativeEvolution g D t b)‖ ^ 2 ≤
        ‖scalarH1ToL2 g (scalarRelativeEvolution g D s b)‖ ^ 2 ∧
      scalarMinimalEnergy g (scalarRelativeEvolution g D t b) (scalarRelativeEvolution g D t b) ≤
        scalarMinimalEnergy g (scalarRelativeEvolution g D s b) (scalarRelativeEvolution g D s b) ∧
      ‖scalarRelativeEvolution g D t b‖ ≤ ‖scalarRelativeEvolution g D s b‖ := by
  have hs := tendsto_scalarRelativeBoundedEvolution g D s b
  have ht := tendsto_scalarRelativeBoundedEvolution g D t b
  have hmass : Continuous (fun u : scalarRelativeFormDomain g D =>
      ‖scalarH1ToL2 g u‖ ^ 2) :=
    ((scalarH1ToL2 g).continuous.comp continuous_subtype_val).norm.pow 2
  have henergy : Continuous (fun u : scalarRelativeFormDomain g D =>
      scalarMinimalEnergy g u u) :=
    ((scalarMinimalEnergy g).continuous.comp continuous_subtype_val).clm_apply
      continuous_subtype_val
  refine ⟨le_of_tendsto_of_tendsto (hmass.tendsto _ |>.comp ht)
    (hmass.tendsto _ |>.comp hs) ?_,
    le_of_tendsto_of_tendsto (henergy.tendsto _ |>.comp ht)
      (henergy.tendsto _ |>.comp hs) ?_,
    le_of_tendsto_of_tendsto ht.norm hs.norm ?_⟩
  · exact Eventually.of_forall fun r =>
      antitone_scalarRelativeBoundedEvolution_mass g D r r.property b hst
  · exact Eventually.of_forall fun r =>
      antitone_scalarRelativeBoundedEvolution_energy g D r r.property b hst
  · exact Eventually.of_forall fun r =>
      antitone_scalarRelativeBoundedEvolution_norm g D r r.property b hst

/-- Inputs of zero original energy are fixed by the actual limiting evolution. -/
theorem scalarRelativeEvolution_eq_of_energy_eq_zero (g : SmoothRiemannianMetric I M)
    (D : Set M) (b : scalarRelativeFormDomain g D) (hb : scalarMinimalEnergy g b b = 0)
    (t : NNReal) : scalarRelativeEvolution g D t b = b := by
  apply tendsto_nhds_unique (tendsto_scalarRelativeBoundedEvolution g D t b)
  convert (tendsto_const_nhds : Tendsto (fun _ : Set.Ioi (0 : ℝ) => b) atTop (𝓝 b)) using 1
  funext r
  exact scalarRelativeBoundedEvolution_eq_of_generator_eq_zero g D r r.property b
    (scalarRelativeBoundedGenerator_eq_zero_of_energy_eq_zero g D r r.property b hb) t

/-- A family with the same actual approximant limits equals the constructed evolution. -/
theorem scalarRelativeEvolution_unique (g : SmoothRiemannianMetric I M) (D : Set M)
    (W : NNReal → scalarRelativeFormDomain g D →L[ℝ] scalarRelativeFormDomain g D)
    (hW : ∀ (b : scalarRelativeFormDomain g D) (t : NNReal), Tendsto
      (fun r : Set.Ioi (0 : ℝ) => scalarRelativeBoundedEvolution g D r r.property t b)
      atTop (𝓝 (W t b))) : W = scalarRelativeEvolution g D := by
  funext t
  apply ContinuousLinearMap.ext
  intro b
  exact tendsto_nhds_unique (hW b t) (tendsto_scalarRelativeBoundedEvolution g D t b)

/-- A nonzero initial scalar has nonzero limiting trajectories for all sufficiently small times. -/
theorem scalarRelativeEvolution_eventually_ne_zero (g : SmoothRiemannianMetric I M)
    (D : Set M) (b : scalarRelativeFormDomain g D) (hb : b ≠ 0) :
    ∀ᶠ t : NNReal in 𝓝 0, scalarRelativeEvolution g D t b ≠ 0 := by
  apply (continuous_scalarRelativeEvolution g D b).continuousAt.eventually_ne
  simpa only [scalarRelativeEvolution_zero, ContinuousLinearMap.id_apply] using hb

/-- The limiting evolution on the empty relative domain vanishes. -/
@[simp] theorem scalarRelativeEvolution_empty (g : SmoothRiemannianMetric I M)
    (t : NNReal) (b : scalarRelativeFormDomain g ∅) :
    scalarRelativeEvolution g ∅ t b = 0 := by
  apply Subtype.ext
  have h := (scalarRelativeEvolution g ∅ t b).property
  simpa only [scalarRelativeFormDomain_empty, Submodule.mem_bot, Submodule.coe_zero] using h

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
