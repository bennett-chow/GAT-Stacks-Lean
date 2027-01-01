/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeL2Evolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Physical energy of the relative scalar evolution

The bounded physical mass identity passes to the same native evolution. Its
finite-time energy estimate extends that trajectory to arbitrary original relative L²
data as a bounded operator into the actual time H¹ space. Faithful realization,
energy and weak identities on every subinterval, and uniqueness concern this same
trajectory; no initial H¹ membership or pointwise smoothing is assumed.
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

private theorem continuous_bounded_mixed_energy
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) :
    Continuous (fun s : ℝ => scalarMinimalEnergy g
      (scalarRelativeVariationalSolution g D r hr
        (r • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr s b)))
      (scalarRelativeBoundedEvolution g D r hr s b)) := by
  have hc : Continuous (fun s : ℝ => scalarRelativeBoundedEvolution g D r hr s b) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_scalarRelativeBoundedEvolution g D r hr b s).continuousAt
  have hv := continuous_subtype_val.comp hc
  exact ((scalarMinimalEnergy g).continuous.comp (continuous_subtype_val.comp
    ((scalarRelativeVariationalSolution g D r hr).continuous.comp
      (((scalarH1ToL2 g).continuous.comp hv).const_smul r)))).clm_apply hv

private theorem bounded_mass_integral
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b : scalarRelativeFormDomain g D) (t : ℝ) :
    ‖scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr t b)‖ ^ 2 +
      2 * (∫ s in (0 : ℝ)..t, scalarMinimalEnergy g
        (scalarRelativeVariationalSolution g D r hr
          (r • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr s b)))
        (scalarRelativeBoundedEvolution g D r hr s b)) = ‖scalarH1ToL2 g b‖ ^ 2 := by
  have hi := (continuous_bounded_mixed_energy g D r hr b).intervalIntegrable (μ := volume) 0 t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_scalarRelativeBoundedEvolution_mass g D r hr b s)
    (hi.const_mul (-2))
  rw [intervalIntegral.integral_const_mul, scalarRelativeBoundedEvolution_zero,
    ContinuousLinearMap.id_apply] at h
  linarith

private theorem tendsto_regularized_bounded_evolution
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (t : NNReal) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) => scalarRelativeVariationalSolution g D r r.property
      ((r : ℝ) • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r r.property t b)))
      atTop (𝓝 (scalarRelativeEvolution g D t b)) := by
  let W := scalarRelativeEvolution g D t b
  have hz : Tendsto (fun r : Set.Ioi (0 : ℝ) =>
      scalarRelativeVariationalSolution g D r r.property
        ((r : ℝ) • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r r.property t b - W)))
      atTop (𝓝 0) := by
    have hbound (r : Set.Ioi (0 : ℝ)) :=
      scalarRelativeVariationalSolution_smul_norm_le g D r r.property
        (scalarRelativeBoundedEvolution g D r r.property t b - W)
    have hn : Tendsto (fun r : Set.Ioi (0 : ℝ) =>
        ‖scalarRelativeBoundedEvolution g D r r.property t b - W‖) atTop (𝓝 0) := by
      simpa only [W, sub_self, norm_zero] using
        ((tendsto_scalarRelativeBoundedEvolution g D t b).sub
          (tendsto_const_nhds (x := W))).norm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hbound hn)
  have h := hz.add (tendsto_scalarRelativeVariationalSolution_smul g D W)
  simpa only [Submodule.coe_sub, map_sub, smul_sub, sub_add_cancel, zero_add] using h

private theorem tendsto_bounded_mixed_energy
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (t : NNReal) :
    Tendsto (fun r : Set.Ioi (0 : ℝ) => scalarMinimalEnergy g
      (scalarRelativeVariationalSolution g D r r.property
        ((r : ℝ) • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r r.property t b)))
      (scalarRelativeBoundedEvolution g D r r.property t b)) atTop
      (𝓝 (scalarMinimalEnergy g (scalarRelativeEvolution g D t b)
        (scalarRelativeEvolution g D t b))) := by
  have hpair : Continuous (fun p : scalarRelativeFormDomain g D ×
      scalarRelativeFormDomain g D => scalarMinimalEnergy g p.1 p.2) :=
    ((scalarMinimalEnergy g).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).clm_apply
        (continuous_subtype_val.comp continuous_snd)
  have hu := tendsto_regularized_bounded_evolution g D b t
  have hv := tendsto_scalarRelativeBoundedEvolution g D t b
  have hp := hu.prodMk_nhds hv
  have h := (hpair.tendsto (scalarRelativeEvolution g D t b,
    scalarRelativeEvolution g D t b)).comp hp
  simpa only [Function.comp_def] using h

/-- The actual native evolution has the exact physical mass and energy identity. -/
theorem scalarRelativeEvolution_energy_identity
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (t : NNReal) :
    IntervalIntegrable (fun s : ℝ => scalarMinimalEnergy g
      (scalarRelativeEvolution g D (Real.toNNReal s) b)
      (scalarRelativeEvolution g D (Real.toNNReal s) b)) volume 0 (t : ℝ) ∧
    ‖scalarH1ToL2 g (scalarRelativeEvolution g D t b)‖ ^ 2 +
      2 * (∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g
        (scalarRelativeEvolution g D (Real.toNNReal s) b)
        (scalarRelativeEvolution g D (Real.toNNReal s) b)) = ‖scalarH1ToL2 g b‖ ^ 2 := by
  have hc := continuous_subtype_val.comp
    ((continuous_scalarRelativeEvolution g D b).comp continuous_real_toNNReal)
  have he := ((scalarMinimalEnergy g).continuous.comp hc).clm_apply hc
  refine ⟨he.intervalIntegrable 0 t, ?_⟩
  have hInt := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop (α := Set.Ioi (0 : ℝ)))
    (a := 0) (b := (t : ℝ))
    (F := fun r s => scalarMinimalEnergy g
      (scalarRelativeVariationalSolution g D r r.property
        ((r : ℝ) • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r r.property s b)))
      (scalarRelativeBoundedEvolution g D r r.property s b))
    (f := fun s => scalarMinimalEnergy g
      (scalarRelativeEvolution g D (Real.toNNReal s) b)
      (scalarRelativeEvolution g D (Real.toNNReal s) b))
    (fun _ => ‖scalarMinimalEnergy g‖ * ‖b‖ * ‖b‖)
    (Eventually.of_forall fun r =>
      (continuous_bounded_mixed_energy g D r r.property b).aestronglyMeasurable) ?_
    intervalIntegrable_const ?_
  · have hm := (((scalarH1ToL2 g).continuous.comp continuous_subtype_val).tendsto _ |>.comp
      (tendsto_scalarRelativeBoundedEvolution g D t b)).norm.pow 2
    have htot := hm.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hInt)
    apply tendsto_nhds_unique htot
    convert (tendsto_const_nhds : Tendsto
      (fun _ : Set.Ioi (0 : ℝ) => ‖scalarH1ToL2 g b‖ ^ 2) atTop
      (𝓝 (‖scalarH1ToL2 g b‖ ^ 2))) using 1
    funext r
    exact bounded_mass_integral g D r r.property b t
  · refine Eventually.of_forall fun r => Eventually.of_forall fun s hs => ?_
    have hs0 : 0 ≤ s := le_of_lt ((uIoc_of_le t.property ▸ hs).1)
    have hv : ‖scalarRelativeBoundedEvolution g D r r.property s b‖ ≤ ‖b‖ := by
      simpa only [one_mul] using
        (scalarRelativeBoundedEvolution g D r r.property s).le_of_opNorm_le
          (norm_scalarRelativeBoundedEvolution_le g D r r.property s hs0) b
    have hu := (scalarRelativeVariationalSolution_smul_norm_le g D r r.property
      (scalarRelativeBoundedEvolution g D r r.property s b)).trans hv
    exact (scalarMinimalEnergy g).le_opNorm₂ _ _ |>.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) hv
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  · refine Eventually.of_forall fun s hs => ?_
    have hs0 : 0 ≤ s := le_of_lt ((uIoc_of_le t.property ▸ hs).1)
    convert tendsto_bounded_mixed_energy g D b (Real.toNNReal s) using 1
    simp only [Real.coe_toNNReal s hs0]

private theorem continuous_bounded_test_energy
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b a : scalarRelativeFormDomain g D) :
    Continuous (fun s : ℝ => scalarMinimalEnergy g
      (scalarRelativeVariationalSolution g D r hr
        (r • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr s b))) a) := by
  have hc : Continuous (fun s : ℝ => scalarRelativeBoundedEvolution g D r hr s b) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_scalarRelativeBoundedEvolution g D r hr b s).continuousAt
  exact ((scalarMinimalEnergy g).flip a).continuous.comp (continuous_subtype_val.comp
    ((scalarRelativeVariationalSolution g D r hr).continuous.comp
      (((scalarH1ToL2 g).continuous.comp (continuous_subtype_val.comp hc)).const_smul r)))

private theorem bounded_weak_integral
    (g : SmoothRiemannianMetric I M) (D : Set M) (r : ℝ) (hr : 0 < r)
    (b a : scalarRelativeFormDomain g D) (t : ℝ) :
    ⟪scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr t b), scalarH1ToL2 g a⟫_ℝ -
      ⟪scalarH1ToL2 g b, scalarH1ToL2 g a⟫_ℝ =
      -(∫ s in (0 : ℝ)..t, scalarMinimalEnergy g
        (scalarRelativeVariationalSolution g D r hr
          (r • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr s b))) a) := by
  have hd (s : ℝ) : HasDerivAt
      (fun v => ⟪scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr v b),
        scalarH1ToL2 g a⟫_ℝ)
      (-scalarMinimalEnergy g (scalarRelativeVariationalSolution g D r hr
        (r • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r hr s b))) a) s := by
    have hv := (scalarRelativeFormDomain g D).subtypeL.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_scalarRelativeBoundedEvolution g D r hr b s)
    have hu := (scalarH1ToL2 g).hasFDerivAt.comp_hasDerivAt s hv
    have h := hu.inner ℝ (hasDerivAt_const s (scalarH1ToL2 g a))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      map_neg, inner_neg_left, inner_zero_right, add_zero, zero_add,
      scalarRelativeBoundedGenerator_inner] using h
  have hi := (continuous_bounded_test_energy g D r hr b a).intervalIntegrable (μ := volume) 0 t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi.neg
  rw [intervalIntegral.integral_neg, scalarRelativeBoundedEvolution_zero,
    ContinuousLinearMap.id_apply] at h
  exact h.symm

/-- The native trajectory satisfies the original relative weak equation for every native test. -/
theorem scalarRelativeEvolution_weak_identity
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (b a : scalarRelativeFormDomain g D) (t : NNReal) :
    IntervalIntegrable (fun s : ℝ => scalarMinimalEnergy g
      (scalarRelativeEvolution g D (Real.toNNReal s) b) a) volume 0 (t : ℝ) ∧
    ⟪scalarH1ToL2 g (scalarRelativeEvolution g D t b), scalarH1ToL2 g a⟫_ℝ -
      ⟪scalarH1ToL2 g b, scalarH1ToL2 g a⟫_ℝ =
      -(∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g
        (scalarRelativeEvolution g D (Real.toNNReal s) b) a) := by
  have hc := continuous_subtype_val.comp
    ((continuous_scalarRelativeEvolution g D b).comp continuous_real_toNNReal)
  have he := ((scalarMinimalEnergy g).flip a).continuous.comp hc
  refine ⟨he.intervalIntegrable 0 t, ?_⟩
  have hInt := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop (α := Set.Ioi (0 : ℝ))) (a := 0) (b := (t : ℝ))
    (F := fun r s => scalarMinimalEnergy g
      (scalarRelativeVariationalSolution g D r r.property
        ((r : ℝ) • scalarH1ToL2 g (scalarRelativeBoundedEvolution g D r r.property s b))) a)
    (f := fun s => scalarMinimalEnergy g (scalarRelativeEvolution g D (Real.toNNReal s) b) a)
    (fun _ => ‖scalarMinimalEnergy g‖ * ‖b‖ * ‖a‖)
    (Eventually.of_forall fun r =>
      (continuous_bounded_test_energy g D r r.property b a).aestronglyMeasurable)
    ?_ intervalIntegrable_const ?_
  · have hp : Continuous (fun u : scalarRelativeFormDomain g D =>
        ⟪scalarH1ToL2 g u, scalarH1ToL2 g a⟫_ℝ) :=
      ((scalarH1ToL2 g).continuous.comp continuous_subtype_val).inner continuous_const
    have hlim := ((hp.tendsto _).comp (tendsto_scalarRelativeBoundedEvolution g D t b)).sub
      (tendsto_const_nhds (x := ⟪scalarH1ToL2 g b, scalarH1ToL2 g a⟫_ℝ))
    apply tendsto_nhds_unique hlim
    convert hInt.neg using 1
    funext r
    exact bounded_weak_integral g D r r.property b a t
  · refine Eventually.of_forall fun r => Eventually.of_forall fun s hs => ?_
    have hs0 : 0 ≤ s := le_of_lt ((uIoc_of_le t.property ▸ hs).1)
    have hv : ‖scalarRelativeBoundedEvolution g D r r.property s b‖ ≤ ‖b‖ := by
      simpa only [one_mul] using
        (scalarRelativeBoundedEvolution g D r r.property s).le_of_opNorm_le
          (norm_scalarRelativeBoundedEvolution_le g D r r.property s hs0) b
    have hu := (scalarRelativeVariationalSolution_smul_norm_le g D r r.property
      (scalarRelativeBoundedEvolution g D r r.property s b)).trans hv
    exact (scalarMinimalEnergy g).le_opNorm₂ _ _ |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) (norm_nonneg _))
  · refine Eventually.of_forall fun s hs => ?_
    have hs0 : 0 ≤ s := le_of_lt ((uIoc_of_le t.property ▸ hs).1)
    have hu := tendsto_regularized_bounded_evolution g D b (Real.toNNReal s)
    simp only [Real.coe_toNNReal s hs0] at hu
    have htest : Continuous (fun u : scalarRelativeFormDomain g D =>
        scalarMinimalEnergy g u a) :=
      ((scalarMinimalEnergy g).flip a).continuous.comp continuous_subtype_val
    exact (htest.tendsto _).comp hu

/-- Physical mass controls the native H¹ trajectory on every finite time interval. -/
theorem integral_norm_scalarRelativeEvolution_sq_le
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (b : scalarRelativeFormDomain g D) (T : NNReal) :
    (∫ s in (0 : ℝ)..(T : ℝ), ‖scalarRelativeEvolution g D (Real.toNNReal s) b‖ ^ 2) ≤
      ((T : ℝ) + 1 / 2) * ‖scalarH1ToL2 g b‖ ^ 2 := by
  have hc := (continuous_scalarRelativeEvolution g D b).comp continuous_real_toNNReal
  have hm := (((scalarH1ToL2 g).continuous.comp continuous_subtype_val).comp hc).norm.pow 2
  have hmi : IntervalIntegrable (fun s : ℝ =>
      ‖scalarH1ToL2 g (scalarRelativeEvolution g D (Real.toNNReal s) b)‖ ^ 2)
      volume 0 (T : ℝ) := hm.intervalIntegrable 0 T
  have he := scalarRelativeEvolution_energy_identity g D b T
  have hsplit : (∫ s in (0 : ℝ)..(T : ℝ),
      ‖scalarRelativeEvolution g D (Real.toNNReal s) b‖ ^ 2) =
      (∫ s in (0 : ℝ)..(T : ℝ),
        ‖scalarH1ToL2 g (scalarRelativeEvolution g D (Real.toNNReal s) b)‖ ^ 2) +
      (∫ s in (0 : ℝ)..(T : ℝ), scalarMinimalEnergy g
        (scalarRelativeEvolution g D (Real.toNNReal s) b)
        (scalarRelativeEvolution g D (Real.toNNReal s) b)) := by
    rw [← intervalIntegral.integral_add hmi he.1]
    apply intervalIntegral.integral_congr
    intro s _
    exact (norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g
      (scalarRelativeEvolution g D (Real.toNNReal s) b)).symm
  have hmass : (∫ s in (0 : ℝ)..(T : ℝ),
      ‖scalarH1ToL2 g (scalarRelativeEvolution g D (Real.toNNReal s) b)‖ ^ 2) ≤
      (T : ℝ) * ‖scalarH1ToL2 g b‖ ^ 2 := by
    calc
      _ ≤ ∫ _s in (0 : ℝ)..(T : ℝ), ‖scalarH1ToL2 g b‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on T.property hmi intervalIntegrable_const
        intro s _
        simpa only [scalarRelativeEvolution_zero, ContinuousLinearMap.id_apply] using
          (scalarRelativeEvolution_mass_energy_norm_le g D b 0 (Real.toNNReal s)
            (show 0 ≤ Real.toNNReal s from zero_le)).1
      _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hsplit]
  nlinarith [he.2, sq_nonneg ‖scalarH1ToL2 g (scalarRelativeEvolution g D T b)‖]

private theorem native_orbit_memLp
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (b : scalarRelativeFormDomain g D) :
    MemLp (fun s : ℝ => scalarRelativeEvolution g D (Real.toNNReal s) b) 2
      (volume.restrict (Icc (0 : ℝ) (T : ℝ))) := by
  have hc := (continuous_scalarRelativeEvolution g D b).comp continuous_real_toNNReal
  apply MemLp.of_bound hc.aestronglyMeasurable ‖b‖
  exact Eventually.of_forall fun s => by
    simpa only [Function.comp_def, one_mul] using
      (scalarRelativeEvolution g D (Real.toNNReal s)).le_of_opNorm_le
      (norm_scalarRelativeEvolution_le g D (Real.toNNReal s)) b

private def nativeTimeEvolution (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal) :
    scalarRelativeFormDomain g D →ₗ[ℝ]
      Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))) where
  toFun b := (native_orbit_memLp g D T b).toLp
    (fun s : ℝ => scalarRelativeEvolution g D (Real.toNNReal s) b)
  map_add' b c := by
    apply Lp.ext
    filter_upwards [(native_orbit_memLp g D T (b + c)).coeFn_toLp,
      (native_orbit_memLp g D T b).coeFn_toLp, (native_orbit_memLp g D T c).coeFn_toLp,
      Lp.coeFn_add ((native_orbit_memLp g D T b).toLp _)
        ((native_orbit_memLp g D T c).toLp _)] with s hs hb hc hadd
    rw [hs, hadd, Pi.add_apply, hb, hc]
    exact map_add _ _ _
  map_smul' c b := by
    apply Lp.ext
    filter_upwards [(native_orbit_memLp g D T (c • b)).coeFn_toLp,
      (native_orbit_memLp g D T b).coeFn_toLp,
      Lp.coeFn_smul c ((native_orbit_memLp g D T b).toLp _)] with s hs hb hsmul
    rw [hs, RingHom.id_apply, hsmul, Pi.smul_apply]
    change scalarRelativeEvolution g D (Real.toNNReal s) (c • b) = c • _
    rw [hb, map_smul]

private theorem nativeTimeEvolution_ae
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (b : scalarRelativeFormDomain g D) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (T : ℝ)),
      nativeTimeEvolution g D T b s = scalarRelativeEvolution g D (Real.toNNReal s) b :=
  (native_orbit_memLp g D T b).coeFn_toLp

private theorem norm_nativeTimeEvolution_sq_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (b : scalarRelativeFormDomain g D) :
    ‖nativeTimeEvolution g D T b‖ ^ 2 ≤ ((T : ℝ) + 1 / 2) * ‖scalarRelativeToL2 g D b‖ ^ 2 := by
  have hnorm : ‖nativeTimeEvolution g D T b‖ ^ 2 =
      ∫ s in Icc (0 : ℝ) (T : ℝ), ‖scalarRelativeEvolution g D (Real.toNNReal s) b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [nativeTimeEvolution_ae g D T b] with s hs
    rw [hs, real_inner_self_eq_norm_sq]
  calc
    _ = ∫ s in Icc (0 : ℝ) (T : ℝ),
        ‖scalarRelativeEvolution g D (Real.toNNReal s) b‖ ^ 2 := hnorm
    _ = ∫ s in Ioc (0 : ℝ) (T : ℝ),
        ‖scalarRelativeEvolution g D (Real.toNNReal s) b‖ ^ 2 := integral_Icc_eq_integral_Ioc
    _ = ∫ s in (0 : ℝ)..(T : ℝ),
        ‖scalarRelativeEvolution g D (Real.toNNReal s) b‖ ^ 2 :=
      (intervalIntegral.integral_of_le T.property).symm
    _ ≤ _ := integral_norm_scalarRelativeEvolution_sq_le g D b T

private theorem norm_nativeTimeEvolution_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (b : scalarRelativeFormDomain g D) :
    ‖nativeTimeEvolution g D T b‖ ≤ Real.sqrt ((T : ℝ) + 1 / 2) *
      ‖scalarRelativeToL2 g D b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_nativeTimeEvolution_sq_le g D T b

/-- The same physical L² evolution, realized in the finite-time native H¹ space. -/
def scalarRelativeTimeEvolution (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal) :
    scalarRelativeL2Domain g D →L[ℝ]
      Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))) :=
  LinearMap.extendOfNorm (nativeTimeEvolution g D T) (scalarRelativeToL2 g D).toLinearMap

private theorem scalarRelativeTimeEvolution_apply_native
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (b : scalarRelativeFormDomain g D) :
    scalarRelativeTimeEvolution g D T (scalarRelativeToL2 g D b) = nativeTimeEvolution g D T b := by
  exact LinearMap.extendOfNorm_eq (scalarRelativeToL2_denseRange g D)
    ⟨Real.sqrt ((T : ℝ) + 1 / 2), norm_nativeTimeEvolution_le g D T⟩ b

/-- Native initial data recover the original trajectory almost everywhere in time. -/
theorem scalarRelativeTimeEvolution_ae_native
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (b : scalarRelativeFormDomain g D) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (T : ℝ)),
      scalarRelativeTimeEvolution g D T (scalarRelativeToL2 g D b) s =
        scalarRelativeEvolution g D (Real.toNNReal s) b := by
  rw [scalarRelativeTimeEvolution_apply_native]
  exact nativeTimeEvolution_ae g D T b

/-- The finite-time H¹ solution operator has the bound supplied by physical energy. -/
theorem norm_scalarRelativeTimeEvolution_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal) :
    ‖scalarRelativeTimeEvolution g D T‖ ≤ Real.sqrt ((T : ℝ) + 1 / 2) := by
  exact LinearMap.opNorm_extendOfNorm_le (scalarRelativeToL2_denseRange g D)
    (Real.sqrt_nonneg _) (norm_nativeTimeEvolution_le g D T)

/-- The time-H¹ representative realizes the already constructed physical L² evolution. -/
theorem scalarRelativeTimeEvolution_realizes
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (T : ℝ)),
      scalarRelativeToL2 g D (scalarRelativeTimeEvolution g D T f s) =
        scalarRelativeL2Evolution g D (Real.toNNReal s) f := by
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp (scalarRelativeToL2_denseRange g D f)
  choose b hb using hq
  have hF : Tendsto (fun n => scalarRelativeToL2 g D (b n)) atTop (𝓝 f) := by
    simpa only [hb] using hlim
  have htime := ((scalarRelativeTimeEvolution g D T).continuous.tendsto f).comp hF
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htime).exists_seq_tendsto_ae
  have hn : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (T : ℝ)), ∀ n : ℕ,
      scalarRelativeTimeEvolution g D T (scalarRelativeToL2 g D (b (ns n))) s =
        scalarRelativeEvolution g D (Real.toNNReal s) (b (ns n)) := by
    exact ae_all_iff.mpr fun n => scalarRelativeTimeEvolution_ae_native g D T (b (ns n))
  filter_upwards [hae, hn] with s hs hn
  have hleft := ((scalarRelativeToL2 g D).continuous.tendsto _).comp hs
  have hright := ((scalarRelativeL2Evolution g D (Real.toNNReal s)).continuous.tendsto f).comp
    (hF.comp hns.tendsto_atTop)
  apply tendsto_nhds_unique hleft
  convert hright using 1
  funext n
  dsimp only [Function.comp_def]
  rw [hn n, scalarRelativeL2Evolution_apply_scalarRelativeToL2]

/-- Faithful scalar realization determines the time-H¹ representative uniquely. -/
theorem scalarRelativeTimeEvolution_unique
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D)
    (v : Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (hv : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (T : ℝ)),
      scalarRelativeToL2 g D (v s) = scalarRelativeL2Evolution g D (Real.toNNReal s) f) :
    v = scalarRelativeTimeEvolution g D T f := by
  apply Lp.ext
  filter_upwards [hv, scalarRelativeTimeEvolution_realizes g D T f] with s hs ht
  exact scalarRelativeToL2_injective g D (hs.trans ht.symm)

private theorem integrable_time_energy
    (g : SmoothRiemannianMetric I M) (D : Set M) (μ : Measure ℝ)
    (u v : Lp (scalarRelativeFormDomain g D) 2 μ) :
    Integrable (fun s => scalarMinimalEnergy g (u s) (v s)) μ := by
  have h := (L2.integrable_inner (𝕜 := ℝ) u v).sub
    (L2.integrable_inner (𝕜 := ℝ) ((scalarRelativeToL2 g D).compLp u)
      ((scalarRelativeToL2 g D).compLp v))
  apply h.congr
  filter_upwards [(scalarRelativeToL2 g D).coeFn_compLp u,
    (scalarRelativeToL2 g D).coeFn_compLp v] with s hu hv
  dsimp only [Pi.sub_apply]
  rw [hu, hv]
  rfl

private theorem integral_time_energy_eq
    (g : SmoothRiemannianMetric I M) (D : Set M) (μ : Measure ℝ)
    (u v : Lp (scalarRelativeFormDomain g D) 2 μ) :
    (∫ s, scalarMinimalEnergy g (u s) (v s) ∂μ) = ⟪u, v⟫_ℝ -
      ⟪(scalarRelativeToL2 g D).compLp u, (scalarRelativeToL2 g D).compLp v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner u v)
    (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [(scalarRelativeToL2 g D).coeFn_compLp u,
    (scalarRelativeToL2 g D).coeFn_compLp v] with s hu hv
  rw [hu, hv]
  rfl

private theorem continuous_time_energy
    (g : SmoothRiemannianMetric I M) (D : Set M) (μ : Measure ℝ) :
    Continuous (fun p : Lp (scalarRelativeFormDomain g D) 2 μ ×
      Lp (scalarRelativeFormDomain g D) 2 μ =>
      ∫ s, scalarMinimalEnergy g (p.1 s) (p.2 s) ∂μ) := by
  simp_rw [integral_time_energy_eq]
  exact (continuous_fst.inner continuous_snd).sub
    (((scalarRelativeToL2 g D).compLpL 2 μ).continuous.comp continuous_fst |>.inner
      (((scalarRelativeToL2 g D).compLpL 2 μ).continuous.comp continuous_snd))

/-- The original physical energy identity holds for every initial datum in the actual L² image. -/
theorem scalarRelativeTimeEvolution_energy_identity
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D) :
    Integrable (fun s => scalarMinimalEnergy g
      (scalarRelativeTimeEvolution g D T f s) (scalarRelativeTimeEvolution g D T f s))
      (volume.restrict (Icc (0 : ℝ) (T : ℝ))) ∧
    ‖scalarRelativeL2Evolution g D T f‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g
        (scalarRelativeTimeEvolution g D T f s) (scalarRelativeTimeEvolution g D T f s)) =
      ‖f‖ ^ 2 := by
  refine ⟨integrable_time_energy g D _ _ _, ?_⟩
  have hecont := (continuous_time_energy g D (volume.restrict (Icc (0 : ℝ) (T : ℝ)))).comp
    ((scalarRelativeTimeEvolution g D T).continuous.prodMk
      (scalarRelativeTimeEvolution g D T).continuous)
  have hcont : Continuous (fun f : scalarRelativeL2Domain g D =>
      ‖scalarRelativeL2Evolution g D T f‖ ^ 2 +
        2 * (∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g
          (scalarRelativeTimeEvolution g D T f s) (scalarRelativeTimeEvolution g D T f s))) :=
    ((scalarRelativeL2Evolution g D T).continuous.norm.pow 2).add
      (continuous_const.mul hecont)
  apply congrFun ((scalarRelativeToL2_denseRange g D).equalizer hcont (continuous_norm.pow 2) ?_) f
  funext b
  dsimp only [Function.comp_def]
  rw [scalarRelativeL2Evolution_apply_scalarRelativeToL2]
  have hint : (∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g
      (scalarRelativeTimeEvolution g D T (scalarRelativeToL2 g D b) s)
      (scalarRelativeTimeEvolution g D T (scalarRelativeToL2 g D b) s)) =
      ∫ s in (0 : ℝ)..(T : ℝ), scalarMinimalEnergy g
        (scalarRelativeEvolution g D (Real.toNNReal s) b)
        (scalarRelativeEvolution g D (Real.toNNReal s) b) := by
    calc
      _ = ∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g
          (scalarRelativeEvolution g D (Real.toNNReal s) b)
          (scalarRelativeEvolution g D (Real.toNNReal s) b) := by
        apply integral_congr_ae
        filter_upwards [scalarRelativeTimeEvolution_ae_native g D T b] with s hs
        rw [hs]
      _ = ∫ s in Ioc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g
          (scalarRelativeEvolution g D (Real.toNNReal s) b)
          (scalarRelativeEvolution g D (Real.toNNReal s) b) := integral_Icc_eq_integral_Ioc
      _ = _ := (intervalIntegral.integral_of_le T.property).symm
  rw [hint]
  exact (scalarRelativeEvolution_energy_identity g D b T).2

private theorem time_test_integral_eq
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (u : Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (a : scalarRelativeFormDomain g D) :
    (∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g (u s) a) =
      ∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g (u s)
        (((memLp_const a : MemLp (fun _ : ℝ => a) 2
          (volume.restrict (Icc (0 : ℝ) (T : ℝ)))).toLp (fun _ : ℝ => a)) s) := by
  apply integral_congr_ae
  filter_upwards [(memLp_const a : MemLp (fun _ : ℝ => a) 2
    (volume.restrict (Icc (0 : ℝ) (T : ℝ)))).coeFn_toLp] with s hs
  rw [hs]

private theorem integrable_time_test
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (u : Lp (scalarRelativeFormDomain g D) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))))
    (a : scalarRelativeFormDomain g D) :
    Integrable (fun s => scalarMinimalEnergy g (u s) a)
      (volume.restrict (Icc (0 : ℝ) (T : ℝ))) := by
  have ha : MemLp (fun _ : ℝ => a) 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))) := memLp_const a
  apply (integrable_time_energy g D _ u (ha.toLp _)).congr
  filter_upwards [ha.coeFn_toLp] with s hs
  rw [hs]

private theorem continuous_time_test
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (a : scalarRelativeFormDomain g D) :
    Continuous (fun u : Lp (scalarRelativeFormDomain g D) 2
      (volume.restrict (Icc (0 : ℝ) (T : ℝ))) =>
      ∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g (u s) a) := by
  let c := (memLp_const a : MemLp (fun _ : ℝ => a) 2
    (volume.restrict (Icc (0 : ℝ) (T : ℝ)))).toLp (fun _ : ℝ => a)
  have hc := (continuous_time_energy g D (volume.restrict (Icc (0 : ℝ) (T : ℝ)))).comp
    (continuous_id.prodMk (continuous_const (y := c)))
  convert hc using 1
  funext u
  exact time_test_integral_eq g D T u a

/-- Every native test detects the original weak evolution for arbitrary physical L² data. -/
theorem scalarRelativeTimeEvolution_weak_identity
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D) (a : scalarRelativeFormDomain g D) :
    Integrable (fun s => scalarMinimalEnergy g (scalarRelativeTimeEvolution g D T f s) a)
      (volume.restrict (Icc (0 : ℝ) (T : ℝ))) ∧
    ⟪scalarRelativeL2Evolution g D T f, scalarRelativeToL2 g D a⟫_ℝ -
      ⟪f, scalarRelativeToL2 g D a⟫_ℝ =
      -(∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g
        (scalarRelativeTimeEvolution g D T f s) a) := by
  refine ⟨integrable_time_test g D T _ a, ?_⟩
  have hecont := (continuous_time_test g D T a).comp (scalarRelativeTimeEvolution g D T).continuous
  have hcont : Continuous (fun f : scalarRelativeL2Domain g D =>
      ⟪scalarRelativeL2Evolution g D T f, scalarRelativeToL2 g D a⟫_ℝ -
        ⟪f, scalarRelativeToL2 g D a⟫_ℝ) :=
    ((scalarRelativeL2Evolution g D T).continuous.inner continuous_const).sub
      (continuous_id.inner continuous_const)
  apply congrFun ((scalarRelativeToL2_denseRange g D).equalizer hcont hecont.neg ?_) f
  funext b
  dsimp only [Function.comp_def]
  rw [scalarRelativeL2Evolution_apply_scalarRelativeToL2]
  have hint : (∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g
      (scalarRelativeTimeEvolution g D T (scalarRelativeToL2 g D b) s) a) =
      ∫ s in (0 : ℝ)..(T : ℝ), scalarMinimalEnergy g
        (scalarRelativeEvolution g D (Real.toNNReal s) b) a := by
    calc
      _ = ∫ s in Icc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g
          (scalarRelativeEvolution g D (Real.toNNReal s) b) a := by
        apply integral_congr_ae
        filter_upwards [scalarRelativeTimeEvolution_ae_native g D T b] with s hs
        rw [hs]
      _ = ∫ s in Ioc (0 : ℝ) (T : ℝ), scalarMinimalEnergy g
          (scalarRelativeEvolution g D (Real.toNNReal s) b) a := integral_Icc_eq_integral_Ioc
      _ = _ := (intervalIntegral.integral_of_le T.property).symm
  rw [Pi.neg_apply, hint]
  exact (scalarRelativeEvolution_weak_identity g D b a T).2

/-- The canonical time representatives agree on every smaller time interval. -/
theorem scalarRelativeTimeEvolution_restrict
    (g : SmoothRiemannianMetric I M) (D : Set M) (f : scalarRelativeL2Domain g D)
    (T t : NNReal) (ht : t ≤ T) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (t : ℝ)),
      scalarRelativeTimeEvolution g D T f s = scalarRelativeTimeEvolution g D t f s := by
  have hle : volume.restrict (Icc (0 : ℝ) (t : ℝ)) ≤
      volume.restrict (Icc (0 : ℝ) (T : ℝ)) :=
    Measure.restrict_mono (Icc_subset_Icc (le_rfl : (0 : ℝ) ≤ 0)
      (show (t : ℝ) ≤ (T : ℝ) from ht)) le_rfl
  filter_upwards [ae_mono hle (scalarRelativeTimeEvolution_realizes g D T f),
    scalarRelativeTimeEvolution_realizes g D t f] with s hT ht'
  exact scalarRelativeToL2_injective g D (hT.trans ht'.symm)

/-- Physical energy holds on every subinterval for the same time-H¹ representative. -/
theorem scalarRelativeTimeEvolution_energy_identity_of_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D) (t : NNReal) (ht : t ≤ T) :
    IntervalIntegrable (fun s => scalarMinimalEnergy g
      (scalarRelativeTimeEvolution g D T f s) (scalarRelativeTimeEvolution g D T f s))
      volume 0 (t : ℝ) ∧
    ‖scalarRelativeL2Evolution g D t f‖ ^ 2 +
      2 * (∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g
        (scalarRelativeTimeEvolution g D T f s) (scalarRelativeTimeEvolution g D T f s)) =
      ‖f‖ ^ 2 := by
  have h := scalarRelativeTimeEvolution_energy_identity g D t f
  have hae : (fun s => scalarMinimalEnergy g
      (scalarRelativeTimeEvolution g D T f s) (scalarRelativeTimeEvolution g D T f s)) =ᵐ[
        volume.restrict (Icc (0 : ℝ) (t : ℝ))]
      (fun s => scalarMinimalEnergy g
        (scalarRelativeTimeEvolution g D t f s) (scalarRelativeTimeEvolution g D t f s)) := by
    filter_upwards [scalarRelativeTimeEvolution_restrict g D f T t ht] with s hs
    rw [hs]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le t.property).mpr
    (h.1.congr hae.symm), ?_⟩
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g
      (scalarRelativeTimeEvolution g D T f s) (scalarRelativeTimeEvolution g D T f s)) =
      ∫ s in Icc (0 : ℝ) (t : ℝ), scalarMinimalEnergy g
        (scalarRelativeTimeEvolution g D t f s) (scalarRelativeTimeEvolution g D t f s) := by
    calc
      _ = ∫ s in Ioc (0 : ℝ) (t : ℝ), scalarMinimalEnergy g
          (scalarRelativeTimeEvolution g D T f s) (scalarRelativeTimeEvolution g D T f s) :=
        intervalIntegral.integral_of_le t.property
      _ = ∫ s in Icc (0 : ℝ) (t : ℝ), scalarMinimalEnergy g
          (scalarRelativeTimeEvolution g D T f s) (scalarRelativeTimeEvolution g D T f s) :=
        integral_Icc_eq_integral_Ioc.symm
      _ = _ := integral_congr_ae hae
  rw [hi]
  exact h.2

/-- Every subinterval obeys the same original weak identity with the fixed native test. -/
theorem scalarRelativeTimeEvolution_weak_identity_of_le
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (f : scalarRelativeL2Domain g D) (a : scalarRelativeFormDomain g D)
    (t : NNReal) (ht : t ≤ T) :
    IntervalIntegrable (fun s => scalarMinimalEnergy g
      (scalarRelativeTimeEvolution g D T f s) a) volume 0 (t : ℝ) ∧
    ⟪scalarRelativeL2Evolution g D t f, scalarRelativeToL2 g D a⟫_ℝ -
      ⟪f, scalarRelativeToL2 g D a⟫_ℝ =
      -(∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g
        (scalarRelativeTimeEvolution g D T f s) a) := by
  have h := scalarRelativeTimeEvolution_weak_identity g D t f a
  have hae : (fun s => scalarMinimalEnergy g (scalarRelativeTimeEvolution g D T f s) a) =ᵐ[
        volume.restrict (Icc (0 : ℝ) (t : ℝ))]
      (fun s => scalarMinimalEnergy g (scalarRelativeTimeEvolution g D t f s) a) := by
    filter_upwards [scalarRelativeTimeEvolution_restrict g D f T t ht] with s hs
    rw [hs]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le t.property).mpr
    (h.1.congr hae.symm), ?_⟩
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g
      (scalarRelativeTimeEvolution g D T f s) a) =
      ∫ s in Icc (0 : ℝ) (t : ℝ), scalarMinimalEnergy g
        (scalarRelativeTimeEvolution g D t f s) a := by
    calc
      _ = ∫ s in Ioc (0 : ℝ) (t : ℝ), scalarMinimalEnergy g
          (scalarRelativeTimeEvolution g D T f s) a := intervalIntegral.integral_of_le t.property
      _ = ∫ s in Icc (0 : ℝ) (t : ℝ), scalarMinimalEnergy g
          (scalarRelativeTimeEvolution g D T f s) a := integral_Icc_eq_integral_Ioc.symm
      _ = _ := integral_congr_ae hae
  rw [hi]
  exact h.2

/-- Every original relative L² datum has a unique native finite-energy weak trajectory. -/
theorem exists_scalarRelativeTimeEvolution
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : scalarRelativeL2Domain g D) (T : NNReal) :
    let U := scalarRelativeFormDomain g D
    let F := scalarRelativeToL2 g D
    let Z := scalarRelativeL2Evolution g D
    let μ := volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))
    ∃ u : Lp U 2 μ,
      (∀ᵐ s ∂μ, F (u s) = Z (Real.toNNReal s) f) ∧
      (∀ t : NNReal, t ≤ T →
        IntervalIntegrable (fun s : ℝ => scalarMinimalEnergy g (u s) (u s)) volume 0 (t : ℝ) ∧
        ‖Z t f‖ ^ 2 + 2 * (∫ s in (0 : ℝ)..(t : ℝ),
          scalarMinimalEnergy g (u s) (u s)) = ‖f‖ ^ 2) ∧
      (∀ (a : U) (t : NNReal), t ≤ T →
        IntervalIntegrable (fun s : ℝ => scalarMinimalEnergy g (u s) a) volume 0 (t : ℝ) ∧
        ⟪Z t f, F a⟫_ℝ - ⟪f, F a⟫_ℝ =
          -(∫ s in (0 : ℝ)..(t : ℝ), scalarMinimalEnergy g (u s) a)) ∧
      (∀ b : U, F b = f → ∀ᵐ s ∂μ, u s = scalarRelativeEvolution g D (Real.toNNReal s) b) ∧
      (∀ v : Lp U 2 μ, (∀ᵐ s ∂μ, F (v s) = Z (Real.toNNReal s) f) → v = u) := by
  dsimp only
  refine ⟨scalarRelativeTimeEvolution g D T f,
    scalarRelativeTimeEvolution_realizes g D T f, ?_, ?_, ?_, ?_⟩
  · exact fun t ht => scalarRelativeTimeEvolution_energy_identity_of_le g D T f t ht
  · exact fun a t ht => scalarRelativeTimeEvolution_weak_identity_of_le g D T f a t ht
  · intro b hb
    rw [← hb]
    exact scalarRelativeTimeEvolution_ae_native g D T b
  · exact fun v hv => scalarRelativeTimeEvolution_unique g D T f v hv

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
