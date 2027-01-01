/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakSmoothComposition
import RicciFlow.Analysis.Sobolev.ScalarRelativeApproximation
import RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness
import RicciFlow.Analysis.Sobolev.ScalarLyapunovCutoff

/-!
# Supported realization of unbounded weak scalar data

Vanishing-energy cutoffs and actual topological support in an open set produce
one native relative H¹ element and a whole supported smooth approximation.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma smooth_flattenings :
    ∃ (F : ℕ → ℝ → ℝ) (K : ℝ≥0),
      (∀ n, ContDiff ℝ ∞ (F n) ∧ F n 0 = 0 ∧
        (∀ t, |deriv (F n) t| ≤ (K : ℝ)) ∧
        (∃ C : ℝ, ∀ t, |F n t| ≤ C) ∧ ∀ t, |F n t| ≤ |t|) ∧
      ∀ t, Tendsto (fun n => F n t) atTop (𝓝 t) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := fun t => χ t * t
  have hf : ContDiff ℝ ∞ f := χ.contDiff.mul contDiff_id
  have hc : HasCompactSupport f := χ.hasCompactSupport.mul_right
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨K, hK⟩ := hc.deriv.exists_bound_of_continuous (hf.continuous_deriv (by simp))
  let F := fun (n : ℕ) (t : ℝ) => χ (t / ((n : ℝ) + 1)) * t
  have he n : F n = fun t => ((n : ℝ) + 1) * f (t / ((n : ℝ) + 1)) := by
    ext t
    dsimp only [F, f]
    field_simp
  have hd (n : ℕ) (t : ℝ) : deriv (F n) t = deriv f (t / ((n : ℝ) + 1)) := by
    have hh := ((hf.differentiable (by simp) (t / ((n : ℝ) + 1))).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const ((n : ℝ) + 1))).const_mul ((n : ℝ) + 1)
    simp only [Function.comp_def, id_eq] at hh
    rw [he n, hh.deriv]
    field_simp
  refine ⟨F, ⟨max K 0, le_max_right _ _⟩, ?_, ?_⟩
  · intro n
    refine ⟨(χ.contDiff.comp (contDiff_id.div_const _)).mul contDiff_id,
      by simp [F], ?_, ?_, ?_⟩
    · intro t
      rw [hd]
      exact (show |deriv f (t / ((n : ℝ) + 1))| ≤ K by
        simpa only [Real.norm_eq_abs] using hK (t / ((n : ℝ) + 1))).trans (le_max_left K 0)
    · refine ⟨((n : ℝ) + 1) * C, fun t => ?_⟩
      rw [he n, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.norm_eq_abs] using hC (t / ((n : ℝ) + 1))
    · intro t
      dsimp only [F]
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
  · intro t
    have hh : Tendsto (fun n : ℕ => t / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
    have hχ : χ (0 : ℝ) = 1 := χ.one_of_mem_closedBall (by simp [χ])
    simpa only [F, Function.comp_def, hχ, one_mul] using
      (χ.continuous.continuousAt.tendsto.comp hh).mul_const t

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma eLpNorm_tendsto_of_integral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hlim : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖(hf n).toLp (f n)‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, ← raw_norm_sq (hf _), Real.sqrt_sq_eq_abs,
      abs_norm, Real.sqrt_zero] using h
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  simpa only [Function.comp_def, Lp.norm_toLp,
    ENNReal.ofReal_toReal (hf _).eLpNorm_ne_top, ENNReal.ofReal_zero] using h

private lemma dominated_l2_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {N : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hN : MemLp N 2 μ) (hNpos : ∀ x, 0 ≤ N x)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ N x)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    (∀ n, MemLp (f n) 2 μ) ∧ Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hm n : MemLp (f n) 2 μ := hN.mono' (hf n) (hbound n)
  refine ⟨hm, eLpNorm_tendsto_of_integral_sq hm ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => f n x ^ 2) (f := fun _ => (0 : ℝ)) (fun x => N x ^ 2)
    (fun n => (hf n).pow 2) hN.integrable_sq (fun n => ?_) ?_
  · simpa only [integral_zero] using h
  · filter_upwards [hbound n] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs] at hx
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (hNpos x)).mpr hx
  · filter_upwards [hpoint] with x hx
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hx.pow 2

private lemma weak_closed_mem {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (D : Submodule ℝ V)
    (hD : IsClosed (D : Set V)) (s : ℕ → V) (b : V) (hs : ∀ n, s n ∈ D)
    (hw : ∀ l : V →L[ℝ] ℝ, Tendsto (fun n => l (s n)) atTop (𝓝 (l b))) : b ∈ D := by
  have he : Dᗮᗮ = D := D.orthogonal_orthogonal_eq_closure.trans hD.submodule_topologicalClosure_eq
  rw [← he]
  apply (Dᗮ.mem_orthogonal b).mpr
  intro v hv
  have hz (n : ℕ) : ⟪v, s n⟫_ℝ = 0 := D.inner_left_of_mem_orthogonal (hs n) hv
  have ht : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 ⟪v, b⟫_ℝ) := by
    simpa only [innerSL_apply_apply, hz] using hw (innerSL ℝ v)
  exact tendsto_nhds_unique ht tendsto_const_nhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma relative_native_of_cutoffs {g : SmoothRiemannianMetric I M}
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχb : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (D : Set M) (hD : IsOpen D) (huD : tsupport u ⊆ D) :
    ∃ a ∈ scalarRelativeFormDomain g D, scalarH1ToL2 g a = hu.toLp u ∧
      (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (G x : E)) := by
  let μ := riemannianVolumeMeasure I M g
  let N := fun x => Real.sqrt (g.inner x (G x) (G x))
  obtain ⟨F, K, hF, hFlim⟩ := smooth_flattenings
  have hd n := smooth_comp_metricL2 g hu hGn (F n) (hF n).1 (hF n).2.1 K (hF n).2.2.1
  choose hFu hW hNF hNW hIu hIG hIF hIW hFle hWeq hWle using hd
  let R : ℝ≥0 := ⟨(K : ℝ) * (‖hu.toLp u‖ + ‖hGn.toLp N‖), by positivity⟩
  have hb (n : ℕ) : ∃ a ∈ scalarRelativeFormDomain g D,
      scalarH1ToL2 g a = (hFu n).toLp (fun x => F n (u x)) ∧ ‖a‖ ≤ (R : ℝ) := by
    have hweak := hG.smooth_comp hu hGn (F n) (hF n).1 (hF n).2.1 K (hF n).2.2.1
    have hbound : ∃ C : ℝ, ∀ x, |F n (u x)| ≤ C := by
      obtain ⟨C, hC⟩ := (hF n).2.2.2.1
      exact ⟨C, fun x => hC (u x)⟩
    have hsupport : tsupport (fun x => F n (u x)) ⊆ D :=
      (tsupport_comp_subset (hF n).2.1 u).trans huD
    obtain ⟨_, _, _, _, a, ha, _, hc, _, hn, _⟩ :=
      hweak.exists_tendsto_scalarRelativeFormDomain_of_cutoffs_in_open (hFu n) (hW n)
        hbound χ hχ hχc hχb hχlim hχenergy D hD hsupport
    refine ⟨a, ha, hc, ?_⟩
    have hsqW : ‖(hW n).toLp (fun x => Real.sqrt
        (g.inner x (deriv (F n) (u x) • G x) (deriv (F n) (u x) • G x)))‖ ^ 2 =
        ∫ x, g.inner x (deriv (F n) (u x) • G x) (deriv (F n) (u x) • G x) ∂μ := by
      rw [raw_norm_sq]
      simp only [μ, Real.sq_sqrt (metric_inner_self_nonneg g _ _)]
    rw [← hsqW] at hn
    have h1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr (hNF n)
    have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr (hNW n)
    change ‖a‖ ≤ (K : ℝ) * (‖hu.toLp u‖ + ‖hGn.toLp N‖)
    apply (sq_le_sq₀ (norm_nonneg a)
      (mul_nonneg K.coe_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))).mp
    dsimp only at h1 h2 hn
    calc
      ‖a‖ ^ 2 = _ := hn
      _ ≤ ((K : ℝ) * ‖hu.toLp u‖) ^ 2 + ((K : ℝ) * ‖hGn.toLp N‖) ^ 2 :=
        add_le_add h1 h2
      _ ≤ _ := by
        nlinarith [mul_nonneg (sq_nonneg (K : ℝ))
          (mul_nonneg (norm_nonneg (hu.toLp u)) (norm_nonneg (hGn.toLp N)))]
  choose A hAD hclass hAnorm using hb
  have hscalar : Tendsto (fun n => scalarH1ToL2 g (A n)) atTop (𝓝 (hu.toLp u)) := by
    simp_rw [hclass]
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hFu _ hu).mpr
    apply (dominated_l2_zero (N := fun x => 2 * ‖u x‖)
      (fun n => ((hFu n).sub hu).aestronglyMeasurable)
      (hu.norm.const_mul 2) (fun x => mul_nonneg (by norm_num) (norm_nonneg _)) ?_ ?_).2
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [(hF n).2.2.2.2 (u x)])
    · filter_upwards with x
      simpa only [Pi.sub_apply, sub_self] using (hFlim (u x)).sub_const (u x)
  obtain ⟨a, φ, _, ha, _, hw, _⟩ :=
    scalarH1_weak_subsequence_of_tendsto_L2 g A (hu.toLp u) R hAnorm hscalar
  have hrel := weak_closed_mem (scalarRelativeFormDomain g D)
    (isClosed_scalarRelativeFormDomain g D)
    (fun n => A (φ n)) a (fun n => hAD (φ n)) hw
  have hraw : (fun x => scalarH1ToL2 g a x) =ᵐ[μ] u := by
    rw [ha]
    exact hu.coeFn_toLp
  have hg := (scalarGlobalGradient_hasWeakRiemannianGradLp g a).ae_eq_on_open hG
    (Lp.memLp _) hu (scalarGlobalGradient_energy g a).2.1 hGn isOpen_univ
    (by simpa only [Measure.restrict_univ] using hraw)
  exact ⟨a, hrel, ha, by simpa only [Measure.restrict_univ] using hg⟩

private lemma core_error_data (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (v : ℕ → M → ℝ)
    (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n))
    (hlim : Tendsto (fun n => smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩) atTop (𝓝 a))
    (u : M → ℝ) (G : ∀ x : M, TangentSpace I x)
    (hu : (fun x => scalarH1ToL2 g a x) =ᵐ[riemannianVolumeMeasure I M g] u)
    (hG : (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (G x : E))) :
    let μ := riemannianVolumeMeasure I M g
    let q := fun n x => g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x)
    (∀ n, MemLp (fun x => v n x - u x) 2 μ ∧ MemLp (fun x => Real.sqrt (q n x)) 2 μ ∧
      Integrable (fun x => (v n x - u x) ^ 2) μ ∧ Integrable (q n) μ) ∧
    Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (q n x)) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, (v n x - u x) ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let S : ℕ → SmoothCcTensorH1 g 0 0 := fun n =>
    ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩
  have hs := scalarGlobalGradient_core_tendsto g a S hlim
  simp only [S, SmoothCcTensor.scalar0_ofScalar] at hs
  have hu' : MemLp u 2 μ := (Lp.memLp (scalarH1ToL2 g a)).ae_eq hu
  have hv' n : MemLp (v n) 2 μ := by
    simpa only [S, SmoothCcTensor.scalar0_ofScalar] using
      SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2
  have hq n : (fun x => g.inner x (gradFun g (v n) x - scalarGlobalGradient g a x)
      (gradFun g (v n) x - scalarGlobalGradient g a x)) =ᵐ[μ]
      (fun x => g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x)) := by
    filter_upwards [hG] with x hx
    rw [hx]
  have hscalar n : (fun x => v n x - scalarH1ToL2 g a x) =ᵐ[μ]
      (fun x => v n x - u x) := by
    filter_upwards [hu] with x hx
    rw [hx]
  have hsq n : ‖scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (S n)) - scalarH1ToL2 g a‖ ^ 2 =
      ∫ x, (v n x - u x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hc : (fun x => scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (S n)) x) =ᵐ[μ] v n := by
      rw [scalarH1ToL2_smoothToTensorH1Compl]
      simpa only [S, SmoothCcTensor.scalar0_ofScalar] using
        (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2).coeFn_toLp
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (S n)))
      (scalarH1ToL2 g a), hc, hu] with x hx hy hz
    simp only [hx, Pi.sub_apply, hy, hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hsnorm := (((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hlim).sub_const
    (scalarH1ToL2 g a)).norm.pow 2
  change Tendsto (fun n => ‖scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (S n)) -
    scalarH1ToL2 g a‖ ^ 2) atTop (𝓝 (‖scalarH1ToL2 g a - scalarH1ToL2 g a‖ ^ 2)) at hsnorm
  have hslim : Tendsto (fun n => ∫ x, (v n x - u x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [hsq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hsnorm
  refine ⟨?_, ?_, ?_, hslim, ?_⟩
  · intro n
    exact ⟨(hv' n).sub hu', (hs.1 n).2.ae_eq ((hq n).fun_comp Real.sqrt),
      ((hv' n).sub hu').integrable_sq, (hs.1 n).1.congr (hq n)⟩
  · exact hs.2.2.2.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae (hscalar n))
  · exact hs.2.2.1.congr' (Eventually.of_forall fun n =>
      eLpNorm_congr_ae ((hq n).fun_comp Real.sqrt))
  · exact hs.2.1.congr' (Eventually.of_forall fun n => integral_congr_ae (hq n))

omit [I.Boundaryless] in
private lemma weak_congr {g : SmoothRiemannianMetric I M} {u v : M → ℝ}
    {G Z : ∀ x : M, TangentSpace I x} (hG : HasWeakRiemannianGradLp g u G)
    (hu : v =ᵐ[riemannianVolumeMeasure I M g] u)
    (hz : (fun x => (Z x : E)) =ᵐ[riemannianVolumeMeasure I M g] (fun x => (G x : E))) :
    HasWeakRiemannianGradLp g v Z := by
  have hp (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      (fun x => g.inner x (Z x) (X x)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => g.inner x (G x) (X x)) := by
    filter_upwards [hz] with x hx
    rw [hx]
  refine ⟨fun X => (hG.1 X).congr (hp X).symm, ?_⟩
  intro X hX
  have hr : (fun x => v x * divergenceG g X x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => u x * divergenceG g X x) := by
    filter_upwards [hu] with x hx
    rw [hx]
  rw [integral_congr_ae (hp X), integral_congr_ae hr]
  exact hG.2 X hX

/-- Original finite-energy weak data with supported scalar representative have a
unique native relative realization and one supported whole-sequence approximation.
The same sequence and element work for every a.e. choice of the raw data. -/
theorem HasWeakRiemannianGradLp.exists_supported_tensorH1_of_cutoffs
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (χ : ℕ → M → ℝ) (hχ : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n)) (hχb : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (χ n) x) (gradFun g (χ n) x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (D : Set M) (hD : IsOpen D) (huD : tsupport u ⊆ D) :
    let μ := riemannianVolumeMeasure I M g
    ∃ (v : ℕ → M → ℝ)
      (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ D)
      (a : TensorH1Compl g 0 0),
      a ∈ scalarRelativeFormDomain g D ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0
        ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2.1⟩) atTop (𝓝 a) ∧
      ∀ (w : M → ℝ) (Z : ∀ x : M, TangentSpace I x), w =ᵐ[μ] u →
        (fun x => (Z x : E)) =ᵐ[μ] (fun x => (G x : E)) →
        let q := fun n x => g.inner x (gradFun g (v n) x - Z x) (gradFun g (v n) x - Z x)
        HasWeakRiemannianGradLp g w Z ∧
        (fun x => scalarH1ToL2 g a x) =ᵐ[μ] w ∧
        (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[μ] (fun x => (Z x : E)) ∧
        MemLp w 2 μ ∧ MemLp (fun x => Real.sqrt (g.inner x (Z x) (Z x))) 2 μ ∧
        Integrable (fun x => (w x) ^ 2) μ ∧ Integrable (fun x => g.inner x (Z x) (Z x)) μ ∧
        ‖a‖ ^ 2 = (∫ x, (w x) ^ 2 ∂μ) + ∫ x, g.inner x (Z x) (Z x) ∂μ ∧
        (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) ∂μ) =
          ∫ x, g.inner x (Z x) (Z x) ∂μ ∧
        (∀ hw : MemLp w 2 μ, scalarH1ToL2 g a = hw.toLp w) ∧
        (∀ b : TensorH1Compl g 0 0, (fun x => scalarH1ToL2 g b x) =ᵐ[μ] w → b = a) ∧
        (∀ n, MemLp (fun x => v n x - w x) 2 μ ∧ MemLp (fun x => Real.sqrt (q n x)) 2 μ ∧
          Integrable (fun x => (v n x - w x) ^ 2) μ ∧ Integrable (q n) μ) ∧
        Tendsto (fun n => eLpNorm (fun x => v n x - w x) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => Real.sqrt (q n x)) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, (v n x - w x) ^ 2 ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨a, ha, hclass, hfield⟩ :=
    relative_native_of_cutoffs hG hu hGn χ hχ hχc hχb hχlim hχenergy D hD huD
  have hclosure := ha
  rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe] at hclosure
  obtain ⟨A, hA, hlim⟩ := mem_closure_iff_seq_limit.mp hclosure
  choose v hvs hvc hDsup he using hA
  have hv n : ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ D :=
    ⟨hvs n, hvc n, hDsup n⟩
  have hseq : Tendsto (fun n => smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2.1⟩) atTop (𝓝 a) := by
    convert hlim using 1
    exact funext (fun n => (he n).symm)
  refine ⟨v, hv, a, ha, hseq, ?_⟩
  intro w Z hw hZ
  have hau : (fun x => scalarH1ToL2 g a x) =ᵐ[μ] u := by
    rw [hclass]
    exact hu.coeFn_toLp
  have haw := hau.trans hw.symm
  have haZ := hfield.trans hZ.symm
  have hwm : MemLp w 2 μ := (Lp.memLp (scalarH1ToL2 g a)).ae_eq haw
  have hinner : (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
      =ᵐ[μ] (fun x => g.inner x (Z x) (Z x)) := by
    filter_upwards [haZ] with x hx
    rw [hx]
  have hZm := (scalarGlobalGradient_energy g a).2.1.ae_eq (hinner.fun_comp Real.sqrt)
  have hZi := (scalarGlobalGradient_energy g a).1.congr hinner
  have henergy := integral_congr_ae hinner
  have hnorm := (scalarGlobalGradient_energy g a).2.2
  have hscalar := raw_norm_sq (Lp.memLp (scalarH1ToL2 g a))
  rw [Lp.toLp_coeFn] at hscalar
  have hsquare : (∫ x, (scalarH1ToL2 g a x) ^ 2 ∂μ) = ∫ x, (w x) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [haw] with x hx
    rw [hx]
  rw [hscalar] at hnorm
  change ‖a‖ ^ 2 = (∫ x, (scalarH1ToL2 g a x) ^ 2 ∂μ) +
    ∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) ∂μ at hnorm
  rw [hsquare, henergy] at hnorm
  refine ⟨weak_congr hG hw hZ, haw, haZ, hwm, hZm, hwm.integrable_sq, hZi,
    hnorm, henergy, ?_, ?_, ?_⟩
  · intro hw'
    exact Lp.ext (haw.trans hw'.coeFn_toLp.symm)
  · intro b hb
    exact scalarH1ToL2_injective g (Lp.ext (hb.trans haw.symm))
  · exact core_error_data g a v (fun n => ⟨(hv n).1, (hv n).2.1⟩) hseq w Z haw haZ

/-- A literal application of the native finite-energy proper-exhaustion cutoff
producer gives the same supported unbounded weak-data realization. -/
theorem HasWeakRiemannianGradLp.exists_supported_tensorH1_of_finite_energy_proper
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (ell : M → ℝ) (hell : ContMDiff I 𝓘(ℝ) ∞ ell) (hpos : ∀ x, 1 ≤ ell x)
    (hproper : IsProperMap ell)
    (henergy : Integrable (fun x => g.inner x (gradFun g ell x) (gradFun g ell x))
      (riemannianVolumeMeasure I M g))
    (D : Set M) (hD : IsOpen D) (huD : tsupport u ⊆ D) :
    let μ := riemannianVolumeMeasure I M g
    ∃ (v : ℕ → M → ℝ)
      (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ D)
      (a : TensorH1Compl g 0 0),
      a ∈ scalarRelativeFormDomain g D ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0
        ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2.1⟩) atTop (𝓝 a) ∧
      ∀ (w : M → ℝ) (Z : ∀ x : M, TangentSpace I x), w =ᵐ[μ] u →
        (fun x => (Z x : E)) =ᵐ[μ] (fun x => (G x : E)) →
        let q := fun n x => g.inner x (gradFun g (v n) x - Z x) (gradFun g (v n) x - Z x)
        HasWeakRiemannianGradLp g w Z ∧
        (fun x => scalarH1ToL2 g a x) =ᵐ[μ] w ∧
        (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[μ] (fun x => (Z x : E)) ∧
        MemLp w 2 μ ∧ MemLp (fun x => Real.sqrt (g.inner x (Z x) (Z x))) 2 μ ∧
        Integrable (fun x => (w x) ^ 2) μ ∧ Integrable (fun x => g.inner x (Z x) (Z x)) μ ∧
        ‖a‖ ^ 2 = (∫ x, (w x) ^ 2 ∂μ) + ∫ x, g.inner x (Z x) (Z x) ∂μ ∧
        (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) ∂μ) =
          ∫ x, g.inner x (Z x) (Z x) ∂μ ∧
        (∀ hw : MemLp w 2 μ, scalarH1ToL2 g a = hw.toLp w) ∧
        (∀ b : TensorH1Compl g 0 0, (fun x => scalarH1ToL2 g b x) =ᵐ[μ] w → b = a) ∧
        (∀ n, MemLp (fun x => v n x - w x) 2 μ ∧ MemLp (fun x => Real.sqrt (q n x)) 2 μ ∧
          Integrable (fun x => (v n x - w x) ^ 2) μ ∧ Integrable (q n) μ) ∧
        Tendsto (fun n => eLpNorm (fun x => v n x - w x) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => Real.sqrt (q n x)) 2 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, (v n x - w x) ^ 2 ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0) := by
  obtain ⟨_, χ, _, hχ, hlim, _, henergyχ⟩ :=
    exists_scalar_cutoffs_of_finite_energy_proper g ell hell hpos hproper henergy
  exact hG.exists_supported_tensorH1_of_cutoffs hu hGn χ
    (fun n => (hχ n).1) (fun n => (hχ n).2.1) (fun n => (hχ n).2.2.1)
    (Eventually.of_forall hlim) henergyχ D hD huD

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
