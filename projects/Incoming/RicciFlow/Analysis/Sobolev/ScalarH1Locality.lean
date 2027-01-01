/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1SmoothComposition
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Locality of the canonical native scalar H¹ gradient

Bounded arctangent compositions detect zero-level energy. Density of the adjoint
range of the injective scalar realization identifies their limiting pairings.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

private lemma bounded_inner_tendsto_zero
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (J : X →L[ℝ] Y) (hJ : Function.Injective J) (z : ℕ → X) (C : ℝ)
    (hC : 0 ≤ C) (hz : ∀ n, ‖z n‖ ≤ C)
    (hlim : Tendsto (fun n => J (z n)) atTop (𝓝 0)) (a : X) :
    Tendsto (fun n => ⟪z n, a⟫_ℝ) atTop (𝓝 0) := by
  have hcl : (ContinuousLinearMap.adjoint J).range.topologicalClosure = ⊤ := by
    rw [← J.orthogonal_ker, LinearMap.ker_eq_bot.mpr hJ, Submodule.bot_orthogonal_eq_top]
  have hac : a ∈ closure (Set.range (ContinuousLinearMap.adjoint J)) := by
    change a ∈ (ContinuousLinearMap.adjoint J).range.topologicalClosure
    rw [hcl]
    trivial
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hac _ hδ
  have hp : Tendsto (fun n => ⟪z n, (ContinuousLinearMap.adjoint J) v⟫_ℝ)
      atTop (𝓝 0) := by
    simp_rw [J.adjoint_inner_right]
    simpa only [inner_zero_left] using hlim.inner (tendsto_const_nhds (x := v))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hp) (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro n hn
  rw [dist_zero_right, Real.norm_eq_abs]
  have he : ⟪z n, a⟫_ℝ = ⟪z n, a - (ContinuousLinearMap.adjoint J) v⟫_ℝ +
      ⟪z n, (ContinuousLinearMap.adjoint J) v⟫_ℝ := by rw [inner_sub_right]; ring
  have hv' : ‖a - (ContinuousLinearMap.adjoint J) v‖ < ε / (2 * (C + 1)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hv
  have ht := abs_real_inner_le_norm (z n) (a - (ContinuousLinearMap.adjoint J) v)
  have hp' := hN n hn
  rw [dist_zero_right, Real.norm_eq_abs] at hp'
  have hsmall : C * ‖a - (ContinuousLinearMap.adjoint J) v‖ < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hv' (by linarith : 0 < C + 1)
    have heq : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by
      field_simp
    rw [heq] at hmul
    nlinarith [norm_nonneg (a - (ContinuousLinearMap.adjoint J) v)]
  rw [he]
  have hbound := mul_le_mul_of_nonneg_right (hz n)
    (norm_nonneg (a - (ContinuousLinearMap.adjoint J) v))
  exact (abs_add_le _ _).trans_lt (by linarith)

private def flat (ε t : ℝ) : ℝ := ε * Real.arctan (t / ε)

private lemma flat_smooth (ε : ℝ) : ContDiff ℝ ∞ (flat ε) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const ε))

private lemma flat_deriv (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    deriv (flat ε) t = 1 / (1 + (t / ε) ^ 2) := by
  have h : HasDerivAt (flat ε) (ε * (1 / (1 + (t / ε) ^ 2) * (1 / ε))) t :=
    (((hasDerivAt_id t).div_const ε).arctan).const_mul ε
  rw [h.deriv]
  field_simp [hε.ne']

private lemma flat_deriv_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ t, |deriv (flat ε) t| ≤ (1 : ℝ≥0) := by
  intro t
  rw [flat_deriv ε hε, abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (t / ε)])

private lemma flat_value_bound (ε : ℝ) (hε : 0 < ε) (t : ℝ) : |flat ε t| ≤ |t| := by
  have hl : LipschitzWith 1 (flat ε) :=
    lipschitzWith_of_nnnorm_deriv_le ((flat_smooth ε).differentiable (by simp))
      (fun x => by exact_mod_cast flat_deriv_bound ε hε x)
  simpa [flat, Real.dist_eq] using hl.dist_le_mul t 0

private def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
private lemma scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma flat_tendsto (t : ℝ) : Tendsto (fun n => flat (scale n) t) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n => scale n * (Real.pi / 2))
  · intro n
    rw [flat, norm_mul, Real.norm_eq_abs, abs_of_pos (scale_pos n), Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (scale_pos n).le
    exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
  · simpa only [zero_mul] using scale_tendsto.mul_const (Real.pi / 2)

private lemma flat_deriv_tendsto (t : ℝ) :
    Tendsto (fun n => deriv (flat (scale n)) t) atTop (𝓝 (if t = 0 then 1 else 0)) := by
  by_cases ht : t = 0
  · subst t
    simp [flat_deriv _ (scale_pos _)]
  · have he n : deriv (flat (scale n)) t = (scale n) ^ 2 / ((scale n) ^ 2 + t ^ 2) := by
      rw [flat_deriv _ (scale_pos n)]
      field_simp [(scale_pos n).ne']
    simp_rw [he, ite_eq_right ht]
    have h := (scale_tendsto.pow 2).div ((scale_tendsto.pow 2).add_const (t ^ 2))
      (by simpa using pow_ne_zero 2 ht)
    change Tendsto (fun n => scale n ^ 2 / (scale n ^ 2 + t ^ 2)) atTop
      (𝓝 ((0 : ℝ) ^ 2 / (0 ^ 2 + t ^ 2))) at h
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_add, zero_div] using h


private lemma flat_Lp_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℝ 2 μ) (v : ℕ → Lp ℝ 2 μ)
    (hv : ∀ n, (v n : X → ℝ) =ᵐ[μ] (fun x => flat (scale n) (u x))) :
    Tendsto v atTop (𝓝 0) := by
  have hI : Tendsto (fun n => ∫ x, (flat (scale n) (u x)) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hbound : ∀ n, ∀ᵐ x ∂μ, ‖(flat (scale n) (u x)) ^ 2‖ ≤ (u x) ^ 2 := by
      intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (flat_value_bound _ (scale_pos n) (u x))
    have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => (flat (scale n) (u x)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards with x
      simpa only [zero_pow (by decide : 2 ≠ 0)] using (flat_tendsto (u x)).pow 2
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => (flat (scale n) (u x)) ^ 2) (f := fun _ => (0 : ℝ))
      (fun x => (u x) ^ 2)
      (fun n => ((flat_smooth _).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u)).pow 2) (Lp.memLp u).integrable_sq hbound hpoint
    simpa only [integral_zero] using h
  have he n : ‖v n‖ ^ 2 = ∫ x, (flat (scale n) (u x)) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv n] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hI
  simpa only [Function.comp_def, ← he, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma exists_flat_element (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (n : ℕ) :
    ∃ b : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g b x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => flat (scale n) (scalarH1ToL2 g a x)) ∧
      (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (deriv (flat (scale n)) (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) ∧
      ‖b‖ ≤ ‖a‖ := by
  obtain ⟨hf, b, hb, _, hg, _, _, _, _, hbound, _⟩ :=
    exists_scalarH1_smooth_comp g (flat (scale n)) (flat_smooth _)
      (by simp [flat]) 1 (flat_deriv_bound _ (scale_pos n)) a
  refine ⟨b, ?_, hg, ?_⟩
  · rw [hb]
    exact hf.coeFn_toLp
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [NNReal.coe_one, one_pow, one_mul] using hbound

/-- The actual canonical gradient vanishes almost everywhere on the scalar zero level. -/
theorem scalarGlobalGradient_eq_zero_on_zero (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      scalarH1ToL2 g a x = 0 → (scalarGlobalGradient g a x : E) = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let u := scalarH1ToL2 g a
  let q := fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
  choose b hb hg hbounded using (fun n => exists_flat_element g a n)
  have hscalar : Tendsto (fun n => scalarH1ToL2 g (b n)) atTop (𝓝 0) :=
    flat_Lp_tendsto u _ hb
  have hH := bounded_inner_tendsto_zero (scalarH1ToL2 g) (scalarH1ToL2_injective g)
    b ‖a‖ (norm_nonneg a) hbounded hscalar a
  have hL : Tendsto (fun n => ⟪scalarH1ToL2 g (b n), u⟫_ℝ) atTop
      (𝓝 (⟪(0 : Lp ℝ 2 μ), u⟫_ℝ)) :=
    hscalar.inner (tendsto_const_nhds (x := u))
  have hInt : Tendsto (fun n => ∫ x, deriv (flat (scale n)) (u x) * q x ∂μ)
      atTop (𝓝 0) := by
    have heq n : (∫ x, deriv (flat (scale n)) (u x) * q x ∂μ) =
        ⟪b n, a⟫_ℝ - ⟪scalarH1ToL2 g (b n), u⟫_ℝ := by
      rw [(scalarGlobalGradient_pairing g (b n) a).2, add_sub_cancel_left]
      apply integral_congr_ae
      filter_upwards [hg n] with x hx
      change scalarGlobalGradient g (b n) x =
        deriv (flat (scale n)) (u x) • scalarGlobalGradient g a x at hx
      rw [hx, map_smul, smul_apply, smul_eq_mul]
    simp_rw [heq]
    simpa only [inner_zero_left, sub_zero] using hH.sub hL
  have hq := (scalarGlobalGradient_energy g a).1
  have hI' : Tendsto (fun n => ∫ x, deriv (flat (scale n)) (u x) * q x ∂μ)
      atTop (𝓝 (∫ x, if u x = 0 then q x else 0 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence q
    · intro n
      exact (((flat_smooth _).continuous_deriv (by simp)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u)).mul hq.aestronglyMeasurable
    · exact hq
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (metric_inner_self_nonneg g x _)]
      have h := mul_le_mul_of_nonneg_right (flat_deriv_bound _ (scale_pos n) (u x))
        (metric_inner_self_nonneg g x (scalarGlobalGradient g a x))
      simpa only [NNReal.coe_one, one_mul] using h
    · filter_upwards with x
      have h := (flat_deriv_tendsto (u x)).mul_const (q x)
      simpa only [ite_mul, one_mul, zero_mul] using h
  have hz : (∫ x, if u x = 0 then q x else 0 ∂μ) = 0 := tendsto_nhds_unique hI' hInt
  have hset : MeasurableSet {x : M | u x = 0} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable measurable_const
  have hiq : Integrable (fun x => if u x = 0 then q x else 0) μ := by
    have h := hq.indicator hset
    change Integrable (fun x => if u x = 0 then q x else 0) μ at h
    exact h
  have hnon : 0 ≤ᵐ[μ] (fun x => if u x = 0 then q x else 0) := by
    filter_upwards with x
    change 0 ≤ if u x = 0 then q x else 0
    split_ifs
    · exact metric_inner_self_nonneg g x _
    · exact le_rfl
  have haz := (integral_eq_zero_iff_of_nonneg_ae hnon hiq).mp hz
  filter_upwards [haz] with x hx
  intro hux
  have hxq : q x = 0 := by simpa only [u, hux, ite_true, Pi.zero_apply] using hx
  by_contra hne
  have hpos := g.pos x (scalarGlobalGradient g a x) hne
  change 0 < q x at hpos
  rw [hxq] at hpos
  exact (lt_irrefl 0) hpos

/-- Almost-everywhere equality of scalar realizations on a restriction forces equality
of their actual gradients there. The restriction set need not be open. -/
theorem scalarGlobalGradient_congr_restrict (g : SmoothRiemannianMetric I M)
    (A : Set M) (a b : TensorH1Compl g 0 0)
    (h : (fun x => scalarH1ToL2 g a x) =ᵐ[(riemannianVolumeMeasure I M g).restrict A]
      (fun x => scalarH1ToL2 g b x)) :
    (fun x => (scalarGlobalGradient g a x : E))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict A]
      (fun x => (scalarGlobalGradient g b x : E)) := by
  have hsub := Lp.coeFn_sub (scalarH1ToL2 g a) (scalarH1ToL2 g b)
  rw [← map_sub] at hsub
  filter_upwards [ae_restrict_of_ae (scalarGlobalGradient_eq_zero_on_zero g (a - b)),
    ae_restrict_of_ae hsub, h,
    ae_restrict_of_ae (scalarGlobalGradient_add g a (-b)),
    ae_restrict_of_ae (scalarGlobalGradient_smul g (-1) b)] with x hz hs he hadd hneg
  have hu : scalarH1ToL2 g (a - b) x = 0 := by rw [hs, Pi.sub_apply, he, sub_self]
  have hgrad := hz hu
  simp only [neg_one_smul] at hneg
  change (scalarGlobalGradient g a x : TangentSpace I x) = scalarGlobalGradient g b x
  apply sub_eq_zero.mp
  simpa only [sub_eq_add_neg, hadd, hneg] using hgrad

/-- Zero-level locality is unchanged by any a.e.-equivalent raw scalar representative. -/
theorem scalarGlobalGradient_eq_zero_of_representative (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (u : M → ℝ)
    (hu : u =ᵐ[riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g a x)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, u x = 0 → (scalarGlobalGradient g a x : E) = 0 := by
  filter_upwards [hu, scalarGlobalGradient_eq_zero_on_zero g a] with x hx hg
  intro hz
  exact hg (hx.symm.trans hz)

/-- Locality on restrictions is independent of the two supplied a.e. scalar representatives. -/
theorem scalarGlobalGradient_congr_restrict_of_representatives (g : SmoothRiemannianMetric I M)
    (A : Set M) (a b : TensorH1Compl g 0 0) (u v : M → ℝ)
    (hu : u =ᵐ[riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g a x))
    (hv : v =ᵐ[riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g b x))
    (h : u =ᵐ[(riemannianVolumeMeasure I M g).restrict A] v) :
    (fun x => (scalarGlobalGradient g a x : E))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict A]
      (fun x => (scalarGlobalGradient g b x : E)) := by
  apply scalarGlobalGradient_congr_restrict g A a b
  filter_upwards [ae_restrict_of_ae hu, ae_restrict_of_ae hv, h] with x hux hvx hx
  exact hux.symm.trans (hx.trans hvx)

/-- The actual physical gradient energy on any scalar-zero restriction is integrable and zero. -/
theorem scalarGlobalGradient_energy_zero_restrict (g : SmoothRiemannianMetric I M)
    (A : Set M) (a : TensorH1Compl g 0 0) (u : M → ℝ)
    (hu : u =ᵐ[riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g a x))
    (hz : u =ᵐ[(riemannianVolumeMeasure I M g).restrict A] 0) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
      ((riemannianVolumeMeasure I M g).restrict A) ∧
    (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
      ∂(riemannianVolumeMeasure I M g).restrict A) = 0 := by
  refine ⟨(scalarGlobalGradient_energy g a).1.mono_measure Measure.restrict_le_self, ?_⟩
  have he : (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict A] 0 := by
    filter_upwards [ae_restrict_of_ae (scalarGlobalGradient_eq_zero_of_representative g a u hu), hz]
      with x hg hx
    have h := hg hx
    change scalarGlobalGradient g a x = (0 : TangentSpace I x) at h
    simp only [h, map_zero, Pi.zero_apply]
  rw [integral_congr_ae he]
  simp only [Pi.zero_apply, integral_zero]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
