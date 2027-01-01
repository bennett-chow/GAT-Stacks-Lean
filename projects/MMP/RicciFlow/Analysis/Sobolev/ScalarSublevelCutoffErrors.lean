/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.SublevelCutoff
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Uniform physical cutoff errors from finite energy -/

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure


open DifferentialGeometry.Integral.DivergenceTheorem

namespace DifferentialGeometry.Analysis

/-- Nonnegative normalized section norms give a logarithm bounded below by one,
with compact sublevels in the topology of the positive locus. -/
theorem compact_log_sublevels
    (N : Type*) [TopologicalSpace N] [CompactSpace N]
    (r : N → ℝ) (hr : Continuous r) (hn : ∀ x, r x ∈ Icc (0 : ℝ) 1) :
    (∀ x : {y : N // 0 < r y}, 1 ≤ 1 - Real.log (r x.val)) ∧
      ∀ R : ℝ, IsCompact {x : {y : N // 0 < r y} | 1 - Real.log (r x.val) ≤ R} := by
  constructor
  · intro x
    have hx := Real.log_nonpos (hn x.val).1 (hn x.val).2
    linarith
  · intro R
    apply Subtype.isCompact_iff.mpr
    have hset :
        Subtype.val '' {x : {y : N // 0 < r y} | 1 - Real.log (r x.val) ≤ R} =
          {x : N | Real.exp (1 - R) ≤ r x} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (Real.le_log_iff_exp_le z.property).mp (by
          change 1 - Real.log (r z.val) ≤ R at hz
          linarith)
      · intro hx
        have hp : 0 < r x := (Real.exp_pos _).trans_le hx
        refine ⟨⟨x, hp⟩, ?_, rfl⟩
        have hl := (Real.le_log_iff_exp_le hp).mpr hx
        change 1 - Real.log (r x) ≤ R
        linarith
    rw [hset]
    exact (isClosed_le continuous_const hr).isCompact


section RegularManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The two errors use the very same native sublevel cutoffs and volume.
Index r : ℕ denotes the physical index k = r + 1, including k = 1. -/
def UniformSublevelCutoffBounds {a b : ℝ}
    (g : Icc a b → SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯) : Prop :=
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let k := fun r : ℕ => (r : ℝ) + 1
  let χ := fun r : ℕ => sublevelCutoff L (k r)
  (∀ r, HasCompactSupport (χ r) ∧ tsupport (χ r) ⊆ {x : M | L x ≤ 2 * k r}) ∧
  (∀ r x, χ r x ∈ Icc (0 : ℝ) 1) ∧
  (∀ x, Tendsto (fun r => χ r x) atTop (𝓝 1)) ∧
  (∀ K : Set M, IsCompact K → ∀ᶠ r in atTop, ∀ x ∈ K, χ r x = 1) ∧
  (∀ t r x, gradientFun (g t) (χ r) x =
      (deriv CutoffProfile.value (L x / k r) / k r) • gradientFun (g t) L x) ∧
  (∀ t r x, ΔG (g t) (χ r) x =
      (deriv CutoffProfile.value (L x / k r) / k r) * ΔG (g t) L x +
      (deriv (deriv CutoffProfile.value) (L x / k r) / k r ^ 2) *
        normGradSqFun (g t) L x) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t r,
    Integrable (normGradSqFun (g t) (χ r)) (μ t) ∧
    (∫ x, normGradSqFun (g t) (χ r) x ∂(μ t)) ≤ C / k r ^ 2 ∧
    Integrable (fun x => |ΔG (g t) (χ r) x|) (μ t) ∧
    (∫ x, |ΔG (g t) (χ r) x| ∂(μ t)) ≤ C * ((k r)⁻¹ + (k r ^ 2)⁻¹)

/-- Native downstream theorem, after independently identified geometric
sublevel, volume, one-sided Laplacian, absolute integrability and energy facts.
In particular, there is no signed-zero hypothesis in this native theorem type.
The original geometric producer and its intersection proof remain separate. -/
def SublevelCutoffsOfFiniteEnergy {a b : ℝ}
    (g : Icc a b → SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯) : Prop :=
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  (∀ x, 1 ≤ L x) →
  (∀ R : ℝ, IsCompact {x : M | L x ≤ R}) →
  ∀ (V D A : ℝ), 0 ≤ V → 0 ≤ D → 0 ≤ A →
  (∀ t, μ t univ < (⊤ : ENNReal)) →
  (∀ t, (μ t).real univ ≤ V) →
  (∀ t x, ΔG (g t) L x ≤ D) →
  (∀ t, Integrable (ΔG (g t) L) (μ t)) →
  (∀ t, Integrable (normGradSqFun (g t) L) (μ t) ∧
    (∫ x, normGradSqFun (g t) L x ∂(μ t)) ≤ A) →
  (∀ t, (∫ x, ΔG (g t) L x ∂(μ t)) = 0 ∧
    Integrable (fun x => |ΔG (g t) L x|) (μ t) ∧
    (∫ x, |ΔG (g t) L x| ∂(μ t)) ≤ 2 * D * V) ∧
  UniformSublevelCutoffBounds g L

private theorem cutoffRadius_ge_one (r : ℕ) : 1 ≤ (r : ℝ) + 1 := by
  exact le_add_of_nonneg_left (Nat.cast_nonneg r)

private theorem cutoffRadius_pos (r : ℕ) : 0 < (r : ℝ) + 1 :=
  lt_of_lt_of_le zero_lt_one (cutoffRadius_ge_one r)

private theorem eventually_le_cutoffRadius (B : ℝ) :
    ∀ᶠ r : ℕ in atTop, B ≤ (r : ℝ) + 1 := by
  obtain ⟨m, hm⟩ := exists_nat_ge B
  filter_upwards [eventually_ge_atTop m] with r hr
  exact hm.trans ((Nat.cast_le.mpr hr : (m : ℝ) ≤ r).trans
    (le_add_of_nonneg_right zero_le_one))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
private theorem cutoff_eventually_one_on_compact (L : C^∞⟮I, M; ℝ⟯)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ r : ℕ in atTop, ∀ x ∈ K, sublevelCutoff L ((r : ℝ) + 1) x = 1 := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image L.contMDiff.continuous.continuousOn
  filter_upwards [eventually_le_cutoffRadius B] with r hr x hx
  exact sublevelCutoff_eq_one L (cutoffRadius_pos r)
    ((hB (Set.mem_image_of_mem L hx)).trans hr)

private theorem cutoff_deriv (k s : ℝ) :
    deriv (fun z => CutoffProfile.value (z / k)) s =
      deriv CutoffProfile.value (s / k) / k := by
  have hη := CutoffProfile.contDiff.differentiable (by simp) (s / k)
  simpa only [div_eq_mul_inv, Function.comp_def, id, one_mul] using
    (hη.hasDerivAt.comp s ((hasDerivAt_id s).div_const k)).deriv

private theorem contDiff_two_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 2 f := by
  apply hf.of_le
  have h : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
  exact h

private theorem cutoff_deriv2 (k s : ℝ) :
    deriv (deriv (fun z => CutoffProfile.value (z / k))) s =
      deriv (deriv CutoffProfile.value) (s / k) / k ^ 2 := by
  have hη : ContDiff ℝ 1 (deriv CutoffProfile.value) :=
    (contDiff_two_of_smooth CutoffProfile.contDiff).deriv' (n := 1)
  have d := (hη.differentiable_one (s / k)).hasDerivAt
  rw [show deriv (fun z => CutoffProfile.value (z / k)) =
      (fun z => deriv CutoffProfile.value (z / k) / k) from funext (cutoff_deriv k)]
  calc
    _ = (deriv (deriv CutoffProfile.value) (s / k) * (1 / k)) / k := by
      simpa only [Function.comp_def, id] using
        ((d.comp s ((hasDerivAt_id s).div_const k)).div_const k).deriv
    _ = _ := by ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem cutoff_grad (g : SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) (k : ℝ) (x : M) :
    gradientFun g (sublevelCutoff L k) x =
      (deriv CutoffProfile.value (L x / k) / k) • gradientFun g L x := by
  have hh : Differentiable ℝ (fun z : ℝ => CutoffProfile.value (z / k)) :=
    (CutoffProfile.contDiff.differentiable (by simp)).comp (differentiable_id.div_const k)
  change gradientFun g (fun y => CutoffProfile.value (L y / k)) x = _
  rw [gradientFun_comp g (hh (L x)) (L.contMDiff.mdifferentiable (by simp) x),
    cutoff_deriv]

omit [SigmaCompactSpace M] in
private theorem cutoff_laplacian (g : SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) (k : ℝ) (x : M) :
    ΔG g (sublevelCutoff L k) x =
      (deriv CutoffProfile.value (L x / k) / k) * ΔG g L x +
      (deriv (deriv CutoffProfile.value) (L x / k) / k ^ 2) * normGradSqFun g L x := by
  let φ : ℝ → ℝ := fun z => CutoffProfile.value (z / k)
  have hφ : ContDiff ℝ ∞ φ := CutoffProfile.contDiff.comp (contDiff_id.div_const k)
  have hφ' : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_two_of_smooth hφ).deriv' (n := 1)
  have hs := laplacian_comp (LeviCivita (I := I) g) g (φ := φ) (f := L) (x := x)
    (hφ.differentiable (by simp)) (hφ'.differentiable_one (L x))
    (L.contMDiff.mdifferentiable (by simp)) (by
      exact (gradientFun_smooth g L.contMDiff).mdifferentiable (by simp) x)
  change laplacian (LeviCivita (I := I) g) g (sublevelCutoff L k) x = _ at hs
  rw [laplacian_levi_eq g (sublevelCutoff L k).contMDiff,
    laplacian_levi_eq g L.contMDiff] at hs
  change _ = deriv φ (L x) * ΔG g L x +
    deriv (deriv φ) (L x) * normGradSqFun g L x at hs
  have hbundled : (⟨(sublevelCutoff L k : M → ℝ), (sublevelCutoff L k).contMDiff⟩ :
      C^∞⟮I, M; ℝ⟯) = sublevelCutoff L k := by
    ext y
    rfl
  rw [hbundled] at hs
  simpa only [φ, cutoff_deriv, cutoff_deriv2] using hs

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem cutoff_energy (g : SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) (k : ℝ) (x : M) :
    normGradSqFun g (sublevelCutoff L k) x =
      (deriv CutoffProfile.value (L x / k) / k) ^ 2 * normGradSqFun g L x := by
  have h := cutoff_grad g L k x
  change gradFun g (sublevelCutoff L k) x =
    (deriv CutoffProfile.value (L x / k) / k) • gradFun g L x at h
  simp only [normGradSqFun_def, h, map_smul, smul_apply, smul_eq_mul]
  ring

/-- A smooth function of finite physical gradient energy has zero total
Laplacian whenever its sublevels are compact and its Laplacian is integrable. -/
theorem integral_laplacian_eq_zero_of_finite_energy
    (g : SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯)
    (hsub : ∀ R : ℝ, IsCompact {x : M | L x ≤ R})
    (hE : Integrable (normGradSqFun g L) (riemannianVolumeMeasure I M g))
    (hΔ : Integrable (ΔG g L) (riemannianVolumeMeasure I M g)) :
    ∫ x, ΔG g L x ∂(riemannianVolumeMeasure I M g) = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let χ := fun (r : ℕ) => sublevelCutoff L ((r : ℝ) + 1)
  let F := fun r (x : M) => χ r x * ΔG g L x
  let a := fun (r : ℕ) (x : M) => deriv CutoffProfile.value (L x / ((r : ℝ) + 1)) / ((r : ℝ) + 1)
  let B := CutoffProfile.derivBound
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hχ (r : ℕ) : HasCompactSupport (χ r) :=
    hasCompactSupport_sublevelCutoff L (cutoffRadius_pos r) (hsub _)
  have hχnorm (r : ℕ) (x : M) : |χ r x| ≤ 1 := by
    have hm := sublevelCutoff_mem_Icc L ((r : ℝ) + 1) x
    rw [abs_of_nonneg hm.1]
    exact hm.2
  have hF (r : ℕ) : Integrable (F r) μ := by
    apply hΔ.abs.mono'
    · exact ((χ r).contMDiff.continuous.mul (Δ_g_contMDiff g L).continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      change ‖χ r x * ΔG g L x‖ ≤ |ΔG g L x|
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχnorm r x)
  have hx (x : M) : ∀ᶠ r : ℕ in atTop, L x ≤ (r : ℝ) + 1 := eventually_le_cutoffRadius (L x)
  have hlimitF : Tendsto (fun r => ∫ x, F r x ∂μ) atTop (𝓝 (∫ x, ΔG g L x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |ΔG g L x|)
      (fun r => (hF r).aestronglyMeasurable) hΔ.abs
      (fun r => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · change ‖χ r x * ΔG g L x‖ ≤ |ΔG g L x|
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχnorm r x)
    · apply Tendsto.congr' (f₁ := fun _ : ℕ => ΔG g L x) _ tendsto_const_nhds
      filter_upwards [hx x] with r hr
      simp [F, χ, sublevelCutoff_eq_one L (cutoffRadius_pos r) hr]
  let G := fun r (x : M) => a r x * normGradSqFun g L x
  have ha (r : ℕ) (x : M) : |a r x| ≤ B := by
    rw [show a r x = deriv CutoffProfile.value (L x / ((r : ℝ) + 1)) / ((r : ℝ) + 1) from rfl,
       abs_div, abs_of_pos (cutoffRadius_pos r)]
    exact (div_le_self (abs_nonneg _) (cutoffRadius_ge_one r)).trans
      (CutoffProfile.abs_deriv_le_derivBound _)
  have ha0 (x : M) : ∀ᶠ r : ℕ in atTop, a r x = 0 := by
    filter_upwards [hx x] with r hr
    have h := CutoffProfile.deriv_zero_of_le ((div_le_one (cutoffRadius_pos r)).mpr hr)
    simp [a,h]
  have hlimitG : Tendsto (fun r => ∫ x, G r x ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : M, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => B * normGradSqFun g L x)
      (fun r => ?_) (hE.const_mul B)
      (fun r => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · have η' : Continuous (deriv CutoffProfile.value) :=
        ((contDiff_two_of_smooth CutoffProfile.contDiff).deriv' (n := 1)).continuous
      have ha' : Continuous (a r) :=
        (η'.comp (L.contMDiff.continuous.div_const _)).div_const _
      exact (ha'.mul (normGradSqFun_continuous g L.contMDiff)).aestronglyMeasurable
    · change ‖a r x * normGradSqFun g L x‖ ≤ B * normGradSqFun g L x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (normGradSqFun_nonneg g L x)]
      exact mul_le_mul_of_nonneg_right (ha r x) (normGradSqFun_nonneg g L x)
    · apply Tendsto.congr' (f₁ := fun _ : ℕ => (0 : ℝ)) _ tendsto_const_nhds
      filter_upwards [ha0 x] with r hr
      simp [G,hr]
  have hjoin (r : ℕ) : (∫ x, F r x ∂μ) = -(∫ x, G r x ∂μ) := by
    let q := χ r
    have hq : HasCompactSupport q := hχ r
    have hqLap : HasCompactSupport (ΔG g q) :=
      hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g q hq)
    have hI : Integrable (fun x : M => L x * ΔG g q x) μ :=
      (L.contMDiff.continuous.mul (Δ_g_contMDiff g q).continuous).integrable_of_hasCompactSupport
        hqLap.mul_left
    have h₂ := green_second_identity_of_hasCompactSupport g L.contMDiff q.contMDiff (Or.inr hq)
    change (∫ x, (L x * ΔG g q x - F r x) ∂μ) = 0 at h₂
    rw [integral_sub hI (hF r), sub_eq_zero] at h₂
    have h₁ := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      g L.contMDiff q.contMDiff hq
    change (∫ x, g.inner x (gradFun g L x) (gradFun g q x) ∂μ) =
      -(∫ x, L x * ΔG g q x ∂μ) at h₁
    have hpoint (x : M) : g.inner x (gradFun g L x) (gradFun g q x) = G r x := by
      have hg := cutoff_grad g L ((r : ℝ) + 1) x
      change gradFun g q x = a r x • gradFun g L x at hg
      rw [hg, map_smul]
      rfl
    rw [integral_congr_ae (Eventually.of_forall hpoint), h₂] at h₁
    linarith
  have hzero : Tendsto (fun r => ∫ x, F r x ∂μ) atTop (𝓝 0) := by
    have hneg := hlimitG.neg
    rw [neg_zero] at hneg
    exact hneg.congr (fun r => (hjoin r).symm)
  exact tendsto_nhds_unique hlimitF hzero

private theorem cutoff_integral_bounds
    (g : SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯)
    {A D : ℝ}
    (hE : Integrable (normGradSqFun g L) (riemannianVolumeMeasure I M g))
    (hEbound : (∫ x, normGradSqFun g L x ∂(riemannianVolumeMeasure I M g)) ≤ A)
    (hΔ : Integrable (fun x => |ΔG g L x|) (riemannianVolumeMeasure I M g))
    (hΔbound : (∫ x, |ΔG g L x| ∂(riemannianVolumeMeasure I M g)) ≤ D)
    {k : ℝ} (hk : 0 < k) :
    let μ := riemannianVolumeMeasure I M g
    let χ := sublevelCutoff L k
    let B := CutoffProfile.derivBound
    Integrable (normGradSqFun g χ) μ ∧
    (∫ x, normGradSqFun g χ x ∂μ) ≤ B ^ 2 * A / k ^ 2 ∧
    Integrable (fun x => |ΔG g χ x|) μ ∧
    (∫ x, |ΔG g χ x| ∂μ) ≤ B * D / k + B * A / k ^ 2 := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let χ := sublevelCutoff L k
  let B := CutoffProfile.derivBound
  have hB : 0 ≤ B := CutoffProfile.derivBound_nonneg
  let a := B / k
  let b := B / k ^ 2
  have ha : 0 ≤ a := div_nonneg hB hk.le
  have hb : 0 ≤ b := div_nonneg hB (sq_nonneg k)
  have h1 (x : M) : |deriv CutoffProfile.value (L x / k) / k| ≤ a := by
    rw [abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (CutoffProfile.abs_deriv_le_derivBound _) hk.le
  have h2 (x : M) : |deriv (deriv CutoffProfile.value) (L x / k) / k ^ 2| ≤ b := by
    rw [abs_div, abs_of_nonneg (sq_nonneg k)]
    exact div_le_div_of_nonneg_right (CutoffProfile.abs_deriv2_le_derivBound _) (sq_nonneg k)
  have hEn (x : M) : 0 ≤ normGradSqFun g L x := normGradSqFun_nonneg g L x
  have hEnχ (x : M) : 0 ≤ normGradSqFun g χ x := normGradSqFun_nonneg g χ x
  have hG (x : M) : normGradSqFun g χ x ≤ a ^ 2 * normGradSqFun g L x := by
    rw [cutoff_energy]
    apply mul_le_mul_of_nonneg_right _ (hEn x)
    rw [← sq_abs (deriv CutoffProfile.value (L x / k) / k)]
    exact (sq_le_sq₀ (abs_nonneg _) ha).mpr (h1 x)
  have hL (x : M) :
      |ΔG g χ x| ≤ a * |ΔG g L x| + b * normGradSqFun g L x := by
    rw [cutoff_laplacian]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hEn x)]
    exact add_le_add (mul_le_mul_of_nonneg_right (h1 x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (h2 x) (hEn x))
  have hGmaj : Integrable (fun x => a ^ 2 * normGradSqFun g L x) μ := hE.const_mul _
  have hLmaj : Integrable (fun x => a * |ΔG g L x| + b * normGradSqFun g L x) μ :=
    (hΔ.const_mul a).add (hE.const_mul b)
  have hGint : Integrable (normGradSqFun g χ) μ :=
    hGmaj.mono_nonneg (normGradSqFun_continuous g χ.contMDiff).aestronglyMeasurable
      (Eventually.of_forall hEnχ) (Eventually.of_forall hG)
  have hLint : Integrable (fun x => |ΔG g χ x|) μ :=
    hLmaj.mono_nonneg ((Δ_g_contMDiff g χ).continuous.abs.aestronglyMeasurable)
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hL)
  refine ⟨hGint, ?_, hLint, ?_⟩
  · calc
      _ ≤ ∫ x, a ^ 2 * normGradSqFun g L x ∂μ := integral_mono hGint hGmaj hG
      _ = a ^ 2 * ∫ x, normGradSqFun g L x ∂μ := integral_const_mul _ _
      _ ≤ a ^ 2 * A := mul_le_mul_of_nonneg_left hEbound (sq_nonneg a)
      _ = _ := by dsimp [a]; ring
  · calc
      _ ≤ ∫ x, (a * |ΔG g L x| + b * normGradSqFun g L x) ∂μ :=
        integral_mono hLint hLmaj hL
      _ = a * (∫ x, |ΔG g L x| ∂μ) + b * ∫ x, normGradSqFun g L x ∂μ := by
        rw [integral_add (hΔ.const_mul a) (hE.const_mul b), integral_const_mul,
          integral_const_mul]
      _ ≤ a * D + b * A := add_le_add
        (mul_le_mul_of_nonneg_left hΔbound ha) (mul_le_mul_of_nonneg_left hEbound hb)
      _ = _ := by dsimp [a, b]; ring

/-- One smooth real exhaustion, sampled at positive integer radii, gives the
same cutoff sequence for both uniform physical error estimates. -/
theorem uniform_sublevel_cutoff_bounds {a b : ℝ}
    (g : Icc a b → SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯)
    (hsub : ∀ R : ℝ, IsCompact {x : M | L x ≤ R})
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hE : ∀ t, Integrable (normGradSqFun (g t) L) (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, normGradSqFun (g t) L x ∂(riemannianVolumeMeasure I M (g t))) ≤ A)
    (hΔ : ∀ t, Integrable (fun x => |ΔG (g t) L x|) (riemannianVolumeMeasure I M (g t)) ∧
      (∫ x, |ΔG (g t) L x| ∂(riemannianVolumeMeasure I M (g t))) ≤ D) :
    UniformSublevelCutoffBounds g L := by
  unfold UniformSublevelCutoffBounds
  let B := CutoffProfile.derivBound
  have hB : 0 ≤ B := CutoffProfile.derivBound_nonneg
  refine ⟨fun r => ⟨hasCompactSupport_sublevelCutoff L (cutoffRadius_pos r) (hsub _),
      tsupport_sublevelCutoff_subset L (cutoffRadius_pos r)⟩,
    fun r x => sublevelCutoff_mem_Icc L _ x, ?_,
    fun _ hK => cutoff_eventually_one_on_compact L hK,
    fun t r x => cutoff_grad (g t) L _ x,
    fun t r x => cutoff_laplacian (g t) L _ x, ?_⟩
  · intro x
    apply Tendsto.congr' (f₁ := fun _ : ℕ => (1 : ℝ)) _ tendsto_const_nhds
    filter_upwards [eventually_le_cutoffRadius (L x)] with r hr
    exact (sublevelCutoff_eq_one L (cutoffRadius_pos r) hr).symm
  · let C := B ^ 2 * A + B * D + B * A
    have hG : 0 ≤ B ^ 2 * A := mul_nonneg (sq_nonneg _) hA
    have hLD : 0 ≤ B * D := mul_nonneg hB hD
    have hLA : 0 ≤ B * A := mul_nonneg hB hA
    have hGD : B ^ 2 * A ≤ C := by dsimp [C]; linarith
    have hDD : B * D ≤ C := by dsimp [C]; linarith
    have hAD : B * A ≤ C := by dsimp [C]; linarith
    refine ⟨C, hG.trans hGD, fun t r => ?_⟩
    let k := (r : ℝ) + 1
    have hk : 0 < k := cutoffRadius_pos r
    obtain ⟨hGI, hGB, hLI, hLB⟩ :=
      cutoff_integral_bounds (g t) L (hE t).1 (hE t).2 (hΔ t).1 (hΔ t).2 hk
    refine ⟨hGI, hGB.trans (div_le_div_of_nonneg_right hGD (sq_nonneg k)), hLI, hLB.trans ?_⟩
    calc
      _ ≤ C / k + C / k ^ 2 :=
        add_le_add (div_le_div_of_nonneg_right hDD hk.le)
          (div_le_div_of_nonneg_right hAD (sq_nonneg k))
      _ = _ := by ring

/-- The signed cancellation and the one-sided bound on the original
Laplacian give the absolute bound and both errors for the same cutoffs. -/
theorem sublevel_cutoffs_of_finite_energy {a b : ℝ}
    (g : Icc a b → SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯) :
    SublevelCutoffsOfFiniteEnergy g L := by
  dsimp only [SublevelCutoffsOfFiniteEnergy]
  intro _ hsub V D A hV hD hA hfinite hvolume hupper hΔ hE
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  have habs (t : Icc a b) :
      (∫ x, ΔG (g t) L x ∂(μ t)) = 0 ∧
      Integrable (fun x => |ΔG (g t) L x|) (μ t) ∧
      (∫ x, |ΔG (g t) L x| ∂(μ t)) ≤ 2 * D * V := by
    let F := ΔG (g t) L
    have hzero : (∫ x, F x ∂(μ t)) = 0 :=
      integral_laplacian_eq_zero_of_finite_energy (g t) L hsub (hE t).1 (hΔ t)
    let : IsFiniteMeasure (μ t) := ⟨hfinite t⟩
    have hpI : Integrable (fun x => max (F x) 0) (μ t) :=
      (hΔ t).sup (integrable_const 0)
    have hp (x : M) : max (F x) 0 ≤ D := max_le (hupper t x) hD
    have hm : (∫ x, max (F x) 0 ∂(μ t)) ≤ V * D := by
      calc
        _ ≤ ∫ _ : M, D ∂(μ t) := integral_mono hpI (integrable_const D) hp
        _ = (μ t).real univ * D := by simp [smul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hvolume t) hD
    refine ⟨hzero, (hΔ t).abs, ?_⟩
    change (∫ x, |F x| ∂(μ t)) ≤ _
    rw [integral_abs_eq_two_mul_integral_posPart_sub_integral (hΔ t), hzero, sub_zero]
    change 2 * (∫ x, max (F x) 0 ∂(μ t)) ≤ 2 * D * V
    linarith
  exact ⟨habs, uniform_sublevel_cutoff_bounds g L hsub hA
    (mul_nonneg (mul_nonneg (by norm_num) hD) hV) hE (fun t => (habs t).2)⟩

end RegularManifold

end DifferentialGeometry.Analysis
