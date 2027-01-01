import IndexTheory.Geometry.ExteriorRiemannDecay
import IndexTheory.Integration.ExteriorCurvatureEnergy
import IndexTheory.Integration.FiniteExteriorSignatureIntegralLimit
import IndexTheory.Geometry.OrthogonalExteriorMetric
import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients
import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Exact flat cutoff of an asymptotically flat end

On an open set of a finite-dimensional inner product space, the metric
`g_R = ψ_R g + (1 - ψ_R) δ` with a radial cutoff `ψ_R` equal to one on `r ≤ R` and to zero on
`r ≥ 2R`. It equals `g` on `r ≤ R`, is Euclidean on `r ≥ 2R`, and is invariant under linear
isometries preserving `g`. Under `C²` decay `|∂ᵏ(g - δ)| ≤ C r^{-τ-k}` the bounds are uniform in
`R`: `|Rm(g_R)| = O(R^{-τ-2})` on `r ≥ R` and `∫_{r>R} |L₁(g_R)| dV = O(R^{-2τ})`, also for the
lifted ALE end metric. The descent of `g_R` to the manifold and its gluing are not done here.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators Topology

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-! ### Convex combination of two metrics (local copy of the uncompiled DG construction) -/

section ConvexComb

open Bundle ContinuousLinearMap Bornology DifferentialGeometry.Geometry

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def convexCombForm (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  χ x • g₁.inner x + (1 - χ x) • g₂.inner x

omit [FiniteDimensional ℝ E'] in
private lemma convexCombForm_apply (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (x : M) (v w : TangentSpace I x) :
    convexCombForm (I := I) g₁ g₂ χ x v w =
      χ x • g₁.inner x v w + (1 - χ x) • g₂.inner x v w := by
  simp [convexCombForm, add_apply, smul_apply]

omit [FiniteDimensional ℝ E'] in
private lemma convexCombForm_symm (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (x : M) (v w : TangentSpace I x) :
    convexCombForm (I := I) g₁ g₂ χ x v w = convexCombForm (I := I) g₁ g₂ χ x w v := by
  rw [convexCombForm_apply, convexCombForm_apply, g₁.symm x v w, g₂.symm x v w]

omit [FiniteDimensional ℝ E'] in
private lemma convexCombForm_pos (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < convexCombForm (I := I) g₁ g₂ χ x v v := by
  rw [convexCombForm_apply]
  simp only [smul_eq_mul]
  have h1 := g₁.pos x v hv
  have h2 := g₂.pos x v hv
  have ha : 0 ≤ χ x := (hχ01 x).1
  have hb : 0 ≤ 1 - χ x := by linarith [(hχ01 x).2]
  rcases lt_or_eq_of_le ha with ha' | ha'
  · have hb1 : 0 < χ x * g₁.inner x v v := mul_pos ha' h1
    have hb2 : 0 ≤ (1 - χ x) * g₂.inner x v v := mul_nonneg hb h2.le
    positivity
  · rw [← ha']
    have hb1 : (1 : ℝ) - 0 = 1 := by ring
    rw [hb1]
    simpa using h2

private lemma frameVec_contMDiffAt (x₀ : M) (i : Fin (Module.finrank ℝ E')) {x : M}
    (hx : x ∈ (trivializationAt E' (TangentSpace I) x₀).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E')) ∞
      (fun y : M => TotalSpace.mk' E' y (frameVec (I := I) x₀ i y)) x := by
  set e := trivializationAt E' (TangentSpace I) x₀ with he
  set b := Module.finBasis ℝ E' with hb
  have hfr : frameVec (I := I) x₀ i =ᶠ[𝓝 x] e.localFrame b i := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change (e.symmL ℝ y) (b i) = e.localFrame b i y
    rw [Bundle.Trivialization.localFrame, dite_eq_left hy]
    rw [Bundle.Trivialization.basisAt, Module.Basis.map_apply,
      Bundle.Trivialization.linearEquivAt_symm_apply]
    exact e.symmL_apply hy (b i)
  refine (contMDiffAt_localFrame_of_mem (I := I) (n := (∞ : WithTop ℕ∞)) (e := e) (b := b)
    (i := i) hx).congr_of_eventuallyEq ?_
  exact hfr.mono (fun y hy => congrArg (TotalSpace.mk' E' y) hy)

private lemma convexCombForm_coeff_contMDiffOn (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (x₀ : M) (i j : Fin (Module.finrank ℝ E')) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => convexCombForm (I := I) g₁ g₂ χ x
        (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x))
      (trivializationAt E' (TangentSpace I) x₀).baseSet := by
  have hrw : (fun x => convexCombForm (I := I) g₁ g₂ χ x
        (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x))
      = (fun x => χ x * g₁.inner x (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x)
          + (1 - χ x) * g₂.inner x (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x)) := by
    funext x
    rw [convexCombForm_apply]
    simp [smul_eq_mul]
  rw [hrw]
  intro x hx
  have hfri := frameVec_contMDiffAt (I := I) x₀ i hx
  have hfrj := frameVec_contMDiffAt (I := I) x₀ j hx
  have hg1 :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y : M => g₁.inner y (frameVec (I := I) x₀ i y) (frameVec (I := I) x₀ j y)) x :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g₁ hfri hfrj le_rfl
  have hg2 :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y : M => g₂.inner y (frameVec (I := I) x₀ i y) (frameVec (I := I) x₀ j y)) x :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g₂ hfri hfrj le_rfl
  have hχx : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ χ x := hχ x
  have hχ1x : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : M => 1 - χ y) x :=
    contMDiffAt_const.sub hχx
  exact ((hχx.mul hg1).add (hχ1x.mul hg2)).contMDiffWithinAt


/-- Convex combination `χ g₁ + (1 - χ) g₂` of two smooth metrics with a smooth `[0,1]` weight. -/
private noncomputable def metricConvexComb
    (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    SmoothRiemannianMetric I M :=
  (smoothMetric_of_localCoeff (I := I) (convexCombForm (I := I) g₁ g₂ χ)
    (fun x v w => convexCombForm_symm (I := I) g₁ g₂ χ x v w)
    (fun x v hv => convexCombForm_pos (I := I) g₁ g₂ χ hχ01 x v hv)
    (fun x₀ i j => convexCombForm_coeff_contMDiffOn (I := I) g₁ g₂ χ hχ x₀ i j)).choose

private theorem metricConvexComb_inner
    (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (x : M) (v w : TangentSpace I x) :
    (metricConvexComb g₁ g₂ χ hχ hχ01).inner x v w =
      χ x • g₁.inner x v w + (1 - χ x) • g₂.inner x v w := by
  rw [show (metricConvexComb g₁ g₂ χ hχ hχ01).inner x v w
        = convexCombForm (I := I) g₁ g₂ χ x v w from
      (smoothMetric_of_localCoeff (I := I) (convexCombForm (I := I) g₁ g₂ χ)
        (fun x v w => convexCombForm_symm (I := I) g₁ g₂ χ x v w)
        (fun x v hv => convexCombForm_pos (I := I) g₁ g₂ χ hχ01 x v hv)
        (fun x₀ i j => convexCombForm_coeff_contMDiffOn
          (I := I) g₁ g₂ χ hχ x₀ i j)).choose_spec x v w]
  exact convexCombForm_apply (I := I) g₁ g₂ χ x v w

end ConvexComb

/-! ### The radial cutoff `ψ_R(x) = χ(‖x‖²/R²)` -/

/-- Smooth radial cutoff: `1` on `‖x‖ ≤ R`, `0` on `‖x‖ ≥ 2R`, with values in `[0,1]`. -/
noncomputable def radialCutoff (R : ℝ) (x : E) : ℝ :=
  DifferentialGeometry.Analysis.CutoffProfile.value (‖x‖ ^ 2 / R ^ 2)

theorem contDiff_radialCutoff (R : ℝ) : ContDiff ℝ ∞ (radialCutoff (E := E) R) :=
  DifferentialGeometry.Analysis.CutoffProfile.contDiff.comp ((contDiff_norm_sq ℝ).div_const _)

omit [InnerProductSpace ℝ E] in
theorem radialCutoff_mem_Icc (R : ℝ) (x : E) : radialCutoff R x ∈ Icc (0 : ℝ) 1 :=
  DifferentialGeometry.Analysis.CutoffProfile.mem_Icc _

omit [InnerProductSpace ℝ E] in
theorem radialCutoff_eq_one {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    radialCutoff R x = 1 := by
  apply DifferentialGeometry.Analysis.CutoffProfile.one_of_le_one
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

omit [InnerProductSpace ℝ E] in
theorem radialCutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : 2 * R ≤ ‖x‖) :
    radialCutoff R x = 0 := by
  apply DifferentialGeometry.Analysis.CutoffProfile.zero_of_two_le
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private theorem radialCutoff_scale {R : ℝ} (hR : 0 < R) :
    radialCutoff (E := E) R = radialCutoff 1 ∘ (R⁻¹ • ContinuousLinearMap.id ℝ E) := by
  funext x
  have hx : (R⁻¹ • ContinuousLinearMap.id ℝ E) x = R⁻¹ • x := rfl
  simp only [radialCutoff, Function.comp_apply, hx, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hR, one_pow, div_one]
  congr 1
  field_simp

variable [FiniteDimensional ℝ E]

private theorem hasCompactSupport_radialCutoff_one : HasCompactSupport (radialCutoff (E := E) 1) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun x hx => by
    apply radialCutoff_eq_zero one_pos
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    linarith

private theorem exists_bound_iteratedFDeriv_radialCutoff_one (i : ℕ) :
    ∃ B : ℝ, ∀ y : E, ‖iteratedFDeriv ℝ i (radialCutoff (E := E) 1) y‖ ≤ B :=
  ((contDiff_radialCutoff 1).continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
    (hasCompactSupport_radialCutoff_one.iteratedFDeriv i)

omit [FiniteDimensional ℝ E] in
private theorem norm_iteratedFDeriv_radialCutoff_le {R : ℝ} (hR : 0 < R) (i : ℕ) (x : E)
    {B : ℝ} (hB : ∀ y : E, ‖iteratedFDeriv ℝ i (radialCutoff (E := E) 1) y‖ ≤ B) :
    ‖iteratedFDeriv ℝ i (radialCutoff (E := E) R) x‖ ≤ B * (R⁻¹) ^ i := by
  rw [radialCutoff_scale hR, ContinuousLinearMap.iteratedFDeriv_comp_right _
    (contDiff_radialCutoff 1) x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hn : ‖R⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ R⁻¹ := by
    refine (norm_smul_le (R⁻¹) (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact mul_le_of_le_one_right (inv_pos.mpr hR).le (ContinuousLinearMap.norm_id_le)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  exact mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) hn i) (by positivity) hB0

/-- **Fixed-annulus scaling of the cutoff.** There is one constant `B` with
`‖Dⁱ ψ_R(x)‖ ≤ B ‖x‖^{-i}` for all `R > 0`, `i ≤ 2` and `x ≠ 0`. -/
theorem exists_norm_iteratedFDeriv_radialCutoff_le :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ R : ℝ, 0 < R → ∀ i : ℕ, i ≤ 2 → ∀ x : E, x ≠ 0 →
      ‖iteratedFDeriv ℝ i (radialCutoff (E := E) R) x‖ ≤ B * ‖x‖ ^ (-(i : ℝ)) := by
  obtain ⟨B0, hB0⟩ := exists_bound_iteratedFDeriv_radialCutoff_one (E := E) 0
  obtain ⟨B1, hB1⟩ := exists_bound_iteratedFDeriv_radialCutoff_one (E := E) 1
  obtain ⟨B2, hB2⟩ := exists_bound_iteratedFDeriv_radialCutoff_one (E := E) 2
  set B := 1 + 4 * (|B0| + |B1| + |B2|)
  have hBi : ∀ i : ℕ, i ≤ 2 → ∀ y : E,
      ‖iteratedFDeriv ℝ i (radialCutoff (E := E) 1) y‖ ≤ |B0| + |B1| + |B2| := by
    intro i hi y
    interval_cases i
    · exact (hB0 y).trans (by linarith [le_abs_self B0, abs_nonneg B1, abs_nonneg B2])
    · exact (hB1 y).trans (by linarith [le_abs_self B1, abs_nonneg B0, abs_nonneg B2])
    · exact (hB2 y).trans (by linarith [le_abs_self B2, abs_nonneg B0, abs_nonneg B1])
  refine ⟨B, le_add_of_nonneg_right (by positivity), fun R hR i hi x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpow : ‖x‖ ^ (-(i : ℝ)) = ((‖x‖) ^ i)⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
  rw [hpow]
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    rw [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (radialCutoff_mem_Icc R x).1]
    have := (radialCutoff_mem_Icc R x).2
    linarith [abs_nonneg B0, abs_nonneg B1, abs_nonneg B2]
  have hconst : ∀ c : ℝ, radialCutoff (E := E) R =ᶠ[𝓝 x] (fun _ => c) →
      ‖iteratedFDeriv ℝ i (radialCutoff (E := E) R) x‖ ≤ B * (‖x‖ ^ i)⁻¹ := by
    intro c hc
    rw [(hc.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hpos.ne' c]
    simp only [Pi.zero_apply, norm_zero]
    positivity
  rcases lt_or_ge ‖x‖ R with h1 | h1
  · refine hconst 1 ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with y hy
    exact radialCutoff_eq_one hR hy.le
  rcases lt_or_ge (2 * R) ‖x‖ with h2 | h2
  · refine hconst 0 ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with y hy
    exact radialCutoff_eq_zero hR hy.le
  have hb := norm_iteratedFDeriv_radialCutoff_le hR i x (hBi i hi)
  have hR2 : R⁻¹ ≤ 2 * ‖x‖⁻¹ := by
    rw [inv_le_comm₀ hR (by positivity), mul_inv, inv_inv]
    linarith
  have hRi : R⁻¹ ^ i ≤ 4 * (‖x‖ ^ i)⁻¹ := by
    calc R⁻¹ ^ i ≤ (2 * ‖x‖⁻¹) ^ i := pow_le_pow_left₀ (by positivity) hR2 i
      _ = 2 ^ i * (‖x‖ ^ i)⁻¹ := by rw [mul_pow, inv_pow]
      _ ≤ 4 * (‖x‖ ^ i)⁻¹ := by
          gcongr
          calc (2 : ℝ) ^ i ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hi
            _ = 4 := by norm_num
  calc ‖iteratedFDeriv ℝ i (radialCutoff (E := E) R) x‖
      ≤ (|B0| + |B1| + |B2|) * R⁻¹ ^ i := hb
    _ ≤ (|B0| + |B1| + |B2|) * (4 * (‖x‖ ^ i)⁻¹) := by gcongr
    _ ≤ B * (‖x‖ ^ i)⁻¹ := by
        have : 0 ≤ (‖x‖ ^ i)⁻¹ := by positivity
        nlinarith [abs_nonneg B0, abs_nonneg B1, abs_nonneg B2]


/-! ### The exactly flat cutoff of a metric on a Euclidean open set -/

/-- **Flat cutoff of a metric.** On an open `U ⊆ E`, interpolate between `g` and the
Euclidean metric: `g_R = ψ_R g + (1 - ψ_R) δ`, with `ψ_R(x) = χ(‖x‖²/R²)`. It is a convex
combination of positive forms, hence an actual smooth metric for every `R`. -/
noncomputable def flatCutoffMetric (U : TopologicalSpace.Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (R : ℝ) : SmoothRiemannianMetric 𝓘(ℝ, E) U :=
  metricConvexComb g (euclideanMetric.restrictOpen U) (fun x => radialCutoff R (x : E))
    ((contDiff_radialCutoff R).contMDiff.comp contMDiff_subtype_val)
    (fun x => radialCutoff_mem_Icc R (x : E))

theorem flatCutoffMetric_inner (U : TopologicalSpace.Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (R : ℝ) (x : U) (v w : E) :
    (flatCutoffMetric U g R).inner x v w =
      radialCutoff R (x : E) * g.inner x v w + (1 - radialCutoff R (x : E)) * inner ℝ v w := by
  unfold flatCutoffMetric
  erw [metricConvexComb_inner]
  rfl

/-- `g_R = g` on `‖x‖ ≤ R`. -/
theorem flatCutoffMetric_inner_of_le (U : TopologicalSpace.Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) {R : ℝ} (hR : 0 < R) (x : U) (hx : ‖(x : E)‖ ≤ R)
    (v w : E) : (flatCutoffMetric U g R).inner x v w = g.inner x v w := by
  rw [flatCutoffMetric_inner, radialCutoff_eq_one hR hx]
  ring

/-- `g_R` is exactly Euclidean on `‖x‖ ≥ 2R`. -/
theorem flatCutoffMetric_inner_of_ge (U : TopologicalSpace.Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) {R : ℝ} (hR : 0 < R) (x : U) (hx : 2 * R ≤ ‖(x : E)‖)
    (v w : E) : (flatCutoffMetric U g R).inner x v w = inner ℝ v w := by
  rw [flatCutoffMetric_inner, radialCutoff_eq_zero hR hx]
  ring

/-- **Invariance.** If a linear isometry `A` carries `x` to `y` and preserves `g` there, it
preserves `g_R`; hence `g_R` is invariant under any finite orthogonal action preserving `g`. -/
theorem flatCutoffMetric_inner_isometry (U : TopologicalSpace.Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (R : ℝ) (A : E ≃ₗᵢ[ℝ] E) (x y : U)
    (hxy : (y : E) = A x) (hg : ∀ v w : E, g.inner y (A v) (A w) = g.inner x v w) (v w : E) :
    (flatCutoffMetric U g R).inner y (A v) (A w) = (flatCutoffMetric U g R).inner x v w := by
  rw [flatCutoffMetric_inner, flatCutoffMetric_inner, hg, hxy, LinearIsometryEquiv.inner_map_map]
  simp only [radialCutoff, LinearIsometryEquiv.norm_map]

private theorem metricCoefficientsOnOpen_flatCutoff_sub (U : TopologicalSpace.Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (R : ℝ) (x : U) :
    metricCoefficientsOnOpen U (flatCutoffMetric U g R) x -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ) =
      radialCutoff R (x : E) • (metricCoefficientsOnOpen U g x -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) := by
  ext v w
  simp only [metricCoefficientsOnOpen_apply]
  change (flatCutoffMetric U g R).inner x v w - inner ℝ v w =
    radialCutoff R (x : E) * (g.inner x v w - inner ℝ v w)
  rw [flatCutoffMetric_inner]
  ring

/-- **Uniform C² decay of the cutoff metric.** If `g` has C² Euclidean decay
`‖Dᵏ(g - δ)‖ ≤ C r^{-τ-k}` (`k ≤ 2`, `r ≥ R_d`), then every cutoff `g_R` has C² decay of the
same form with one constant `C'` independent of `R`. -/
theorem exists_flatCutoffMetric_coefficient_decay (U : TopologicalSpace.Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) {C τ Rd : ℝ} (hC : 0 ≤ C) (hRd : 0 < Rd)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, Rd ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R : ℝ, 0 < R → ∀ k : ℕ, k ≤ 2 → ∀ x : U, Rd ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U (flatCutoffMetric U g R) y -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C' * ‖(x : E)‖ ^ (-τ - (k : ℝ)) := by
  obtain ⟨B, hB1, hB⟩ := exists_norm_iteratedFDeriv_radialCutoff_le (E := E)
  refine ⟨4 * B * C, by positivity, fun R hR k hk x hx => ?_⟩
  set δ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hx0 : 0 < ‖(x : E)‖ := hRd.trans_le hx
  have hxne : (x : E) ≠ 0 := norm_pos_iff.mp hx0
  set F : E → E →L[ℝ] E →L[ℝ] ℝ := fun y => metricCoefficientsOnOpen U g y - δ
  have hev : (fun y => metricCoefficientsOnOpen U (flatCutoffMetric U g R) y - δ) =ᶠ[𝓝 (x : E)]
      fun y => radialCutoff R y • F y := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact metricCoefficientsOnOpen_flatCutoff_sub U g R ⟨y, hy⟩
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  have hFc : ContDiffOn ℝ 2 F U := fun y hy =>
    (((contDiffAt_metricCoefficientsOnOpen U g ⟨y, hy⟩).sub contDiffAt_const).of_le
      (by simp)).contDiffWithinAt
  have hψc : ContDiffOn ℝ 2 (radialCutoff (E := E) R) U :=
    ((contDiff_radialCutoff R).of_le (by simp)).contDiffOn
  have hL := norm_iteratedFDerivWithin_smul_le hψc hFc U.isOpen.uniqueDiffOn x.property
    (n := k) (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k U.isOpen x.property] at hL
  refine hL.trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (radialCutoff (E := E) R) U x‖ *
        ‖iteratedFDerivWithin ℝ (k - i) F U x‖ ≤
      (k.choose i : ℝ) * (B * C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i U.isOpen x.property,
      iteratedFDerivWithin_of_isOpen (k - i) U.isOpen x.property]
    have h1 := hB R hR i (hik.trans hk) x hxne
    have h2 := hdecay (k - i) (by omega) x hx
    have hexp : ‖(x : E)‖ ^ (-(i : ℝ)) * ‖(x : E)‖ ^ (-τ - ((k - i : ℕ) : ℝ)) =
        ‖(x : E)‖ ^ (-τ - (k : ℝ)) := by
      rw [← Real.rpow_add hx0, Nat.cast_sub hik]
      ring_nf
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (radialCutoff (E := E) R) x‖ *
          ‖iteratedFDeriv ℝ (k - i) F x‖
        ≤ (k.choose i : ℝ) * (B * ‖(x : E)‖ ^ (-(i : ℝ))) *
            (C * ‖(x : E)‖ ^ (-τ - ((k - i : ℕ) : ℝ))) := by
          gcongr
      _ = (k.choose i : ℝ) * (B * C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) := by
          rw [← hexp]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) ≤ 4 := by
    have := Nat.sum_range_choose k
    have h' : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
      exact_mod_cast this
    rw [h']
    calc (2 : ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
      _ = 4 := by norm_num
  have hnn : 0 ≤ B * C * ‖(x : E)‖ ^ (-τ - (k : ℝ)) := by positivity
  calc (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (B * C * ‖(x : E)‖ ^ (-τ - (k : ℝ)))
      ≤ 4 * (B * C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) := mul_le_mul_of_nonneg_right hsum hnn
    _ = _ := by ring

/-- **Fixed-annulus estimate.** On `R ≤ ‖x‖` (in particular on the transition annulus
`R ≤ ‖x‖ ≤ 2R`) the cutoff metric satisfies `‖Dᵏ(g_R - δ)‖ ≤ C' R^{-τ-k}`, `k ≤ 2`, with `C'`
independent of `R ≥ R_d`. -/
theorem exists_flatCutoffMetric_annulus_bound (U : TopologicalSpace.Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) {C τ Rd : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hRd : 0 < Rd)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, Rd ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R : ℝ, Rd ≤ R → ∀ k : ℕ, k ≤ 2 → ∀ x : U, R ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U (flatCutoffMetric U g R) y -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤ C' * R ^ (-τ - (k : ℝ)) := by
  obtain ⟨C', hC', h⟩ := exists_flatCutoffMetric_coefficient_decay U g hC hRd hdecay
  refine ⟨C', hC', fun R hR k hk x hx => ?_⟩
  have hR0 : 0 < R := hRd.trans_le hR
  refine (h R hR0 k hk x (hR.trans hx)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hR0 hx (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith))
    hC'


/-! ### Uniform curvature decay (constants depend only on the decay data) -/

section UniformInverseGram

open scoped Matrix.Norms.Elementwise

private local instance : NormedAddCommGroup
    ((E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
    (E := E →L[ℝ] E →L[ℝ] ℝ)
    (F := Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)

/-- Uniform version of `exists_late_inverseGram_bound_of_coefficient_decay`: the late radius and
the bound depend only on `C`, `τ`, `R₀`, not on the metric. -/
private theorem exists_uniform_late_inverseGram_bound (U : TopologicalSpace.Opens E)
    {C τ R₀ : ℝ} (hτ : 0 < τ) :
    ∃ R₁ A : ℝ, R₀ ≤ R₁ ∧ 0 ≤ A ∧ ∀ g : SmoothRiemannianMetric 𝓘(ℝ,E) U,
      (∀ x : U, R₀ ≤ ‖(x : E)‖ →
        ‖metricCoefficientsOnOpen U g x - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤
          C * ‖(x : E)‖ ^ (-τ)) →
      ∀ α x : U, R₁ ≤ ‖(x : E)‖ →
        ∀ i j : Fin (Module.finrank ℝ E), |chartInvGramOnE g α i j x| ≤ A := by
  let b := chartModelBasis E
  let L := bilinearComponentMap b
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hLB : L B = Matrix.gram ℝ b := by ext i j; rfl
  obtain ⟨ε,A,hε,hA,hnear⟩ := exists_inverse_bound_of_near_gram b
  have hlim : Tendsto (fun R : ℝ => (‖L‖ * C) * R ^ (-τ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hτ).const_mul (‖L‖ * C)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max R₀ R,A,le_max_left _ _,hA,fun g hdecay α x hx i j => ?_⟩
  have hx₀ : R₀ ≤ ‖(x : E)‖ := (le_max_left _ _).trans hx
  have hxR : R ≤ ‖(x : E)‖ := (le_max_right _ _).trans hx
  have hclose : ‖L (metricCoefficientsOnOpen U g x) - Matrix.gram ℝ b‖ < ε := by
    rw [← hLB,← map_sub]
    calc
      ‖L (metricCoefficientsOnOpen U g x - B)‖ ≤
          ‖L‖ * ‖metricCoefficientsOnOpen U g x - B‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (C * ‖(x : E)‖ ^ (-τ)) :=
        mul_le_mul_of_nonneg_left (hdecay x hx₀) (norm_nonneg _)
      _ = (‖L‖ * C) * ‖(x : E)‖ ^ (-τ) := by ring
      _ < ε := hR _ hxR
  have hgram : chartGramMatrix g α x = L (metricCoefficientsOnOpen U g x) := by
    ext i j
    rw [chartGramMatrix_apply]
    change g.inner x (chartBasisVecFiber α i x) (chartBasisVecFiber α j x) =
      metricCoefficientsOnOpen U g x (b i) (b j)
    rw [metricCoefficientsOnOpen_apply]
    simp only [chartBasisVecFiber,symmL_opens_model]
    rfl
  rw [chartInvGramOnE_def,extChartAt_opens_symm_apply,chartInvGramMatrix,hgram]
  exact hnear _ hclose i j

end UniformInverseGram

section UniformDerivative

private local instance (k : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] ℝ)) := by
  exact ContinuousMultilinearMap.normedAddCommGroup' (𝕜 := ℝ) (G' := E)
    (G := E →L[ℝ] E →L[ℝ] ℝ) (ι := Fin k)

omit [FiniteDimensional ℝ E] in
private theorem multilinear_bilinear_component_le' {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] ℝ))
    (v : Fin k → E) (w z : E) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i, ‖v i‖ ≤ B) (hw : ‖w‖ ≤ B) (hz : ‖z‖ ≤ B) :
    |T v w z| ≤ ‖T‖ * B ^ (k + 2) := by
  have hp : (∏ i, ‖v i‖) ≤ B ^ k := by
    calc
      (∏ i, ‖v i‖) ≤ ∏ _i : Fin k, B :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i)
      _ = B ^ k := by simp
  calc
    |T v w z| ≤ ‖T v‖ * ‖w‖ * ‖z‖ := (T v).le_opNorm₂ w z
    _ ≤ (‖T‖ * B ^ k) * B * B :=
      mul_le_mul (mul_le_mul ((T.le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) hw (norm_nonneg _) (by positivity))
        hz (norm_nonneg _) (by positivity)
    _ = ‖T‖ * B ^ (k + 2) := by rw [pow_add]; ring

/-- Uniform version of `exists_coordinate_metric_derivative_decay` with the explicit constant
`C (1 + Σ ‖bᵢ‖)⁴`. -/
private theorem coordinate_metric_derivative_decay_uniform
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (B : E →L[ℝ] E →L[ℝ] ℝ) {C τ R₀ : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y - B) x‖ ≤
        C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) :
    ∀ α x : U, R₀ ≤ ‖(x : E)‖ →
      (∀ d i j, |partialDeriv d (chartGramOnE g α i j) x| ≤
        (C * (1 + ∑ i, ‖chartModelBasis E i‖) ^ 4) * ‖(x : E)‖ ^ (-τ - 1)) ∧
      (∀ d e i j, |partialDeriv d (partialDeriv e (chartGramOnE g α i j)) x| ≤
        (C * (1 + ∑ i, ‖chartModelBasis E i‖) ^ 4) * ‖(x : E)‖ ^ (-τ - 2)) := by
  classical
  let b := chartModelBasis E
  let A : ℝ := 1 + ∑ i, ‖b i‖
  have hA : 1 ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hA₀ : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1).trans hA
  have hb (i) : ‖b i‖ ≤ A := by
    have hh : ‖b i‖ ≤ ∑ j, ‖b j‖ := Finset.single_le_sum
      (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)
    dsimp only [A]
    linarith
  intro α x hx
  have hd (k : ℕ) (hk : k ≤ 1) (s : Fin (k + 1) → Fin (Module.finrank ℝ E)) (i j) :
      |iteratedFDeriv ℝ (k + 1) (metricCoefficientsOnOpen U g) x
        (fun d => b (s d)) (b i) (b j)| ≤
        (C * A ^ 4) * ‖(x : E)‖ ^ (-τ - ((k + 1 : ℕ) : ℝ)) := by
    have hdec := hdecay (k+1) (by omega) x hx
    rw [iteratedFDeriv_succ_sub_const] at hdec
    have hr : 0 ≤ ‖(x : E)‖ ^ (-τ - ((k + 1 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (norm_nonneg _) _
    calc
      _ ≤ ‖iteratedFDeriv ℝ (k + 1) (metricCoefficientsOnOpen U g) x‖ * A ^ (k + 1 + 2) :=
        multilinear_bilinear_component_le' _ _ _ _ hA₀ (fun d => hb (s d)) (hb i) (hb j)
      _ ≤ (C * ‖(x : E)‖ ^ (-τ - ((k + 1 : ℕ) : ℝ))) * A ^ 4 :=
        mul_le_mul hdec (pow_le_pow_right₀ hA (by omega)) (by positivity) (mul_nonneg hC hr)
      _ = _ := by ring
  constructor
  · intro d i j
    rw [partialDeriv_chartGramOnE_eq_coefficient_derivative]
    have hv : (fun t : Fin 1 => b (![d] t)) = ![b d] := by funext t; fin_cases t; rfl
    have hh := hd 0 (by omega) ![d] i j
    rw [hv] at hh
    simpa only [Nat.reduceAdd,Nat.cast_one,b] using hh
  · intro d e i j
    rw [partialDeriv_partialDeriv_chartGramOnE_eq_coefficient_derivative]
    have hv : (fun t : Fin 2 => b (![d,e] t)) = ![b d,b e] := by funext t; fin_cases t <;> rfl
    have hh := hd 1 (by omega) ![d,e] i j
    rw [hv] at hh
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,b] using hh

end UniformDerivative

/-- Uniform version of `exists_late_chartRiemannTensor_decay_of_coefficient_decay`. -/
private theorem exists_uniform_late_chartRiemannTensor_decay (U : TopologicalSpace.Opens E)
    {C τ R₀ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) :
    ∃ R₁ D : ℝ, R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧ ∀ g : SmoothRiemannianMetric 𝓘(ℝ,E) U,
      (∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : E)‖ →
        ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
          (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
          C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) →
      ∀ α x : U, R₁ ≤ ‖(x : E)‖ → ∀ i j k l : Fin (Module.finrank ℝ E),
      |chartRiemannTensor g α i j k l x| ≤ D * ‖(x : E)‖ ^ (-τ - 2) := by
  obtain ⟨R,A,hR,hA,hinv⟩ := exists_uniform_late_inverseGram_bound U (C := C) (R₀ := R₀) hτ
  set D : ℝ := C * (1 + ∑ i, ‖chartModelBasis E i‖) ^ 4
  have hD : 0 ≤ D := mul_nonneg hC (by positivity)
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨max R 1,3*n*A*D+(15/2)*n^3*A^2*D^2,
    hR.trans (le_max_left _ _),le_max_right _ _,by positivity,fun g hdecay α x hx i j k l => ?_⟩
  have hzero (x : U) (hx : R₀ ≤ ‖(x : E)‖) :
      ‖metricCoefficientsOnOpen U g x - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤
        C * ‖(x : E)‖ ^ (-τ) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using hdecay 0 (by omega) x hx
  have hder := coordinate_metric_derivative_decay_uniform U g
    (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ) hC hdecay
  have hxR : R ≤ ‖(x : E)‖ := (le_max_left _ _).trans hx
  have hx₀ := hR.trans hxR
  have hx₁ : 1 ≤ ‖(x : E)‖ := (le_max_right _ _).trans hx
  have hbound := chartRiemannTensor_abs_le_of_metric_jet_bounds g α
    (mem_interior_extChartAt_opens_target U α x) hA
    (mul_nonneg hD (Real.rpow_nonneg (norm_nonneg _) _))
    (hinv g hzero α x hxR) (hder α x hx₀).1 (hder α x hx₀).2 i j k l
  have hpow : (‖(x : E)‖ ^ (-τ - 1)) ^ 2 ≤ ‖(x : E)‖ ^ (-τ - 2) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num; linarith)
  have hquad : (D * ‖(x : E)‖ ^ (-τ - 1)) ^ 2 ≤ D ^ 2 * ‖(x : E)‖ ^ (-τ - 2) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  calc
    _ ≤ 3*n*A*(D*‖(x : E)‖^(-τ-2))+
        (15/2)*n^3*A^2*(D*‖(x : E)‖^(-τ-1))^2 := hbound
    _ ≤ 3*n*A*(D*‖(x : E)‖^(-τ-2))+
        (15/2)*n^3*A^2*(D^2*‖(x : E)‖^(-τ-2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hquad
        (by positivity : 0 ≤ (15/2 : ℝ)*n^3*A^2))
    _ = _ := by ring

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Uniform full curvature decay.** For C² Euclidean decay data `(C, τ, R₀)`, one late
radius `R₁` and one constant `D` give `|Rm|² ≤ D r^{-2τ-4}` on `r ≥ R₁` for *every* metric on
`U` with that decay. -/
theorem exists_uniform_late_normSq_metricRm04At_decay (U : TopologicalSpace.Opens E)
    {C τ R₀ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) :
    ∃ R₁ D : ℝ, R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧ ∀ g : SmoothRiemannianMetric 𝓘(ℝ,E) U,
      (∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : E)‖ →
        ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
          (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
          C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) →
      ∀ x : U, R₁ ≤ ‖(x : E)‖ →
        normSq0S g x 4 (metricRm04At g x) ≤ D * ‖(x : E)‖ ^ (-2*τ-4) := by
  classical
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  obtain ⟨R,Q,hR,hR₁,hQ,hRm⟩ := exists_uniform_late_chartRiemannTensor_decay U
    (C := C) (R₀ := R₀) hC hτ
  obtain ⟨S,A,_,hA,hinv⟩ := exists_uniform_late_inverseGram_bound U (C := C) (R₀ := R₀) hτ
  let b := chartModelBasis E
  let B₀ : ℝ := 1 + ∑ i, ‖b i‖
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hb (i) : ‖b i‖ ≤ B₀ := by
    have hh : ‖b i‖ ≤ ∑ j, ‖b j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)
    dsimp only [B₀]
    linarith
  let G := (C + ‖B‖) * B₀ ^ 2
  have hG : 0 ≤ G := mul_nonneg (add_nonneg hC (norm_nonneg _)) (sq_nonneg _)
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨max R S,n^10*A^4*G^2*Q^2,hR.trans (le_max_left _ _),
    hR₁.trans (le_max_left _ _),by positivity,fun g hdecay x hx => ?_⟩
  have hz (x : U) (hx : R₀ ≤ ‖(x : E)‖) :
      ‖metricCoefficientsOnOpen U g x - B‖ ≤ C * ‖(x : E)‖ ^ (-τ) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using hdecay 0 (by omega) x hx
  have hxR : R ≤ ‖(x : E)‖ := (le_max_left _ _).trans hx
  have hxS : S ≤ ‖(x : E)‖ := (le_max_right _ _).trans hx
  have hx₀ := hR.trans hxR
  have hx₁ := hR₁.trans hxR
  have hc : ‖metricCoefficientsOnOpen U g x‖ ≤ C + ‖B‖ := by
    calc
      _ = ‖(metricCoefficientsOnOpen U g x-B)+B‖ := by rw [sub_add_cancel]
      _ ≤ ‖metricCoefficientsOnOpen U g x-B‖ + ‖B‖ := norm_add_le _ _
      _ ≤ C * ‖(x : E)‖ ^ (-τ) + ‖B‖ := add_le_add (hz x hx₀) le_rfl
      _ ≤ C*1+‖B‖ := add_le_add (mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hx₁ (show -τ ≤ 0 by linarith)) hC) le_rfl
      _ = C+‖B‖ := by ring
  have hg (i j) : |metricCoefficientsOnOpen U g x (b i) (b j)| ≤ G := by
    calc
      _ ≤ ‖metricCoefficientsOnOpen U g x‖ * ‖b i‖ * ‖b j‖ :=
        (metricCoefficientsOnOpen U g x).le_opNorm₂ _ _
      _ ≤ (C+‖B‖)*B₀*B₀ := mul_le_mul
        (mul_le_mul hc (hb i) (norm_nonneg _) (add_nonneg hC (norm_nonneg _)))
        (hb j) (norm_nonneg _) (mul_nonneg (add_nonneg hC (norm_nonneg _)) hB₀)
      _ = G := by dsimp only [G]; ring
  have h := normSq_metricRm04At_le_of_coordinate_bounds U g x hA hG
    (mul_nonneg hQ (Real.rpow_nonneg (norm_nonneg _) _)) (hinv g hz x x hxS) hg
    (hRm g hdecay x x hxR)
  refine h.trans_eq ?_
  rw [mul_pow Q _,← Real.rpow_mul_natCast (norm_nonneg _)]
  have he : (-τ-2)*(2 : ℕ) = -2*τ-4 := by norm_num; ring
  rw [he]
  dsimp only [n]
  ring

/-- **Curvature of the flat cutoff on the transition annulus.** There are `R₁, D` such that
for every `R ≥ R₁`, on `‖x‖ ≥ R` (in particular on `R ≤ ‖x‖ ≤ 2R`),
`|Rm(g_R)|² ≤ D R^{-2τ-4}`, i.e. `|Rm(g_R)| = O(R^{-τ-2})` uniformly. -/
theorem exists_flatCutoffMetric_riemann_annulus_bound (U : TopologicalSpace.Opens E)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) {C τ Rd : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hRd : 0 < Rd)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, Rd ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, Rd ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧ ∀ R : ℝ, R₁ ≤ R → ∀ x : U, R ≤ ‖(x : E)‖ →
      normSq0S (flatCutoffMetric U g R) x 4 (metricRm04At (flatCutoffMetric U g R) x) ≤
        D * R ^ (-2 * τ - 4) := by
  obtain ⟨C', hC', hdec'⟩ := exists_flatCutoffMetric_coefficient_decay U g hC hRd hdecay
  obtain ⟨R₁, D, hR₁, hR₁1, hD, h⟩ :=
    exists_uniform_late_normSq_metricRm04At_decay U (C := C') (R₀ := Rd) hC' hτ
  refine ⟨R₁, D, hR₁, hR₁1, hD, fun R hR x hx => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (hR₁1.trans hR)
  refine (h (flatCutoffMetric U g R) (hdec' R hR0) x (hR.trans hx)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hR0 hx (by linarith)) hD


/-! ### Uniform curvature-energy tails and the vanishing annulus contribution -/

section Energy

open MeasureTheory DifferentialGeometry.Integral.Measure Metric
open scoped ENNReal

private local instance : MeasurableSpace Euclidean4 := borel Euclidean4
private local instance : BorelSpace Euclidean4 := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens Euclidean4) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens Euclidean4) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens Euclidean4) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ,Euclidean4) U.isOpen)

/-- Uniform late volume comparison: one late radius for all metrics with the same
zeroth-order decay data. -/
private theorem exists_uniform_late_volumeMeasure_comparison
    (U : TopologicalSpace.Opens Euclidean4) {C τ R₀ : ℝ} (hτ : 0 < τ) :
    ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ g : SmoothRiemannianMetric 𝓘(ℝ,Euclidean4) U,
      (∀ x : U, R₀ ≤ ‖(x : Euclidean4)‖ →
        ‖metricCoefficientsOnOpen U g x -
          (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)‖ ≤
          C * ‖(x : Euclidean4)‖ ^ (-τ)) →
      ∀ R : ℝ, R₁ ≤ R →
      (riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g).restrict
          {x : U | R < ‖(x : Euclidean4)‖} ≤
        ENNReal.ofReal (Real.sqrt (2 ^ Module.finrank ℝ Euclidean4)) •
          (riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U)
            ((euclideanMetric (E := Euclidean4)).restrictOpen U)).restrict
            {x : U | R < ‖(x : Euclidean4)‖} := by
  have hlim : Tendsto (fun R : ℝ => C*R^(-τ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hτ).const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  refine ⟨max R₀ R,le_max_left _ _,fun g hdecay S hS => ?_⟩
  apply volumeMeasure_restrict_le ((euclideanMetric (E := Euclidean4)).restrictOpen U) g
    (by norm_num : (0:ℝ)<2)
    ((isOpen_lt continuous_const continuous_subtype_val.norm).measurableSet)
  intro x hx
  change ∀ v : Euclidean4, g.inner x v v ≤
    2 * ((euclideanMetric (E := Euclidean4)).restrictOpen U).inner x v v
  intro v
  have hx' : max R₀ R ≤ ‖(x : Euclidean4)‖ := hS.trans (le_of_lt hx)
  have hsmall : ‖metricCoefficientsOnOpen U g x -
      (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)‖ ≤ 1/2 :=
    (hdecay x ((le_max_left _ _).trans hx')).trans (hR _ ((le_max_right _ _).trans hx')).le
  have h := (metric_inner_bounds_of_coefficient_norm_le_half U g x hsmall v).2
  have he : ((euclideanMetric (E := Euclidean4)).restrictOpen U).inner x v v = ‖v‖ ^ 2 := by
    change @inner ℝ Euclidean4 inferInstance v v = ‖v‖ ^ 2
    exact real_inner_self_eq_norm_sq v
  exact h.trans_eq (congrArg (fun t : ℝ => 2*t) he.symm)

/-- **Uniform quantitative curvature-energy tail.** For C² decay data `(C, τ, R₀)` there are
`R₁, D` with `∫_{r > R} |Rm(g)|² dV_g ≤ D R^{-2τ}` for every `R ≥ R₁` and *every* metric `g`
with that decay. -/
theorem exists_uniform_riemannNormSq_tail (U : TopologicalSpace.Opens Euclidean4)
    {C τ R₀ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) :
    ∃ R₁ D : ℝ, R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧ ∀ g : SmoothRiemannianMetric 𝓘(ℝ,Euclidean4) U,
      (∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : Euclidean4)‖ →
        ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
          (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
          C * ‖(x : Euclidean4)‖ ^ (-τ - (k : ℝ))) →
      ∀ R : ℝ, R₁ ≤ R →
      IntegrableOn (riemannNormSq g) {x : U | R < ‖(x : Euclidean4)‖}
        (riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g) ∧
      (∫ x : U in {x : U | R < ‖(x : Euclidean4)‖}, riemannNormSq g x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g) ≤ D * R ^ (-2*τ) := by
  obtain ⟨S,D,hS,hS₁,hD,hcurv⟩ :=
    exists_uniform_late_normSq_metricRm04At_decay U (C := C) (R₀ := R₀) hC hτ
  obtain ⟨T,_,hvol⟩ := exists_uniform_late_volumeMeasure_comparison U (C := C) (R₀ := R₀) hτ
  let B := 4 * (volume : Measure Euclidean4).real (ball 0 1) / (2*τ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨max S T,D*4*B,hS.trans (le_max_left _ _),hS₁.trans (le_max_left _ _),
    by positivity,fun g hdecay R hR => ?_⟩
  have hz (x : U) (hx : R₀ ≤ ‖(x : Euclidean4)‖) :
      ‖metricCoefficientsOnOpen U g x -
        (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)‖ ≤
        C * ‖(x : Euclidean4)‖ ^ (-τ) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using hdecay 0 (by omega) x hx
  have hRS : S ≤ R := (le_max_left _ _).trans hR
  have hRT : T ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (hS₁.trans hRS)
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g
  let ν := riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U)
    ((euclideanMetric (E := Euclidean4)).restrictOpen U)
  let s : Set U := {x : U | R < ‖(x : Euclidean4)‖}
  let p : U → ℝ := fun x => ‖(x : Euclidean4)‖ ^ (-(2*τ+4))
  have hα : (Module.finrank ℝ Euclidean4 : ℝ) < 2*τ+4 := by
    simp only [Euclidean4,finrank_euclideanSpace_fin]
    norm_num
    linarith
  have hdom : μ.restrict s ≤ (4:ℝ≥0∞) • ν.restrict s := by
    have hv := hvol g hz R hRT
    norm_num [Euclidean4,finrank_euclideanSpace_fin] at hv
    exact hv
  have hflat : Integrable p (ν.restrict s) := integrableOn_rpow_norm_flatOpen U hα hRpos
  have hscaled : Integrable p ((4:ℝ≥0∞) • ν.restrict s) := hflat.smul_measure (by norm_num)
  have hp : Integrable p (μ.restrict s) := hscaled.mono_measure hdom
  have hpn (x : U) : 0 ≤ p x := Real.rpow_nonneg (norm_nonneg _) _
  have hfn (x : U) : 0 ≤ riemannNormSq g x := normSq0S_nonneg g x 4 _
  have hf : AEStronglyMeasurable (riemannNormSq g) (μ.restrict s) :=
    (riemannNormSq_contMDiff g).continuous.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ.restrict s, ‖riemannNormSq g x‖ ≤ D*p x := by
    filter_upwards [self_mem_ae_restrict
      ((isOpen_lt continuous_const continuous_subtype_val.norm).measurableSet)] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hfn x)]
    have hh := hcurv g hdecay x (hRS.trans hx.le)
    have he : -2*τ-4 = -(2*τ+4) := by ring
    simpa only [riemannNormSq,p,he] using hh
  have hint : Integrable (riemannNormSq g) (μ.restrict s) :=
    (hp.const_mul D).mono' hf hbound
  refine ⟨hint,?_⟩
  have htail : (∫ x, p x ∂ν.restrict s) ≤ B*R^(-2*τ) := by
    have ht := integral_rpow_norm_flatOpen_le U hα hRpos
    have he : (4:ℝ)-(2*τ+4) = -2*τ := by ring
    have hd : (2*τ+4)-(4:ℝ) = 2*τ := by ring
    simpa only [Euclidean4,finrank_euclideanSpace_fin,Nat.cast_ofNat,he,hd,p,B,ν,s] using ht
  calc
    _ = ∫ x, ‖riemannNormSq g x‖ ∂μ.restrict s := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (Real.norm_of_nonneg (hfn x)).symm
    _ ≤ ∫ x, D*p x ∂μ.restrict s := integral_mono_ae hint.norm (hp.const_mul D) hbound
    _ = D * ∫ x, p x ∂μ.restrict s := integral_const_mul _ _
    _ ≤ D * ∫ x, p x ∂((4:ℝ≥0∞) • ν.restrict s) := mul_le_mul_of_nonneg_left
      (integral_mono_measure hdom (Eventually.of_forall hpn) hscaled) hD
    _ = D*(4*∫ x, p x ∂ν.restrict s) := by rw [integral_smul_measure]; norm_num
    _ ≤ D*(4*(B*R^(-2*τ))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htail (by norm_num)) hD
    _ = _ := by ring

/-- **Curvature energy of the flat cutoff beyond `R`.** For an end metric with C² decay,
there are `R₁, D` such that for every `R ≥ R₁` the cutoff metric `g_R` satisfies
`∫_{r > R} |Rm(g_R)|² dV_{g_R} ≤ D R^{-2τ}` (the region `r > R` contains the transition annulus,
and `g_R` is flat on `r ≥ 2R`). -/
theorem exists_flatCutoffMetric_riemannNormSq_tail (U : TopologicalSpace.Opens Euclidean4)
    (g : SmoothRiemannianMetric 𝓘(ℝ,Euclidean4) U) {C τ Rd : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hRd : 0 < Rd)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, Rd ≤ ‖(x : Euclidean4)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : Euclidean4)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, Rd ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧ ∀ R : ℝ, R₁ ≤ R →
      IntegrableOn (riemannNormSq (flatCutoffMetric U g R)) {x : U | R < ‖(x : Euclidean4)‖}
        (riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R)) ∧
      (∫ x : U in {x : U | R < ‖(x : Euclidean4)‖}, riemannNormSq (flatCutoffMetric U g R) x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R)) ≤
        D * R ^ (-2*τ) := by
  obtain ⟨C', hC', hdec'⟩ := exists_flatCutoffMetric_coefficient_decay U g hC hRd hdecay
  obtain ⟨R₁, D, hR₁, hR₁1, hD, h⟩ := exists_uniform_riemannNormSq_tail U (C := C') (R₀ := Rd) hC' hτ
  refine ⟨R₁, D, hR₁, hR₁1, hD, fun R hR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (hR₁1.trans hR)
  exact h (flatCutoffMetric U g R) (hdec' R hR0) R hR

/-- **The transition contributes nothing in the limit.** For any orientation `o`, the
signature density `L₁` of the flat cutoff `g_R` is integrable on `r > R` with
`∫_{r > R} |L₁(g_R)| dV_{g_R} ≤ D R^{-2τ}/(48π²)`, hence it tends to `0` as `R → ∞`. -/
theorem flatCutoffMetric_signatureDensity_tail (U : TopologicalSpace.Opens Euclidean4)
    (g : SmoothRiemannianMetric 𝓘(ℝ,Euclidean4) U)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) U 4) {C τ Rd : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hRd : 0 < Rd)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, Rd ≤ ‖(x : Euclidean4)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : Euclidean4)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, Rd ≤ R₁ ∧ 0 ≤ D ∧ (∀ R : ℝ, R₁ ≤ R →
      IntegrableOn (metricSignatureDensity4 (flatCutoffMetric U g R) o)
        {x : U | R < ‖(x : Euclidean4)‖}
        (riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R)) ∧
      (∫ x : U in {x : U | R < ‖(x : Euclidean4)‖},
          |metricSignatureDensity4 (flatCutoffMetric U g R) o x|
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R)) ≤
        D * R ^ (-2*τ) / (48 * Real.pi ^ 2)) ∧
      Tendsto (fun R => ∫ x : U in {x : U | R < ‖(x : Euclidean4)‖},
          |metricSignatureDensity4 (flatCutoffMetric U g R) o x|
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R))
        atTop (𝓝 0) := by
  obtain ⟨R₁, D, hR₁, _, hD, h⟩ := exists_flatCutoffMetric_riemannNormSq_tail U g hC hτ hRd hdecay
  have hbound : ∀ R : ℝ, R₁ ≤ R →
      IntegrableOn (metricSignatureDensity4 (flatCutoffMetric U g R) o)
        {x : U | R < ‖(x : Euclidean4)‖}
        (riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R)) ∧
      (∫ x : U in {x : U | R < ‖(x : Euclidean4)‖},
          |metricSignatureDensity4 (flatCutoffMetric U g R) o x|
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R)) ≤
        D * R ^ (-2*τ) / (48 * Real.pi ^ 2) := by
    intro R hR
    obtain ⟨hint, hle⟩ := h R hR
    have hsig := integrable_metricSignatureDensity4_of_riemannNormSq
      (flatCutoffMetric U g R) o hint
    refine ⟨hsig, ?_⟩
    have hπ : 0 < 48 * Real.pi ^ 2 := by positivity
    calc (∫ x : U in {x : U | R < ‖(x : Euclidean4)‖},
          |metricSignatureDensity4 (flatCutoffMetric U g R) o x|
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R))
        ≤ ∫ x : U in {x : U | R < ‖(x : Euclidean4)‖},
          (1 / (48 * Real.pi ^ 2)) * riemannNormSq (flatCutoffMetric U g R) x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R) :=
          integral_mono hsig.abs (hint.const_mul _)
            (fun x => abs_metricSignatureDensity4_le_riemannNormSq _ o x)
      _ = (1 / (48 * Real.pi ^ 2)) * ∫ x : U in {x : U | R < ‖(x : Euclidean4)‖},
          riemannNormSq (flatCutoffMetric U g R) x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) (flatCutoffMetric U g R) :=
          integral_const_mul _ _
      _ ≤ (1 / (48 * Real.pi ^ 2)) * (D * R ^ (-2*τ)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  refine ⟨R₁, D, hR₁, hD, hbound, ?_⟩
  have hlim : Tendsto (fun R : ℝ => D * R ^ (-2*τ) / (48 * Real.pi ^ 2)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2*τ)).const_mul D).div_const
      (48 * Real.pi ^ 2)
    simpa [neg_mul] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun R => integral_nonneg fun x => abs_nonneg _
  · filter_upwards [eventually_ge_atTop R₁] with R hR using (hbound R hR).2

end Energy


/-! ### The actual ALE end: the hypothesis block of `chernGaussBonnet_ale_finite_ends` -/

section ALEEnd

open MeasureTheory DifferentialGeometry.Integral.Measure Metric

private local instance : MeasurableSpace Euclidean4 := borel Euclidean4
private local instance : BorelSpace Euclidean4 := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens Euclidean4) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens Euclidean4) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens Euclidean4) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ,Euclidean4) U.isOpen)

variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : Euclidean4) 1, ρ a (x : Euclidean4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type*} [TopologicalSpace M] [ChartedSpace Euclidean4 M] [IsManifold (𝓡 4) ∞ M]

local notation "Ext0" => (TopologicalSpace.Opens.mk (Set.preimage (norm : Euclidean4 → ℝ) (Ioi R₀))
  (isOpen_Ioi.preimage continuous_norm))

/-- **Flat cutoff of an actual ALE end.** For the lifted end metric of an orthogonal quotient
end (exactly as in the hypotheses of `chernGaussBonnet_ale_finite_ends`) with C² decay of order
`τ > 0`, the flat cutoffs `g_R` (equal to the lifted `g` on `r ≤ R`, Euclidean on `r ≥ 2R`)
have `∫_{r > R} |L₁(g_R)| dV_{g_R} ≤ D R^{-2τ}/(48π²)` for all `R ≥ R₁`, tending to `0`. -/
theorem ale_end_flatCutoff_signatureDensity_tail (g : SmoothRiemannianMetric (𝓡 4) M)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
      ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) Ext0 4)
    {C τ Rdecay : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext0, Rdecay ≤ ‖(x : Euclidean4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen _ (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource) y -
          (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : Euclidean4)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, 0 ≤ D ∧ (∀ R : ℝ, R₁ ≤ R →
      (∫ x : Ext0 in {x : Ext0 | R < ‖(x : Euclidean4)‖},
          |metricSignatureDensity4 (flatCutoffMetric _
            (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource) R) o x|
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := Ext0) (flatCutoffMetric _
            (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource) R)) ≤
        D * R ^ (-2*τ) / (48 * Real.pi ^ 2)) ∧
      Tendsto (fun R => ∫ x : Ext0 in {x : Ext0 | R < ‖(x : Euclidean4)‖},
          |metricSignatureDensity4 (flatCutoffMetric _
            (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource) R) o x|
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := Ext0) (flatCutoffMetric _
            (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource) R))
        atTop (𝓝 0) := by
  obtain ⟨R₁, D, _, hD, hb, hlim⟩ := flatCutoffMetric_signatureDensity_tail _
    (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource) o hC hτ
    (Rd := max Rdecay 1) (by positivity)
    (fun k hk x hx => hdecay k hk x ((le_max_left _ _).trans hx))
  exact ⟨R₁, D, hD, fun R hR => (hb R hR).2, hlim⟩

end ALEEnd

end IndexTheory
