/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
import RicciFlow.Analysis.Calculus.ConvexLogCutoff

/-! # Logarithmic cutoff energy on proper slabs -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection


/-- The exceptional logarithm on the regular manifold, with proper-slab data. -/
def exceptionalSlabBounds {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (a T : ℝ) (L : C^∞⟮I, M; ℝ⟯) : Prop :=
  (∀ x, 1 ≤ L x) ∧ (∀ z : ℝ, IsCompact {x | L x ≤ z}) ∧
    slabAction S a T (fun t => normGradSqFun (S.family.metric t) L) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r ∈ Icc 0 T, ∀ x,
      normGradSqFun (S.family.metric (a + r)) L x ≤ C * Real.exp (C * L x)

/-- Produce the first-order cutoff limit needed for the full Hessian action. -/
def nativeExceptionalCutoffContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ a T : ℝ, (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
    ∀ (L : C^∞⟮I, M; ℝ⟯), exceptionalSlabBounds S a T L →
    ∀ (Q : ℝ → C^∞⟮I, M; ℝ⟯), (∀ t x, 0 ≤ Q t x) →
    ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    slabAction S a T (fun t x => Q t x) →
    slabLogCutoffs S a T Q

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.ConvexLogCutoff

private lemma split_log {q N m C : ℝ} (hq : 0 ≤ q) (hn : 1 ≤ N)
    (hm : 1 ≤ m) (hc : 1 ≤ C) :
    (1 + Real.log (1 + q / N)) ^ 2 ≤
      2 * (1 + C) ^ 2 * m ^ 2 + 4 * (q / Real.exp (C * m)) := by
  let z := q / Real.exp (C * m)
  have hz : 0 ≤ z := div_nonneg hq (Real.exp_pos _).le
  have ht : 1 ≤ Real.exp (C * m) :=
    Real.one_le_exp (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hm))
  have hx : 1 ≤ 1 + q / N := le_add_of_nonneg_right (div_nonneg hq (zero_le_one.trans hn))
  have hy : 1 ≤ 1 + z := le_add_of_nonneg_right hz
  have he : 1 + q / N ≤ Real.exp (C * m) * (1 + z) := by
    dsimp only [z]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (Real.exp_pos _).ne']
    exact add_le_add ht (div_le_self hq hn)
  have h := Real.log_le_log (zero_lt_one.trans_le hx) he
  rw [Real.log_mul (Real.exp_pos _).ne' (zero_lt_one.trans_le hy).ne', Real.log_exp] at h
  have hb := Real.quadratic_le_exp_of_nonneg (Real.log_nonneg hy)
  rw [Real.exp_log (zero_lt_one.trans_le hy)] at hb
  have hu : 1 + Real.log (1 + q / N) ≤ (1 + C) * m + Real.log (1 + z) := by
    linarith only [hm, h]
  have hh := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hx)) hu 2
  change _ ≤ _ + 4 * z
  linarith only [hh, hb, Real.log_nonneg hy, sq_nonneg ((1 + C) * m - Real.log (1 + z))]

private lemma weight_bound {q N m C d L b : ℝ} (hq : 0 ≤ q) (hn : 1 ≤ N)
    (hm : 1 ≤ m) (hc : 1 ≤ C) (hd : 0 ≤ d) (hl : L ≤ m)
    (hb : b ∈ Icc (0 : ℝ) (1 / m)) (he : d ≤ C * Real.exp (C * L)) :
    (1 + Real.log (1 + q / N)) ^ 2 * (b ^ 2 * d) ≤ 2 * (1 + C) ^ 2 * d + 4 * C * q := by
  have hp := zero_lt_one.trans_le hm
  have hh : d ≤ C * Real.exp (C * m) := he.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (zero_le_one.trans hc)))
      (zero_le_one.trans hc))
  have h₁ : b ^ 2 * d ≤ d := mul_le_of_le_one_left hd
    (pow_le_one₀ hb.1 (hb.2.trans (one_div_le_one_div_of_le one_pos hm |>.trans_eq one_div_one)))
  have h₂ : m ^ 2 * b ^ 2 ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hp.le hb.1) ((le_div_iff₀' hp).mp hb.2)
  have h₃ : q / Real.exp (C * m) * (b ^ 2 * d) ≤ q * C := by
    apply (mul_le_mul_of_nonneg_left (h₁.trans hh)
      (div_nonneg hq (Real.exp_pos _).le)).trans_eq
    field_simp
  have h₄ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg (1 + C)) hd)
  have h₅ := mul_le_mul_of_nonneg_right (split_log hq hn hm hc) (mul_nonneg (sq_nonneg b) hd)
  linarith only [h₃, h₄, h₅]

private def logCut (L : C^∞⟮I, M; ℝ⟯) (j : ℕ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => cutoff j (-L x), (cutoff_spec j).1.contMDiff.comp L.contMDiff.neg⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma logCut_support (L : C^∞⟮I, M; ℝ⟯)
    (hk : ∀ z, IsCompact {x | L x ≤ z}) (j : ℕ) : HasCompactSupport (logCut L j) := by
  apply HasCompactSupport.of_support_subset_isCompact (hk (j + 1))
  intro x hx
  by_contra h
  have hlt : (j : ℝ) + 1 < L x := lt_of_not_ge h
  exact hx ((cutoff_spec j).2.1 _ (neg_le_neg hlt.le))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma logCut_rate (g : SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) (j : ℕ) (x : M) :
    normGradSqFun g (logCut L j) x =
      deriv (cutoff j) (-L x) ^ 2 * normGradSqFun g L x := by
  have h := L.contMDiff.mdifferentiable (by simp) x
  have hn : gradFun g (fun y => -L y) x = (-1 : ℝ) • gradFun g L x := by
    rw [← Geometry.Operator.gradFun_const_smul g (-1) h]
    congr 1
    funext y
    simp
  have hd : gradFun g (logCut L j) x =
      deriv (cutoff j) (-L x) • gradFun g (fun y => -L y) x :=
    gradFun_comp g ((cutoff_spec j).1.differentiable (by simp) _) h.neg
  rw [normGradSqFun_def, hd, hn, normGradSqFun_def]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma cut_weight {q N C : ℝ} (hq : 0 ≤ q) (hn : 1 ≤ N) (hc : 1 ≤ C)
    (g : SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯) (x : M)
    (he : normGradSqFun g L x ≤ C * Real.exp (C * L x)) (j : ℕ) :
    (1 + Real.log (1 + q / N)) ^ 2 * normGradSqFun g (logCut L j) x ≤
      2 * (1 + C) ^ 2 * normGradSqFun g L x + 4 * C * q := by
  have hd : 0 ≤ normGradSqFun g L x := metric_inner_self_nonneg g x _
  rw [logCut_rate]
  by_cases h : L x ≤ j + 1
  · exact weight_bound hq hn (le_add_of_nonneg_left (Nat.cast_nonneg j)) hc hd h
      ((cutoff_spec j).2.2.2.2.1 _) he
  have hl : (j : ℝ) + 1 < L x := lt_of_not_ge h
  rw [(cutoff_spec j).2.2.2.1, Real.smoothTransition.zero_of_nonpos (by linarith only [hl])]
  rw [zero_div, zero_pow (by decide), zero_mul, mul_zero]
  have := zero_le_one.trans hc
  positivity

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma cut_limit (g : SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯) (x : M) :
    Tendsto (fun j => normGradSqFun g (logCut L j) x) atTop (𝓝 0) := by
  have h : Tendsto (fun j => deriv (cutoff j) (-L x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun j => ((cutoff_spec j).2.2.2.2.1 _).1)
      (fun j => ((cutoff_spec j).2.2.2.2.1 _).2)
  simp only [logCut_rate]
  simpa using (h.pow 2).mul_const (normGradSqFun g L x)

private lemma twice_dominated {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (μ : Y → Measure X) (Z : ℕ → Y → X → ℝ) (F : Y → X → ℝ)
    (hi : ∀ j, Integrable (fun y => ∫ x, Z j y x ∂μ y) ν)
    (hf : Integrable (fun y => ∫ x, F y x ∂μ y) ν)
    (hs : ∀ᵐ y ∂ν, Integrable (F y) (μ y) ∧
      (∀ j, Integrable (Z j y) (μ y)) ∧
      (∀ j x, ‖Z j y x‖ ≤ F y x) ∧ (∀ x, Tendsto (fun j => Z j y x) atTop (𝓝 0))) :
    Tendsto (fun j => ∫ y, ∫ x, Z j y x ∂μ y ∂ν) atTop (𝓝 0) := by
  have he : (∫ _ : Y, (0 : ℝ) ∂ν) = 0 := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun y => ∫ x, F y x ∂μ y)
    (fun j => (hi j).aestronglyMeasurable) hf ?_ ?_
  · intro j
    filter_upwards [hs] with y h
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (h.2.1 j).norm h.1 (h.2.2.1 j))
  filter_upwards [hs] with y h
  have he' : (∫ _ : X, (0 : ℝ) ∂μ y) = 0 := by simp
  rw [← he']
  exact tendsto_integral_of_dominated_convergence (F y)
    (fun j => (h.2.1 j).aestronglyMeasurable) h.1
      (fun j => Eventually.of_forall (h.2.2.1 j)) (Eventually.of_forall h.2.2.2)

private def logWeight (g : SmoothRiemannianMetric I M)
    (N : ℝ) (Q χ : C^∞⟮I, M; ℝ⟯) (x : M) :=
  (1 + Real.log (1 + Q x / N)) ^ 2 * normGradSqFun g χ x

omit [I.Boundaryless] in
private lemma logWeight_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a T N : ℝ} (hreg : ∀ r ∈ Icc 0 T, a + r ∈ D.regular) (hn : 1 ≤ N)
    (Q : ℝ → C^∞⟮I, M; ℝ⟯) (hq : ∀ t x, 0 ≤ Q t x)
    (hu : ContinuousOn (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    slabAction S a T (fun t => logWeight (S.family.metric t) N (Q t) χ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f := fun t => logWeight (S.family.metric t) N (Q t) χ
  have hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => χ p.2) (D.regular ×ˢ (univ : Set M)) :=
    (χ.contMDiff.comp contMDiff_snd).contMDiffOn
  have hd := gradSq_joint S.family.metric D.regular_isOpen
    (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) Subset.rfl α i j) (fun _ x => χ x) hχ
  have hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (D.regular ×ˢ (univ : Set M)) := by
    have hy : ContinuousOn (fun p : ℝ × M => 1 + Q p.1 p.2 / N)
        (D.regular ×ˢ (univ : Set M)) := continuousOn_const.add (hu.div_const N)
    have hl := hy.log fun p _ => (add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (hq p.1 p.2) (zero_le_one.trans hn))).ne'
    exact ((continuousOn_const.add hl).pow 2).mul hd.continuousOn
  have hz (t : ℝ) (x : M) (hx : x ∉ tsupport χ) : f t x = 0 := by
    have h : gradFun (S.family.metric t) χ x = 0 :=
      Classical.byContradiction fun hne =>
        hx (support_gradFun_subset (S.family.metric t) χ hne)
    dsimp only [f, logWeight]
    rw [normGradSqFun_def, h, map_zero]
    simp
  have he := continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
    (fun α i j => (hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) Subset.rfl α i j).continuousOn) f hf (K := tsupport χ) hs
    (fun t _ => hz t)
  refine ⟨?_, (he.comp (continuous_const.add continuous_id).continuousOn hreg).integrableOn_Icc⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
    with r h
  have hc : Continuous (f (a + r)) := by
    have hv := hf.comp (s := univ) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hreg r h, mem_univ _⟩)
    exact continuousOn_univ.mp hv
  refine Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure _ hc ?_
  apply HasCompactSupport.of_support_subset_isCompact (hs : IsCompact (tsupport χ))
  exact fun x hx => Classical.byContradiction fun hn' => hx (hz _ x hn')

omit [I.Boundaryless] in
private lemma majorant_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {a T : ℝ} (F G : ℝ → M → ℝ)
    (hf : slabAction S a T F) (hg : slabAction S a T G) (c d : ℝ) :
    slabAction S a T (fun t x => c * F t x + d * G t x) := by
  constructor
  · filter_upwards [hf.1, hg.1] with r h k
    exact (h.const_mul c).add (k.const_mul d)
  refine ((hf.2.const_mul c).add (hg.2.const_mul d)).congr ?_
  filter_upwards [hf.1, hg.1] with r h k
  rw [integral_add (h.const_mul c) (k.const_mul d), integral_const_mul, integral_const_mul]
  rfl

omit [I.Boundaryless] in
/-- The scalar gradient needs no pointwise growth estimate at the deleted set. -/
theorem native_exceptional_cutoff {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeExceptionalCutoffContract S := by
  intro hS a T hreg L hL Q hq hu hi
  obtain ⟨hl, hk, hli, C, hc, he⟩ := hL
  unfold slabLogCutoffs
  intro μ N hn
  let χ := logCut L
  have hs := logCut_support L hk
  refine ⟨χ, hs, fun j x => (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr
    (zero_le_one.trans (hl x))), fun x => tendsto_cutoff (-L x), ?_⟩
  let g := S.family.metric
  let Z := fun j t => logWeight (g t) N (Q t) (χ j)
  have hz : ∀ j, slabAction S a T (Z j) :=
    fun j => logWeight_action S hS hreg hn Q hq hu (χ j) (hs j)
  let F := fun t x => 2 * (1 + C) ^ 2 * normGradSqFun (g t) L x + 4 * C * Q t x
  have hf : slabAction S a T F :=
    majorant_action S _ _ hli hi (2 * (1 + C) ^ 2) (4 * C)
  refine ⟨hz, twice_dominated (timeMeasure T) μ (fun j r => Z j (a + r))
    (fun r => F (a + r)) (fun j => (hz j).2) hf.2 ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T)),
    hf.1, ae_all_iff.mpr (fun j => (hz j).1)] with r hr h hz'
  refine ⟨h, hz', ?_, ?_⟩
  · intro j x
    have hp : 0 ≤ Z j (a + r) x :=
      mul_nonneg (sq_nonneg _) (metric_inner_self_nonneg (g (a + r)) x _)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact cut_weight (hq _ _) hn hc _ L x (he r hr x) j
  intro x
  have hlim := (cut_limit (g (a + r)) L x).const_mul
    ((1 + Real.log (1 + Q (a + r) x / N)) ^ 2)
  rw [mul_zero] at hlim
  exact hlim

end DifferentialGeometry.PDE.RicciFlow
end
