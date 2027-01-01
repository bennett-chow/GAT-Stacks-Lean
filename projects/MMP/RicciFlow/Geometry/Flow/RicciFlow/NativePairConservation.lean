/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMovingDifferential

/-! # Removal of compact errors in the physical exact pairing -/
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

/-- Negative Laplacian part of the exceptional logarithm controlled in moving volume.
The logarithm used inside the increasing convex profile is −L. -/
def slabLogLaplacian {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (a b : ℝ) : Prop :=
  ∃ (L : C^∞⟮I, M; ℝ⟯) (K : ℝ), (∀ x, 1 ≤ L x) ∧ (∀ z : ℝ, IsCompact {x | L x ≤ z}) ∧
    ∀ r ∈ Icc 0 b,
      let g := S.family.metric (a + r)
      let μ := riemannianVolumeMeasure I M g
      ∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
        ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x

/-- Conserved integral from the two-error balance on the noncompact carrier. -/
def nativePairConservationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (u : ℝ → C^∞⟮I, M; ℝ⟯) (Y : ℝ → ∀ x : M, TangentSpace I x),
    ∀ a b C : ℝ, 0 < b → 0 ≤ C → slabLogLaplacian S a b →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let B := fun t y => gradFun (g t) (u t) y
    let P : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) (u t) x (Y t x)
    (∀ r ∈ Icc 0 b, IsFiniteMeasure (μ (a + r))) →
    (∀ r ∈ Icc 0 b, ∀ x, normGradSqFun (g (a + r)) (u (a + r)) x ≤ C) →
    (∀ r ∈ Icc 0 b, ∀ x, (g (a + r)).inner x (Y (a + r) x) (Y (a + r) x) ≤ C) →
    slabAction S a b (fun t => frobeniusSqGradVector (g t) (B t)) →
    Continuous (P a) → Continuous (P (a + b)) →
    (∀ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport χ →
      let R := fun t x => ΔG (g t) χ x * P t x + 2 * (g t).inner x
        ((LeviCivita (g t)).toFun (B t) x (gradFun (g t) χ x)) (Y t x)
      let F := fun t => ∫ x, χ x * P t x ∂μ t
      let A := fun r => ∫ x, R (a + r) x ∂μ (a + r)
      (∀ r ∈ Icc 0 b, Integrable (R (a + r)) (μ (a + r))) ∧
      Integrable A (timeMeasure b) ∧ (∫ r, A r ∂timeMeasure b) = F a - F (a + b)) →
    Integrable (P a) (μ a) ∧ Integrable (P (a + b)) (μ (a + b)) ∧
      (∫ x, P a x ∂μ a) = ∫ x, P (a + b) x ∂μ (a + b)

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.ConvexLogCutoff
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff

omit [SigmaCompactSpace M] in
private lemma log_lower (g : SmoothRiemannianMetric I M)
    (L : C^∞⟮I, M; ℝ⟯) (j : ℕ) (x : M) {f : ℝ} (hf : 0 ≤ f)
    (hd : -f ≤ ΔG g (-L) x) :
    -(1 / ((j : ℝ) + 1)) * f ≤ ΔG g (logCut L j) x := by
  have hφ := (cutoff_spec j).1
  have hφ' : ContDiff ℝ 1 (deriv (cutoff j)) :=
    (hφ.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).deriv' (n := 1)
  let Z := -L
  have hs := laplacian_comp (LeviCivita g) g (φ := cutoff j) (f := Z) (x := x)
    (hφ.differentiable (by simp)) (hφ'.differentiable_one (Z x))
    (Z.contMDiff.mdifferentiable (by simp))
    ((gradientFun_smooth g Z.contMDiff).mdifferentiable (by simp) x)
  change laplacian (LeviCivita g) g (logCut L j) x = _ at hs
  rw [laplacian_levi_eq g (logCut L j).contMDiff, laplacian_levi_eq g Z.contMDiff] at hs
  change ΔG g (logCut L j) x = deriv (cutoff j) (Z x) * ΔG g Z x +
    deriv (deriv (cutoff j)) (Z x) * normGradSqFun g Z x at hs
  rw [hs]
  have hb := (cutoff_spec j).2.2.2.2.1 (Z x)
  apply le_add_of_le_of_nonneg _
    (mul_nonneg ((cutoff_spec j).2.2.2.2.2 _) (normGradSqFun_nonneg g Z x))
  have he := mul_le_mul_of_nonneg_left hd hb.1
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hb.2 hf]) he

private lemma lap_cost (g : SmoothRiemannianMetric I M) (L : C^∞⟮I, M; ℝ⟯)
    (j : ℕ) (hs : HasCompactSupport (logCut L j)) (K : ℝ) :
    let μ := riemannianVolumeMeasure I M g
    (∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
      ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x) →
    let χ := logCut L j
    Integrable (fun x => |ΔG g χ x|) μ ∧
    (∫ x, |ΔG g χ x| ∂μ) ≤ (2 * K) / ((j : ℝ) + 1) := by
  rintro μ ⟨f, hi, hk, hf⟩ χ
  have hg := hasCompactSupport_grad_g g χ hs
  have hz : (∫ x, ΔG g χ x ∂μ) = 0 :=
    integral_divergence_eq_zero_of_hasCompactSupport g (gradG g χ) hg
  have hl : Integrable (ΔG g χ) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (Δ_g_contMDiff g χ).continuous (hasCompactSupport_divergence_g g hg)
  let m := 1 / ((j : ℝ) + 1)
  have hm : 0 ≤ m := by unfold m; positivity
  refine ⟨hl.abs, ?_⟩
  have h := integral_mono hl.abs (hl.add (hi.const_mul (2 * m))) (fun x => by
    have h₁ := log_lower g L j x (hf x).1 (hf x).2
    change |ΔG g χ x| ≤ ΔG g χ x + 2 * m * f x
    apply abs_le.mpr
    change -m * f x ≤ ΔG g χ x at h₁
    constructor <;> linarith only [h₁, mul_nonneg hm (hf x).1])
  rw [integral_add' hl (hi.const_mul _), integral_const_mul, hz, zero_add] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2 * m)).trans_eq ?_)
  unfold m
  ring

private lemma gradient_cost (g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : HasCompactSupport χ) (hb : ∀ x, χ x ∈ Icc 0 1) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => |ΔG g χ x|) μ →
    Integrable (normGradSqFun g χ) μ ∧
    (∫ x, normGradSqFun g χ x ∂μ) ≤ ∫ x, |ΔG g χ x| ∂μ := by
  intro μ hi
  obtain ⟨hp, hr, he⟩ := compact_scalar_green g (gradG g χ) χ hs
  change (∫ x, normGradSqFun g χ x ∂μ) = -(∫ x, χ x * ΔG g χ x ∂μ) at he
  refine ⟨hp, ?_⟩
  rw [he, ← integral_neg]
  apply integral_mono hr.neg hi
  intro x
  change -(χ x * ΔG g χ x) ≤ |ΔG g χ x|
  apply (neg_le_abs _).trans
  rw [abs_mul, abs_of_nonneg (hb x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb x).2

private lemma flux_young {ε z H C q : ℝ} (he : 0 < ε) (hh : 0 ≤ H)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hz : z ^ 2 ≤ q * (C * H)) :
    |2 * z| ≤ C / ε * q + ε * H := by
  have h : (C / ε * q) * (ε * H) = q * (C * H) := by field_simp
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ C / ε * q + ε * H)).mp
  rw [sq_abs]
  linarith only [hz, h, sq_nonneg (C / ε * q - ε * H)]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma hessian_dual (g : SmoothRiemannianMetric I M)
    (V : ∀ x : M, TangentSpace I x) (x : M) (v w : TangentSpace I x) {C : ℝ}
    (hw : g.inner x w w ≤ C) :
    g.inner x ((LeviCivita g).toFun V x v) w ^ 2 ≤
      g.inner x v v * (C * frobeniusSqGradVector g V x) := by
  by_cases he : Module.finrank ℝ E = 0
  · have : Subsingleton (TangentSpace I x) :=
      show Subsingleton E from Module.finrank_zero_iff.mp he
    rw [Subsingleton.elim v 0]
    simp
  have : NeZero (Module.finrank ℝ E) := ⟨he⟩
  let D := (LeviCivita g).toFun V x
  let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  let a := (g.inner x w).toLinearMap.comp D.toLinearMap
  let z := metricSharp g x a
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x) :=
    Fintype.card_fin _
  have hn : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 :=
    smoothOrthoFrame_orthonormal_at_center g x
  have hz (u : TangentSpace I x) : g.inner x u z = g.inner x w (D u) :=
    inner_metricSharp_right g x a u
  have h : g.inner x z z ≤ C * frobeniusSqGradVector g V x := by
    rw [Geometry.Riemannian.inner_self_eq_sum_sq g x hc e hn,
      frobeniusSqGradVector, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hz]
    exact (g.metric_inner_cauchy_schwarz_sq x w (D (e i))).trans
      (mul_le_mul_of_nonneg_right hw (metric_inner_self_nonneg g x _))
  have h' := (g.metric_inner_cauchy_schwarz_sq x v z).trans
    (mul_le_mul_of_nonneg_left h (metric_inner_self_nonneg g x v))
  rw [hz, g.symm x w (D v)] at h'
  exact h'

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma pair_abs (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯)
    (x : M) (w : TangentSpace I x) {C : ℝ} (hc : 0 ≤ C)
    (hu : normGradSqFun g u x ≤ C) (hw : g.inner x w w ≤ C) :
    let p : ℝ := mfderiv I 𝓘(ℝ) u x w
    |p| ≤ C := by
  intro p
  rw [show p = g.inner x (gradFun g u x) w from (inner_gradFun g u x w).symm]
  apply (sq_le_sq₀ (abs_nonneg _) hc).mp
  rw [sq_abs, sq C]
  exact (g.metric_inner_cauchy_schwarz_sq x _ w).trans
    (mul_le_mul hu hw (metric_inner_self_nonneg g x w) hc)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma flux_abs (g : SmoothRiemannianMetric I M) (u χ : C^∞⟮I, M; ℝ⟯)
    (x : M) (w : TangentSpace I x) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (hu : normGradSqFun g u x ≤ C) (hw : g.inner x w w ≤ C) :
    let V := fun y => gradFun g u y
    let p : ℝ := mfderiv I 𝓘(ℝ) u x w
    |ΔG g χ x * p + 2 * g.inner x
      ((LeviCivita g).toFun V x (gradFun g χ x)) w| ≤
      C * |ΔG g χ x| + C / ε * normGradSqFun g χ x + ε * frobeniusSqGradVector g V x := by
  intro V p
  rw [add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (pair_abs g u x w hc hu hw) (abs_nonneg _)
  · have h : 0 ≤ frobeniusSqGradVector g V x :=
      Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg g x _
    exact flux_young he h hc (normGradSqFun_nonneg g χ x)
      (hessian_dual g V x (gradFun g χ x) w hw)

private lemma flux_slice (g : SmoothRiemannianMetric I M) (u L : C^∞⟮I, M; ℝ⟯)
    (Y : ∀ x : M, TangentSpace I x)
    (j : ℕ) (hs : HasCompactSupport (logCut L j)) (hb : ∀ x, logCut L j x ∈ Icc 0 1)
    {C ε K : ℝ} (hc : 0 ≤ C) (he : 0 < ε)
    (hu : ∀ x, normGradSqFun g u x ≤ C) (hw : ∀ x, g.inner x (Y x) (Y x) ≤ C) :
    let μ := riemannianVolumeMeasure I M g
    let χ := logCut L j
    let V := fun y => gradFun g u y
    let P : M → ℝ := fun x => mfderiv I 𝓘(ℝ) u x (Y x)
    let H := frobeniusSqGradVector g V
    let R := fun x => ΔG g χ x * P x +
      2 * g.inner x ((LeviCivita g).toFun V x (gradFun g χ x)) (Y x)
    (∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
      ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x) →
    Integrable H μ → Integrable R μ →
    |∫ x, R x ∂μ| ≤ (C + C / ε) * (2 * K / ((j : ℝ) + 1)) + ε * ∫ x, H x ∂μ := by
  intro μ χ V P H R hK hh hr
  obtain ⟨hi, h₁⟩ := lap_cost g L j hs K hK
  obtain ⟨hg, h₂⟩ := gradient_cost g χ hs hb hi
  have h := integral_mono hr.abs
    (((hi.const_mul C).add (hg.const_mul (C / ε))).add (hh.const_mul ε))
      (fun x => flux_abs g u χ x (Y x) hc he (hu x) (hw x))
  rw [integral_add' ((hi.const_mul C).add (hg.const_mul _)) (hh.const_mul _),
    integral_add' (hi.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  rw [add_mul]
  exact abs_integral_le_integral_abs.trans (h.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h₁ hc)
      (mul_le_mul_of_nonneg_left (h₂.trans h₁) (div_nonneg hc he.le))) le_rfl))

private lemma flux_time {b d ε : ℝ} (hb : 0 < b)
    {A H : ℝ → ℝ} (ha : Integrable A (timeMeasure b)) (hh : Integrable H (timeMeasure b))
    (h : ∀ᵐ r ∂timeMeasure b, |A r| ≤ d + ε * H r) :
    |∫ r, A r ∂timeMeasure b| ≤ b * d + ε * ∫ r, H r ∂timeMeasure b := by
  have he := integral_mono_ae ha.abs ((integrable_const d).add (hh.const_mul ε)) h
  rw [integral_add' (integrable_const d) (hh.const_mul _), integral_const,
    timeMeasure_real_univ hb.le, smul_eq_mul, integral_const_mul] at he
  exact abs_integral_le_integral_abs.trans he

private lemma remove_errors {F G : ℕ → ℝ} {u v : ℝ} (b C K H : ℝ)
    (hf : Tendsto F atTop (𝓝 u)) (hg : Tendsto G atTop (𝓝 v))
    (h : ∀ ε : ℝ, 0 < ε → ∀ j : ℕ,
      |F j - G j| ≤ b * ((C + C / ε) * (2 * K / ((j : ℝ) + 1))) + ε * H) :
    u = v := by
  have hlim : Tendsto (fun j : ℕ => 2 * K / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hε (ε : ℝ) (he : 0 < ε) : |u - v| ≤ ε * H := by
    have hl := ((hlim.const_mul (C + C / ε)).const_mul b).add_const (ε * H)
    simpa only [mul_zero, zero_add] using
      le_of_tendsto_of_tendsto' (hf.sub hg).abs hl (h ε he)
  have ht : Tendsto (fun ε : ℝ => ε * H) (𝓝[>] 0) (𝓝 (0 * H)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const H
  have hz := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε h' => hε ε h')
  rw [zero_mul] at hz
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] in
private lemma cut_limit (μ : Measure M) [IsFiniteMeasure μ]
    (P : M → ℝ) (hp : Continuous P) (C : ℝ) (hb : ∀ x, |P x| ≤ C)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯) (hχ : ∀ j x, χ j x ∈ Icc 0 1)
    (ht : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) :
    Integrable P μ ∧
    Tendsto (fun j => ∫ x, χ j x * P x ∂μ) atTop (𝓝 (∫ x, P x ∂μ)) := by
  refine ⟨(integrable_const C).mono' hp.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x), ?_⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun j => ((χ j).contMDiff.continuous.mul hp).aestronglyMeasurable)
    (integrable_const C) (fun j => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ j x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ j x).2).trans (hb x)
  · simpa only [one_mul] using (ht x).mul_const (P x)

/-- Exhaust each end clock separately, using the same cutoff and the same scalar solution. -/
theorem native_pair_conservation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativePairConservationContract S := by
  intro u Y a b C hb hc hl g μ B P hv hu hw hh ha hd hbal
  obtain ⟨L, K, hL, hk, hf⟩ := hl
  let χ := logCut L
  have hs := logCut_support L hk
  have hχ (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have ht (x : M) : Tendsto (fun j => χ j x) atTop (𝓝 1) := tendsto_cutoff (-L x)
  have hp (r : ℝ) (hr : r ∈ Icc 0 b) (x : M) : |P (a + r) x| ≤ C :=
    pair_abs _ _ x _ hc (hu r hr x) (hw r hr x)
  have hp₀ : ∀ x, |P a x| ≤ C := by simpa only [add_zero] using hp 0 ⟨le_rfl, hb.le⟩
  have : IsFiniteMeasure (μ a) := by simpa only [add_zero] using hv 0 ⟨le_rfl, hb.le⟩
  have : IsFiniteMeasure (μ (a + b)) := hv b ⟨hb.le, le_rfl⟩
  obtain ⟨hi, h₁⟩ := cut_limit (μ a) (P a) ha C hp₀ χ hχ ht
  obtain ⟨hj, h₂⟩ := cut_limit (μ (a + b)) (P (a + b)) hd C (hp b ⟨hb.le, le_rfl⟩) χ hχ ht
  let H := fun r => ∫ x, frobeniusSqGradVector (g (a + r)) (B (a + r)) x ∂μ (a + r)
  refine ⟨hi, hj, remove_errors b C K (∫ r, H r ∂timeMeasure b) h₁ h₂ ?_⟩
  intro ε he j
  obtain ⟨hr, hA, heq⟩ := hbal (χ j) (hs j)
  rw [← heq]
  refine flux_time (H := H) hb hA hh.2 ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := b)), hh.1]
    with r hm hhi
  exact flux_slice (g (a + r)) (u (a + r)) L (Y (a + r)) j (hs j) (hχ j) hc he
    (hu r hm) (hw r hm) (hf r hm) hhi (hr r hm)

end DifferentialGeometry.PDE.RicciFlow
end
