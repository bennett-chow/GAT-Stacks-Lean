/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import RicciFlow.CheegerJiangNaber.Splitting.GramVariance
import RicciFlow.CheegerNaber2015.AlmostSplitting.OperatorEstimate
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! Genuine splitting from mean-normalized harmonic coordinates.
The tolerance is chosen before the manifold, metric, radius, and map, with
explicit dependence on the fixed ambient model, rank, coarse gradient bound,
and desired error. Exact averaged Gram normalization is on B(2R), Hessian
energy and coarse gradients are controlled on B(6R), and smooth harmonicity
holds on B(8R). The original tuple becomes a CJN splitting on B(R).
The proof derives squared Gram errors by Poincare, obtains a sharp joint
differential estimate from the scalar elliptic theorem, and transfers the
Gram and total Hessian budgets by Ricci volume comparison. No product or
cone approximation is a conclusion. -/

noncomputable section

open Bundle Manifold Set MeasureTheory Finset WithLp
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Connection Tensor0SBundle Integral.Measure
  Geometry.Riemannian.VolumeComparison RicciFlow.Analysis.Estimates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem mean_frame_gram_error_sq_le_total_hessian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {κ r ρ a K : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 < r) (hρ : 3 * r < ρ) (hscale : κ * r ≤ a)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ}
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (u i) (riemannianBallOf g p ρ))
    (hgrad : ∀ i x, x ∈ riemannianBallOf g p (3 * r) →
      Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) ≤ K)
    (hmean : ∀ i j, (∫ x, g.inner x (gradFun g (u i) x) (gradFun g (u j) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) = if i = j then 1 else 0)
    (i j : Fin k) :
    (∫ x, (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤
      4 * normalizedL2PoincareConstant (Module.finrank ℝ E) a * K ^ 2 * r ^ 2 *
        ∑ b, ∫ x, normSq0S g x 2 (hessTensorAt g (u b) x)
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (3 * r)] := by
  let μ := riemannianVolumeMeasure I M g
  let ν := μ[|riemannianBallOf g p (3 * r)]
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hopen : IsOpen (riemannianBallOf g p ρ) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hsub : riemannianClosedBallOf g p (3 * r) ⊆ riemannianBallOf g p ρ := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr hρ)
  have hUK : riemannianBallOf g p (3 * r) ⊆ riemannianClosedBallOf g p (3 * r) :=
    fun _ hx => (show riemannianEDistOf g p _ < ENNReal.ofReal (3 * r) from hx).le
  have hInt (b : Fin k) : Integrable (fun x => normSq0S g x 2 (hessTensorAt g (u b) x)) ν := by
    have hh := integrableOn_normSq_hessTensorAt_of_contMDiffOn (μ := μ) g hopen
      (hg.closedEBall_isCompact p (3 * r)) hsub hUK (hu b)
    simpa only [ν, ProbabilityTheory.cond, Measure.restrict_apply_univ] using hh.to_average
  let B := fun b => ∫ x, normSq0S g x 2 (hessTensorAt g (u b) x) ∂ν
  have hB (b : Fin k) : 0 ≤ B b := integral_nonneg (fun x => normSq0S_nonneg g x 2 _)
  have hi : B i ≤ ∑ b, B b := single_le_sum (fun b _ => hB b) (mem_univ i)
  have hj : B j ≤ ∑ b, B b := single_le_sum (fun b _ => hB b) (mem_univ j)
  have hh := integral_cond_gram_variance_le_hessian g hg hn p hκ hr hρ hscale hRic
    (hu i) (hu j) (hgrad i) (hgrad j)
  dsimp only at hh
  rw [hmean i j, integral_add (hInt i) (hInt j)] at hh
  apply hh.trans
  have hc : 0 ≤ 2 * normalizedL2PoincareConstant (Module.finrank ℝ E) a * K ^ 2 * r ^ 2 := by
    have hc0 := (normalizedL2PoincareConstant_pos (Module.finrank ℝ E) a).le
    positivity
  change _ * (B i + B j) ≤ _ * ∑ b, B b
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hi hj) hc]

universe u
/-- A coarse gradient bound, exact averaged normalization and sufficiently
small total Hessian energy give the sharp joint differential bound on the
inner ball. The tolerance precedes every manifold, metric, map and radius.
No geometric almost-splitting conclusion is part of this analytic theorem. -/
theorem exists_pos_mean_frame_operator_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
      [T2Space N] [T2Space (TangentBundle I N)] [SigmaCompactSpace N] [ConnectedSpace N]
      (g : SmoothRiemannianMetric I N), RiemannianMetricComplete g →
    ∀ (p : N) {R κ : ℝ}, 0 < R → 0 ≤ κ → (κ * R) ^ 2 ≤ δ →
      RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2) →
    ∀ (u : Fin k → N → ℝ),
      (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (u i) (riemannianBallOf g p (8 * R))) →
      (∀ i x, x ∈ riemannianBallOf g p (8 * R) → laplacian (LeviCivita g) g (u i) x = 0) →
      (∀ i x, x ∈ riemannianBallOf g p (6 * R) →
        Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) ≤ K) →
      (∀ i j, (∫ x, g.inner x (gradFun g (u i) x) (gradFun g (u j) x)
        ∂(riemannianVolumeMeasure I N g)[|riemannianBallOf g p (2 * R)]) =
          if i = j then 1 else 0) →
      R ^ 2 * (∑ i, ∫ x, normSq0S g x 2 (hessTensorAt g (u i) x)
        ∂(riemannianVolumeMeasure I N g)[|riemannianBallOf g p (6 * R)]) ≤ δ ^ 2 →
      ∀ x ∈ riemannianBallOf g p R, ∀ w : TangentSpace I x,
        ‖toLp 2 (fun i => mvfderiv I (u i) x w)‖ ≤
          (1 + η) * Real.sqrt (g.inner x w w) := by
  obtain ⟨τ, hτ, hτ1, hscalar⟩ :=
    exists_pos_original_radius_harmonic_combination_tolerance (I := I) hn k hη
  let C := normalizedL2PoincareConstant (Module.finrank ℝ E) 2
  let L := 16 * C * K ^ 2
  have hC : 0 < C := normalizedL2PoincareConstant_pos _ _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let δ := τ / (L + 1)
  have hδ : 0 < δ := div_pos hτ (by positivity)
  have hδτ : δ ≤ τ := div_le_self hτ.le (by linarith)
  have hδ1 : δ ≤ 1 := hδτ.trans hτ1
  have hbudget : L * δ ^ 2 ≤ τ ^ 2 := by
    have heq : δ * (L + 1) = τ := div_mul_cancel₀ _ (by positivity : L + 1 ≠ 0)
    nlinarith [sq_nonneg (δ * L), sq_nonneg δ, mul_nonneg (sq_nonneg δ) hL]
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro N _ _ _ _ _ _ _ g hg p R κ hR hκ hcurv hRic u hu hharm hgrad hmean henergy
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I N g
  let U := riemannianBallOf g p (2 * R)
  let W := riemannianBallOf g p (8 * R)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hopen : IsOpen W := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hUW : U ⊆ W := riemannianBallOf_mono g p (by linarith)
  have hsub : riemannianClosedBallOf g p (2 * R) ⊆ W := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 8 * R) |>.mpr
      (by linarith : 2 * R < 8 * R))
  have hUK : U ⊆ riemannianClosedBallOf g p (2 * R) :=
    fun _ hx => (show riemannianEDistOf g p _ < ENNReal.ofReal (2 * R) from hx).le
  have hmfin : μ U ≠ ⊤ := ne_of_lt ((measure_mono hUK).trans_lt
    (hg.closedEBall_isCompact p (2 * R)).measure_lt_top)
  have hscale : κ * (2 * R) ≤ 2 := by nlinarith [hcurv.trans hδ1]
  let G := fun i j x =>
    (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) ^ 2
  have hGi (i j : Fin k) : IntegrableOn (G i j) U μ := by
    have hc : ContinuousOn (G i j) (riemannianClosedBallOf g p (2 * R)) :=
      (((contMDiffOn_inner_gradFun g hopen (hu i) (hu j)).continuousOn.mono hsub).sub
      continuousOn_const).pow 2
    exact (hc.integrableOn_compact (hg.closedEBall_isCompact p (2 * R))).mono_set hUK
  have hGmean (i j : Fin k) : (∫ x, G i j x ∂μ[|U]) ≤ τ ^ 2 := by
    have hp := mean_frame_gram_error_sq_le_total_hessian g hg hn p hκ
      (by positivity : 0 < 2 * R) (by linarith : 3 * (2 * R) < 8 * R) hscale hRic hu
      (by simpa only [show 3 * (2 * R) = 6 * R by ring] using hgrad) hmean i j
    rw [show 3 * (2 * R) = 6 * R by ring] at hp
    apply hp.trans
    have he := mul_le_mul_of_nonneg_left henergy hL
    have he' : 4 * C * K ^ 2 * (2 * R) ^ 2 *
        (∑ b, ∫ x, normSq0S g x 2 (hessTensorAt g (u b) x) ∂μ[|riemannianBallOf g p (6 * R)]) ≤
          L * δ ^ 2 := by
      dsimp [L] at he ⊢
      nlinarith only [he]
    exact he'.trans hbudget
  have hG (i j : Fin k) : (∫ x in U, G i j x ∂μ) ≤ τ ^ 2 * μ.real U := by
    have heq := measure_smul_setAverage (μ := μ) (G i j) hmfin
    have heq' : μ.real U * (∫ x, G i j x ∂μ[|U]) = ∫ x in U, G i j x ∂μ := by
      simpa only [average, Measure.restrict_apply_univ, ProbabilityTheory.cond,
        smul_eq_mul] using heq
    rw [← heq']
    exact (mul_le_mul_of_nonneg_left (hGmean i j) measureReal_nonneg).trans_eq (mul_comm _ _)
  have hRicτ : ricciBoundedBelowOn g U
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ) / R ^ 2) := by
    have hn1 : 1 ≤ Module.finrank ℝ E := by omega
    have hm : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) := by
      have hnR : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn1
      linarith
    have hc : κ ^ 2 ≤ τ / R ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
      nlinarith [hcurv.trans hδτ]
    intro x _ w
    apply le_trans _ (hRic x w)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x w)
    rw [Nat.cast_sub hn1, Nat.cast_one]
    have ht := mul_le_mul_of_nonneg_left hc hm
    convert neg_le_neg ht using 1 <;> ring
  have hcomb := hscalar N g hg p R hR hRicτ u (fun i => (hu i).mono hUW)
    (fun i x hx => hharm i x (hUW hx)) hGi hG
  intro x hx w
  have hxW := riemannianBallOf_mono g p (by linarith : R ≤ 8 * R) hx
  exact tuple_differential_bound_of_unit_combinations g u
    (fun i => ((hu i).contMDiffAt (hopen.mem_nhds hxW)).mdifferentiableAt (by simp))
    (by positivity : 0 ≤ 1 + η) (fun c hc => (hcomb c hc x hx).2) w
end CheegerJiangNaber
namespace CheegerJiangNaber
open Bundle Manifold Set MeasureTheory Finset WithLp
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Connection Tensor0SBundle Integral.Measure
  Geometry.Riemannian.VolumeComparison RicciFlow.Analysis.Estimates
open scoped Manifold ContDiff ENNReal ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩
universe u

/-- Exact mean normalization, a coarse gradient bound and small total Hessian
energy yield a genuine CJN harmonic splitting map on the inner ball. The
same tuple is retained, including its sharp joint differential estimate. -/
theorem exists_pos_mean_frame_splitting_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
      [T2Space N] [T2Space (TangentBundle I N)] [SigmaCompactSpace N] [ConnectedSpace N]
      (g : SmoothRiemannianMetric I N), RiemannianMetricComplete g →
    ∀ (p : N) {R κ : ℝ}, 0 < R → 0 ≤ κ → (κ * R) ^ 2 ≤ δ →
      RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2) →
    ∀ (u : Fin k → N → ℝ),
      (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (u i) (riemannianBallOf g p (8 * R))) →
      (∀ i x, x ∈ riemannianBallOf g p (8 * R) → laplacian (LeviCivita g) g (u i) x = 0) →
      (∀ i x, x ∈ riemannianBallOf g p (6 * R) →
        Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) ≤ K) →
      (∀ i j, (∫ x, g.inner x (gradFun g (u i) x) (gradFun g (u j) x)
        ∂(riemannianVolumeMeasure I N g)[|riemannianBallOf g p (2 * R)]) =
          if i = j then 1 else 0) →
      R ^ 2 * (∑ i, ∫ x, normSq0S g x 2 (hessTensorAt g (u i) x)
        ∂(riemannianVolumeMeasure I N g)[|riemannianBallOf g p (6 * R)]) ≤ δ ^ 2 →
      IsHarmonicSplittingOnBall g u p R η := by
  obtain ⟨δop, hop0, hop1, hop⟩ := exists_pos_mean_frame_operator_tolerance (I := I) hn k K hη
  let n := Module.finrank ℝ E
  let C := normalizedL2PoincareConstant n 2
  let L := 16 * C * K ^ 2
  let D := Real.exp (6 * ((n - 1 : ℕ) : ℝ)) * 6 ^ n
  let B := D * (L + 1) + 1
  have hC : 0 < C := normalizedL2PoincareConstant_pos _ _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 1 < B := by dsimp [B]; nlinarith
  let δ := min δop (η / (2 * B))
  have hδ : 0 < δ := lt_min hop0 (div_pos hη (by linarith))
  have hδop : δ ≤ δop := min_le_left ..
  have hδ1 : δ ≤ 1 := hδop.trans hop1
  have hbudget : B * δ ^ 2 < η ^ 2 := by
    have hd := (le_div_iff₀ (by linarith : 0 < 2 * B)).mp
      (show δ ≤ η / (2 * B) from min_le_right ..)
    have hmul : B * δ ≤ η / 2 := by linarith
    have hsq := (sq_le_sq₀ (mul_nonneg (by linarith) hδ.le) (by positivity : 0 ≤ η / 2)).mpr hmul
    calc
      _ ≤ B ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg δ)
      _ ≤ (η / 2) ^ 2 := by nlinarith only [hsq]
      _ < _ := by nlinarith [sq_pos_of_pos hη]
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro N _ _ _ _ _ _ _ g hg p R κ hR hκ hcurv hRic u hu hharm hgrad hmean henergy
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I N g
  let A := riemannianBallOf g p R
  let U := riemannianBallOf g p (2 * R)
  let V := riemannianBallOf g p (6 * R)
  let W := riemannianBallOf g p (8 * R)
  have hmA := riemannianBall_volume_ne_zero_ne_top g hg p hR
  have hmU := riemannianBall_volume_ne_zero_ne_top g hg p (by positivity : 0 < 2 * R)
  have hmV := riemannianBall_volume_ne_zero_ne_top g hg p (by positivity : 0 < 6 * R)
  let : IsProbabilityMeasure μ[|A] := isProbabilityMeasure_cond_riemannianBall g hg p hR
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hopen : IsOpen W := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hAW : A ⊆ W := riemannianBallOf_mono g p (by linarith)
  have hAU : A ⊆ U := riemannianBallOf_mono g p (by linarith)
  have hAV : A ⊆ V := riemannianBallOf_mono g p (by linarith)
  have hUV : U ⊆ V := riemannianBallOf_mono g p (by linarith)
  have hscale : κ * R ≤ 1 := by nlinarith [hcurv.trans hδ1]
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hm : 0 ≤ (n : ℝ) - 1 := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hcoef : Real.exp (κ * ((n : ℝ) - 1) * (6 * R)) * (6 * R / R) ^ n ≤ D := by
    rw [show 6 * R / R = (6 : ℝ) by field_simp]
    dsimp [D]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub hn1, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right hscale hm]
  have hmassV : μ V ≤ ENNReal.ofReal D * μ A :=
    (ball_volume_le_scaledRicci_power g hg hκ hRic p hR (by linarith : R ≤ 6 * R)).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl)
  have hmassU : μ U ≤ ENNReal.ofReal D * μ A := (measure_mono hUV).trans hmassV
  have hint {f : N → ℝ} (hf : ContinuousOn f W) {s : ℝ} (hs : s < 8 * R) :
      Integrable f μ[|riemannianBallOf g p s] := by
    have hsub : riemannianClosedBallOf g p s ⊆ W := by
      intro x hx
      exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 8 * R) |>.mpr hs)
    have hUK : riemannianBallOf g p s ⊆ riemannianClosedBallOf g p s :=
      fun _ hx => (show riemannianEDistOf g p _ < ENNReal.ofReal s from hx).le
    have hi := ((hf.mono hsub).integrableOn_compact
      (hg.closedEBall_isCompact p s) (μ := μ)).mono_set hUK
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  let Hs := fun i x => normSq0S g x 2 (hessTensorAt g (u i) x)
  have hHcont (i : Fin k) : ContinuousOn (Hs i) W := fun x hx =>
    (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hopen (hu i) hx).continuousWithinAt
  have hHiV (i : Fin k) : Integrable (Hs i) μ[|V] := hint (hHcont i) (by linarith)
  have hHiA (i : Fin k) : Integrable (Hs i) μ[|A] := hint (hHcont i) (by linarith)
  let F := fun x => ∑ i, Hs i x
  have hF0 (x : N) : 0 ≤ F x := sum_nonneg (fun i _ => normSq0S_nonneg g x 2 _)
  have hFiV : Integrable F μ[|V] := integrable_finsetSum _ (fun i _ => hHiV i)
  have hFiA : Integrable F μ[|A] := integrable_finsetSum _ (fun i _ => hHiA i)
  have hHtransfer := ProbabilityTheory.integral_cond_le_of_mass_le hAV hmA.1 hmA.2 hmV.2
    hD.le hmassV F hF0 hFiV le_rfl
  have hHenergy : R ^ 2 * (∫ x, F x ∂μ[|A]) < η ^ 2 := by
    have hDle : D ≤ B := by dsimp [B]; nlinarith
    calc
      _ ≤ R ^ 2 * (D * ∫ x, F x ∂μ[|V]) :=
        mul_le_mul_of_nonneg_left hHtransfer (sq_nonneg R)
      _ = D * (R ^ 2 * ∑ i, ∫ x, Hs i x ∂μ[|V]) := by
        rw [integral_finsetSum _ (fun i _ => hHiV i)]
        ring
      _ ≤ D * δ ^ 2 := mul_le_mul_of_nonneg_left henergy hD.le
      _ ≤ B * δ ^ 2 := mul_le_mul_of_nonneg_right hDle (sq_nonneg δ)
      _ < _ := hbudget
  have hGmean (i j : Fin k) :
      (∫ x, (g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0) ^ 2
        ∂μ[|U]) ≤ L * δ ^ 2 := by
    have hp := mean_frame_gram_error_sq_le_total_hessian g hg hn p hκ
      (by positivity : 0 < 2 * R) (by linarith : 3 * (2 * R) < 8 * R)
      (by nlinarith : κ * (2 * R) ≤ 2) hRic hu
      (by simpa only [show 3 * (2 * R) = 6 * R by ring] using hgrad) hmean i j
    rw [show 3 * (2 * R) = 6 * R by ring] at hp
    apply hp.trans
    have he := mul_le_mul_of_nonneg_left henergy hL
    dsimp [L, C, n] at he ⊢
    nlinarith only [he]
  have hop' := hop N g hg p hR hκ (hcurv.trans hδop) hRic u hu hharm hgrad hmean
    (henergy.trans ((sq_le_sq₀ hδ.le hop0.le).mpr hδop))
  refine ⟨hR, hη, hmA.1, hmA.2, (fun i => (hu i).mono hAW),
    (fun i x hx => hharm i x (hAW hx)), ?_, hop', ?_⟩
  · intro i j
    let G := fun x => g.inner x (gradFun g (u i) x) (gradFun g (u j) x) - if i = j then 1 else 0
    have hGc : ContinuousOn (fun x => (G x) ^ 2) W :=
      ((contMDiffOn_inner_gradFun g hopen (hu i) (hu j)).continuousOn.sub continuousOn_const).pow 2
    have hGiU := hint hGc (by linarith : 2 * R < 8 * R)
    have hGiA := hint hGc (by linarith : R < 8 * R)
    have htransfer := ProbabilityTheory.integral_cond_le_of_mass_le hAU hmA.1 hmA.2 hmU.2
      hD.le hmassU (fun x => (G x) ^ 2) (fun x => sq_nonneg _) hGiU (hGmean i j)
    have hsq : (∫⁻ x, ENNReal.ofReal ((G x) ^ 2) ∂μ[|A]) < ENNReal.ofReal (η ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hGiA
        (Filter.Eventually.of_forall (fun x => sq_nonneg _))]
      apply (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hη)).mpr
      apply htransfer.trans_lt
      calc
        D * (L * δ ^ 2) ≤ B * δ ^ 2 := by
          have hDL : D * L ≤ B := by dsimp [B]; linarith
          nlinarith [mul_le_mul_of_nonneg_right hDL (sq_nonneg δ)]
        _ < _ := hbudget
    exact lintegral_ofReal_abs_lt_of_sq_lt μ[|A] G hη hsq
  · have heq : (∫⁻ x, ∑ i, ENNReal.ofReal (Hs i x) ∂μ[|A]) =
        ∫⁻ x, ENNReal.ofReal (F x) ∂μ[|A] := by
      apply lintegral_congr
      intro x
      exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => normSq0S_nonneg g x 2 _)).symm
    change ENNReal.ofReal (R ^ 2) * (∫⁻ x, ∑ i, ENNReal.ofReal (Hs i x) ∂μ[|A]) < _
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hFiA (Filter.Eventually.of_forall hF0),
      ← ENNReal.ofReal_mul (sq_nonneg R)]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hη)).mpr hHenergy
end CheegerJiangNaber
