/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.ExtraDirection
import RicciFlow.CheegerJiangNaber.Splitting.MeanFrameSplitting

/-! A positive projection deficit produces a genuine extra splitting coordinate.
The coordinate is the actual canonical normalized residual against the given
frame. A fixed positive lower bound for the deficit controls both its coarse
gradient and Hessian losses, allowing one tolerance to precede all geometry.
Exact mean normalization and the B(8R)-to-B(R) buffer remain explicit. The
geometric splitting-to-cone-symmetry step required by CJN `sl:2` remains open. -/

noncomputable section
namespace CheegerJiangNaber
open Bundle Manifold Set MeasureTheory Finset WithLp
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Connection Tensor0SBundle Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory

private theorem norm_normalized_residual_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {k : ℕ} (a : Fin k → ℝ) (u : V) (v : Fin k → V)
    {σ K : ℝ} (hσ : 0 < σ) (hd : σ ≤ 1 - ∑ j, (a j) ^ 2)
    (hu : ‖u‖ ≤ K) (hv : ∀ j, ‖v j‖ ≤ K) :
    ‖(Real.sqrt (1 - ∑ j, (a j) ^ 2))⁻¹ • (u - ∑ j, a j • v j)‖ ≤
      (((k : ℝ) + 1) / Real.sqrt σ) * K := by
  have hd0 : 0 < 1 - ∑ j, (a j) ^ 2 := hσ.trans_le hd
  have ha (j : Fin k) : |a j| ≤ 1 := by
    have hj : (a j) ^ 2 ≤ ∑ i, (a i) ^ 2 := single_le_sum (fun i _ => sq_nonneg _) (mem_univ j)
    nlinarith [sq_abs (a j), abs_nonneg (a j)]
  have hsum : ‖∑ j, a j • v j‖ ≤ (k : ℝ) * K := by
    calc
      _ ≤ ∑ j, ‖a j • v j‖ := norm_sum_le _ _
      _ = ∑ j, |a j| * ‖v j‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin k, K := sum_le_sum (fun j _ => by
        have hh := mul_le_mul (ha j) (hv j) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa only [one_mul] using hh)
      _ = _ := by simp
  have hdiff : ‖u - ∑ j, a j • v j‖ ≤ ((k : ℝ) + 1) * K := by
    have hh := (norm_sub_le u (∑ j, a j • v j)).trans (add_le_add hu hsum)
    nlinarith only [hh]
  have hinv : (Real.sqrt (1 - ∑ j, (a j) ^ 2))⁻¹ ≤ (Real.sqrt σ)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hσ) (Real.sqrt_le_sqrt hd)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc
    _ ≤ (Real.sqrt σ)⁻¹ * (((k : ℝ) + 1) * K) :=
      mul_le_mul hinv hdiff (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem normalizedProjectionResidual_gradient_bound
    (g : SmoothRiemannianMetric I M) {k : ℕ} (a : Fin k → ℝ)
    (f : M → ℝ) (v : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) (hv : ∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (v j) U)
    (hfh : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0)
    (hvh : ∀ j x, x ∈ U → laplacian (LeviCivita g) g (v j) x = 0)
    {σ K : ℝ} (hσ : 0 < σ) (hd : σ ≤ 1 - ∑ j, (a j) ^ 2)
    {x : M} (hx : x ∈ U)
    (hfg : Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ K)
    (hvg : ∀ j, Real.sqrt (g.inner x (gradFun g (v j) x) (gradFun g (v j) x)) ≤ K) :
    Real.sqrt (g.inner x (gradFun g (normalizedProjectionResidual a f v) x)
      (gradFun g (normalizedProjectionResidual a f v) x)) ≤
        (((k : ℝ) + 1) / Real.sqrt σ) * K := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hnorm (w : TangentSpace I x) : Real.sqrt (g.inner x w w) = ‖w‖ := by
    change Real.sqrt (inner ℝ w w) = _
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hgeom := normalizedProjectionResidual_geometry g a f v hU hf hv hfh hvh (hσ.trans_le hd)
  rw [hnorm, (hgeom.2.2 x hx).1]
  exact norm_normalized_residual_le a (gradFun g f x) (fun j => gradFun g (v j) x)
    hσ hd (by rwa [hnorm] at hfg) (fun j => by simpa only [hnorm] using hvg j)
end CheegerJiangNaber

namespace CheegerJiangNaber
open Bundle Manifold Set MeasureTheory Finset WithLp
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Connection Tensor0SBundle Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩
universe u

/-- A uniformly positive actual projection deficit produces a genuine
(k+1)-splitting map by adjoining the canonical normalized residual. The
threshold is chosen before the geometry and maps. The exact mean hypotheses
and the analytic buffer are retained; no cone-symmetry conclusion is claimed. -/
theorem exists_pos_extra_direction_splitting_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) {K σ η : ℝ}
    (hK : 0 ≤ K) (hσ : 0 < σ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
      [T2Space N] [T2Space (TangentBundle I N)] [SigmaCompactSpace N] [ConnectedSpace N]
      (g : SmoothRiemannianMetric I N), RiemannianMetricComplete g →
    ∀ (p : N) {R κ : ℝ}, 0 < R → 0 ≤ κ → (κ * R) ^ 2 ≤ δ →
      RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2) →
    ∀ (f : N → ℝ) (v : Fin k → N → ℝ),
      ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g p (8 * R)) →
      (∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (v j) (riemannianBallOf g p (8 * R))) →
      (∀ x ∈ riemannianBallOf g p (8 * R), laplacian (LeviCivita g) g f x = 0) →
      (∀ j x, x ∈ riemannianBallOf g p (8 * R) → laplacian (LeviCivita g) g (v j) x = 0) →
      (∀ x ∈ riemannianBallOf g p (6 * R),
        Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ K) →
      (∀ j x, x ∈ riemannianBallOf g p (6 * R) →
        Real.sqrt (g.inner x (gradFun g (v j) x) (gradFun g (v j) x)) ≤ K) →
      ((∫ x, g.inner x (gradFun g f x) (gradFun g f x)
        ∂(riemannianVolumeMeasure I N g)[|riemannianBallOf g p (2 * R)]) = 1) →
      (∀ i j, (∫ x, g.inner x (gradFun g (v i) x) (gradFun g (v j) x)
        ∂(riemannianVolumeMeasure I N g)[|riemannianBallOf g p (2 * R)]) =
          if i = j then 1 else 0) →
      R ^ 2 * ((∫ x, normSq0S g x 2 (hessTensorAt g f x)
        ∂(riemannianVolumeMeasure I N g)[|riemannianBallOf g p (6 * R)]) +
        ∑ j, ∫ x, normSq0S g x 2 (hessTensorAt g (v j) x)
          ∂(riemannianVolumeMeasure I N g)[|riemannianBallOf g p (6 * R)]) ≤ δ ^ 2 →
      let A := fun j => ∫ x, g.inner x (gradFun g f x) (gradFun g (v j) x)
        ∂(riemannianVolumeMeasure I N g)[|riemannianBallOf g p (2 * R)]
      σ ≤ 1 - ∑ j, (A j) ^ 2 →
        IsHarmonicSplittingOnBall g (Fin.cons (normalizedProjectionResidual A f v) v) p R η := by
  let Q := (((k : ℝ) + 1) / Real.sqrt σ) * K
  let K' := K + Q
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let F := 1 + 2 / σ
  have hF : 0 < F := by dsimp [F]; positivity
  obtain ⟨δm, hm0, hm1, hm⟩ := exists_pos_mean_frame_splitting_tolerance (I := I) hn (k + 1) K' hη
  let δ := δm / (F + 1)
  have hδ : 0 < δ := div_pos hm0 (by positivity)
  have hδm : δ ≤ δm := div_le_self hm0.le (by linarith)
  have hbudget : F * δ ^ 2 ≤ δm ^ 2 := by
    have heq : δ * (F + 1) = δm := div_mul_cancel₀ _ (by positivity : F + 1 ≠ 0)
    nlinarith [sq_nonneg (δ * F), sq_nonneg δ, mul_nonneg (sq_nonneg δ) hF.le]
  refine ⟨δ, hδ, hδm.trans hm1, ?_⟩
  intro N _ _ _ _ _ _ _ g hg p R κ hR hκ hcurv hRic f v hf hv hfh hvh hfg hvg
    hfunit hvorth henergy
  dsimp only
  intro hdeficit
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I N g
  let V := riemannianBallOf g p (6 * R)
  let W := riemannianBallOf g p (8 * R)
  let ν := μ[|V]
  let A := fun j => ∫ x, g.inner x (gradFun g f x) (gradFun g (v j) x)
    ∂μ[|riemannianBallOf g p (2 * R)]
  let d := 1 - ∑ j, (A j) ^ 2
  let w : Fin (k + 1) → N → ℝ := Fin.cons (normalizedProjectionResidual A f v) v
  have hd : 0 < d := hσ.trans_le hdeficit
  have hopen : IsOpen W := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hVW : V ⊆ W := riemannianBallOf_mono g p (by linarith)
  have hframe := normalizedProjectionResidual_averaged_frame g hg p
    (by positivity : 0 < 2 * R) (by linarith : 2 * R < 8 * R) f v hf hv hfh hvh hfunit hvorth hd
  have hwg (a : Fin (k + 1)) (x : N) (hx : x ∈ V) :
      Real.sqrt (g.inner x (gradFun g (w a) x) (gradFun g (w a) x)) ≤ K' := by
    refine Fin.cases ?_ (fun j => ?_) a
    · have hb := normalizedProjectionResidual_gradient_bound g A f v hopen hf hv hfh hvh
        hσ hdeficit (hVW hx) (hfg x hx) (fun j => hvg j x hx)
      change _ ≤ K + Q
      exact hb.trans (by dsimp [Q]; linarith)
    · exact (hvg j x hx).trans (by dsimp [K']; linarith)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsub : riemannianClosedBallOf g p (6 * R) ⊆ W := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 8 * R) |>.mpr
      (by linarith : 6 * R < 8 * R))
  have hVK : V ⊆ riemannianClosedBallOf g p (6 * R) :=
    fun _ hx => (show riemannianEDistOf g p _ < ENNReal.ofReal (6 * R) from hx).le
  have hInt {q : N → ℝ} (hq : ContMDiffOn I 𝓘(ℝ) ∞ q W) :
      Integrable (fun x => normSq0S g x 2 (hessTensorAt g q x)) ν := by
    have hi := integrableOn_normSq_hessTensorAt_of_contMDiffOn (μ := μ) g hopen
      (hg.closedEBall_isCompact p (6 * R)) hsub hVK hq
    simpa only [ν, ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  let Hw := fun a x => normSq0S g x 2 (hessTensorAt g (w a) x)
  let Horig := fun x => normSq0S g x 2 (hessTensorAt g f x) +
    ∑ j, normSq0S g x 2 (hessTensorAt g (v j) x)
  have hOi : Integrable Horig ν := (hInt hf).add
    (integrable_finsetSum _ (fun j _ => hInt (hv j)))
  have hWi : Integrable (fun x => ∑ a, Hw a x) ν :=
    integrable_finsetSum _ (fun a _ => hInt (hframe.1 a))
  have htransfer : (∫ x, ∑ a, Hw a x ∂ν) ≤ F * ∫ x, Horig x ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae hWi (hOi.const_mul F)
    have hVopen : IsOpen V := isOpen_lt (continuous_riemannianEDist g p) continuous_const
    exact ProbabilityTheory.ae_cond_of_forall_mem hVopen.measurableSet (fun x hx => by
      have hb := hframe.2.2.2 x (hVW hx)
      have hcoef : 1 + 2 / d ≤ F := by
        dsimp [F]
        have hdiv : 2 / d ≤ 2 / σ :=
          div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hσ hdeficit
        exact add_le_add le_rfl hdiv
      have hnonneg : 0 ≤ Horig x := add_nonneg (normSq0S_nonneg g x 2 _)
        (sum_nonneg fun j _ => normSq0S_nonneg g x 2 _)
      exact hb.trans (mul_le_mul_of_nonneg_right hcoef hnonneg))
  have hwenergy : R ^ 2 * (∑ a, ∫ x, Hw a x ∂ν) ≤ δm ^ 2 := by
    rw [← integral_finsetSum _ (fun a _ => hInt (hframe.1 a))]
    calc
      _ ≤ R ^ 2 * (F * ∫ x, Horig x ∂ν) :=
        mul_le_mul_of_nonneg_left htransfer (sq_nonneg R)
      _ = F * (R ^ 2 * ((∫ x, normSq0S g x 2 (hessTensorAt g f x) ∂ν) +
          ∑ j, ∫ x, normSq0S g x 2 (hessTensorAt g (v j) x) ∂ν)) := by
        rw [integral_add (hInt hf) (integrable_finsetSum _ (fun j _ => hInt (hv j))),
          integral_finsetSum _ (fun j _ => hInt (hv j))]
        ring
      _ ≤ F * δ ^ 2 := mul_le_mul_of_nonneg_left henergy hF.le
      _ ≤ _ := hbudget
  exact hm N g hg p hR hκ (hcurv.trans hδm) hRic w hframe.1 hframe.2.1 hwg hframe.2.2.1 hwenergy
end CheegerJiangNaber
