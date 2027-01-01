/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Calculus.Derivative.IntervalConstancy
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Rigidity.Scalar
import DifferentialGeometry.Geometry.Metric.Pullback.Euclidean
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChowLuYang
import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianHamiltonNormalization

/-! # Unit reduced volume on the observed slab

A regular marked time and the actual unit reduced mass give a Gaussian slice.
The flow equation freezes every metric on the closed slab in the original
manifold. One fixed, unscaled Euclidean isometry then works at every time. -/

noncomputable section
set_option autoImplicit false

open Bundle Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.GaussianSlabRigidity

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {D : RealTimeInterval}

private theorem gaussianSlice
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hcomplete : ∀ t ∈ D.regular, RiemannianMetricComplete (S.base.metric t))
    (p : M) (hRm : ∀ u : ℝ, 0 < u → Icc (T - u) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - u) T, ∀ y : M,
        normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    {τ : ℝ} (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ D.regular)
    (hmass : Perelman.redVolume S T p τ = 1)
    {s : ℝ} (hs : 0 < s) (hst : s < τ) :
    ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun y => redLength S T p y s),
      isGaussianGradientRicciSoliton (E := E) (S.base.metric (T - s))
        ⟨fun y => redLength S T p y s, hf⟩ (1 / s) ∧
      hamiltonNormalized (I := I) (S.base.metric (T - s))
        ⟨fun y => redLength S T p y s, hf⟩ (1 / s) := by
  have hT := hcomplete T (hslab ⟨sub_le_self T hτ.le, le_rfl⟩)
  have htime := hcomplete (T - s) (hslab ⟨by linarith, by linarith⟩)
  obtain ⟨hf, hsol, hnorm⟩ :=
    gradientRicciSoliton_and_hamiltonNormalized_of_redVolume_eq_one
      S hS T hT p hRm hs hst hslab hmass
  have hzero := scalar_eq_zero_of_redVolume_eq_one S hS T hT p hRm hs hst hslab hmass p
  exact ⟨hf, gradientRicciSoliton_isGaussian_of_scalar_eq_zero_of_pos
    htime hsol (by positivity) hzero, hnorm⟩

/-- A global Gaussian coordinate system on each interior time slice. The
normalization of the reduced potential removes its possible additive constant. -/
theorem gaussian_coordinates
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hcomplete : ∀ t ∈ D.regular, RiemannianMetricComplete (S.base.metric t))
    (p : M) (hRm : ∀ u : ℝ, 0 < u → Icc (T - u) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - u) T, ∀ y : M,
        normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    {τ : ℝ} (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ D.regular)
    (hmass : Perelman.redVolume S T p τ = 1)
    {s : ℝ} (hs : 0 < s) (hst : s < τ) :
    ∃ Ψ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Ψ =
          scaleMetric (1 / s) (by positivity) (S.base.metric (T - s)) ∧
        ∀ y : M, redLength S T p y s = ‖Ψ y‖ ^ 2 / 4 := by
  obtain ⟨hf, hgauss, hnorm⟩ := gaussianSlice S hS T hcomplete p hRm hτ hslab hmass hs hst
  obtain ⟨_, Ψ, hmetric, hpot⟩ :=
    isGaussianGradientRicciSoliton_exists_diffeomorph_of_hamiltonNormalized hgauss hnorm
  refine ⟨Ψ, hmetric, fun y => ?_⟩
  exact congrArg (fun f : C^∞⟮I, M; ℝ⟯ => f y) hpot
-- End of gaussian_coordinates

/-- One actual nonzero four-slot curvature tensor forces strictly subunit
reduced volume at the originally observed duration. -/
theorem nonflat_slice_has_strict_deficit
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hcomplete : ∀ t ∈ D.regular, RiemannianMetricComplete (S.base.metric t))
    (p : M) (hRm : ∀ u : ℝ, 0 < u → Icc (T - u) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - u) T, ∀ y : M,
        normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    {τ : ℝ} (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ D.regular)
    {s : ℝ} (hs : 0 < s) (hst : s < τ) (y : M)
    (hcurved : S.base.rm04 (T - s) y ≠ 0) : Perelman.redVolume S T p τ < 1 := by
  apply lt_of_le_of_ne (Perelman.redVolume_le_one_of_rm S hS T
    (hcomplete T (hslab ⟨by linarith, le_rfl⟩)) p hRm hτ hslab)
  intro hone
  obtain ⟨_, hgauss, _⟩ := gaussianSlice S hS T hcomplete p hRm hτ hslab hone hs hst
  exact hcurved (isGaussianGradientRicciSoliton_metricRm04At_eq_zero hgauss y)
-- End of nonflat_slice_has_strict_deficit

/-- On the given closed time interval the actual metric is stationary,
including both observed endpoints. -/
theorem metric_stationary_on_slab
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hcomplete : ∀ t ∈ D.regular, RiemannianMetricComplete (S.base.metric t))
    (p : M) (hRm : ∀ u : ℝ, 0 < u → Icc (T - u) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - u) T, ∀ y : M,
        normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    {τ : ℝ} (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ D.regular)
    (hmass : Perelman.redVolume S T p τ = 1)
    (t : ℝ) (ht : t ∈ Icc (T - τ) T) :
    S.base.metric t = S.base.metric (T - τ) := by
  apply SmoothRiemannianMetric.ext_inner
  intro y X Y
  let F := fun q : ℝ => (S.base.metric q).inner y X Y
  have hd (q : ℝ) (hq : q ∈ Icc (T - τ) T) := metricDerivAt S hS ⟨q, hslab hq⟩ y X Y
  have hc : ContinuousOn F (Icc (T - τ) T) := fun q hq => (hd q hq).continuousAt.continuousWithinAt
  apply DifferentialGeometry.eq_of_hasDerivAt_zero_on_Icc (f := F)
    (sub_le_self T hτ.le) hc _ t ht
  intro q hq
  have hs : 0 < T - q := sub_pos.mpr hq.2
  have hst : T - q < τ := by linarith [hq.1]
  obtain ⟨_, hgauss, _⟩ :=
    gaussianSlice S hS T hcomplete p hRm hτ hslab hmass hs hst
  rw [sub_sub_cancel] at hgauss
  have hric := isGaussianGradientRicciSoliton_ricciTensor_eq_zero hgauss y X Y
  have hzero : S.ricciAt q y (vec2 X Y) = 0 := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt, SolutionOn.family_metric,
      metricRicciAt_apply_eq_ricciTensor] using hric
  exact (hd q ⟨hq.1.le, hq.2.le⟩).congr_deriv (by rw [hzero, mul_zero])
-- End of metric_stationary_on_slab

/-- One fixed diffeomorphism pulls the unscaled Euclidean metric back to
every metric throughout the observed closed slab. -/
theorem one_euclidean_map_for_slab
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (hcomplete : ∀ t ∈ D.regular, RiemannianMetricComplete (S.base.metric t))
    (p : M) (hRm : ∀ u : ℝ, 0 < u → Icc (T - u) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - u) T, ∀ y : M,
        normSq0S (S.base.metric t) y 4 (S.base.rm04 t y) ≤ K)
    {τ : ℝ} (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ D.regular)
    (hmass : Perelman.redVolume S T p τ = 1)
    :
    ∃ Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E, ∀ t ∈ Icc (T - τ) T,
      Diffeomorph.pullbackMetricCross euclideanMetric Φ = S.base.metric t := by
  let s := τ / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hst : s < τ := by dsimp [s]; linarith
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  obtain ⟨Ψ, hmetric, _⟩ := gaussian_coordinates S hS T hcomplete p hRm hτ hslab hmass hs hst
  let A := (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt s) hsqrt.ne').toContinuousLinearEquiv
  let σ := A.toDiffeomorph
  refine ⟨Ψ.trans σ, fun t ht => ?_⟩
  have hmid : T - s ∈ Icc (T - τ) T := ⟨by linarith, by linarith⟩
  rw [metric_stationary_on_slab S hS T hcomplete p hRm hτ hslab hmass t ht,
    ← metric_stationary_on_slab S hS T hcomplete p hRm hτ hslab hmass (T - s) hmid]
  rw [← Diffeomorph.pullbackMetricCross_trans,
    Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    Diffeomorph.pullbackMetric_euclidean_smul]
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have hpair := congrArg (fun h : SmoothRiemannianMetric I M => h.inner z v w) hmetric
  rw [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner] at hpair
  rw [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner, hpair, Real.sq_sqrt hs.le]
  field_simp [hs.ne']
-- End of one_euclidean_map_for_slab

/-- One orbit of lifts of the indicated mark on the flat open Möbius strip.
Lengths are divided by the glide translation and coordinates centered at the mark. -/
def glideLift (n : ℤ) (odd : Bool) : ℂ :=
  if odd then ⟨2 * (n : ℝ) + 1, -1⟩ else ⟨2 * (n : ℝ), 0⟩

private theorem norm_le_shift (z : ℂ) (a b : ℝ) :
    ‖z‖ ≤ ‖z - (⟨a, b⟩ : ℂ)‖ ↔
      0 ≤ a ^ 2 + b ^ 2 - 2 * (a * z.re + b * z.im) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> nlinarith

/-- The pictured Dirichlet cell tests every lift of the mark, including all
integer iterates of the glide. The norm is the ordinary Euclidean norm on ℂ. -/
theorem mobius_dirichlet_cell (z : ℂ) :
    (∀ n : ℤ, ∀ odd : Bool, ‖z‖ ≤ ‖z - glideLift n odd‖) ↔
      |z.re| ≤ 1 ∧ |z.re| - 1 ≤ z.im := by
  constructor
  · intro h
    have posEven := (norm_le_shift _ _ _).mp (h 1 false)
    have negEven := (norm_le_shift _ _ _).mp (h (-1) false)
    have posOdd := (norm_le_shift _ _ _).mp (h 0 true)
    have negOdd := (norm_le_shift _ _ _).mp (h (-1) true)
    norm_num at posEven negEven posOdd negOdd
    rw [abs_le]; constructor
    · constructor <;> linarith
    · rcases le_or_gt 0 z.re with hz | hz
      · rw [abs_of_nonneg hz]; linarith
      · rw [abs_of_neg hz]; linarith
  · rintro ⟨hwidth, hlow⟩ n odd
    obtain ⟨hu, hv⟩ := abs_le.mp hwidth
    have hupp := le_abs_self z.re
    have hlower := neg_le_abs z.re
    cases odd
    · apply (norm_le_shift z (2 * (n : ℝ)) 0).mpr
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · have hk : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : (n : ℝ) ≤ 0)
          (by linarith : (n : ℝ) - z.re ≤ 0)]
      · norm_num
      · have hk : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith [mul_nonneg (by linarith : 0 ≤ (n : ℝ)) (by linarith : 0 ≤ (n : ℝ) - z.re)]
    · apply (norm_le_shift z (2 * (n : ℝ) + 1) (-1)).mpr
      rcases le_or_gt 0 n with hn | hn
      · have hk : 0 ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [mul_nonneg hk (by linarith : 0 ≤ (n : ℝ) + 1 - z.re)]
      · have hk : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : (n : ℝ) + 1 ≤ 0)
          (by linarith : (n : ℝ) - z.re ≤ 0)]
-- End of mobius_dirichlet_cell

end RicciFlow.GaussianSlabRigidity
