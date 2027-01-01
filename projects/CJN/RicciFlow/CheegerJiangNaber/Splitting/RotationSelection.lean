/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.InnerProductSpace.FrameAlignment
import RicciFlow.CheegerJiangNaber.Splitting.AffineAlignment
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Rotation selection from the actual normalized gradient cross-Gram matrix.
This closes the algebraic selection and buffered analytic part of CJN
`sl:2` and `l:claim20` once the displayed mean normalization and cross-Gram
defect hold. It constructs both the Euclidean isometry and the actual mean
translation. Deriving the cross-Gram defect from neck nonsymmetry, removing
the exact normalization hypotheses, and the unbuffered source statement
remain separate. The final theorem retains n >= 2 and B(16R)-to-B(2R). -/

noncomputable section
open Matrix
namespace CheegerJiangNaber
open Bundle Manifold Set MeasureTheory WithLp
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Geometry.Connection
  Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Near-orthogonality of the actual normalized cross-Gram matrix selects
one Euclidean isometry and controls its actual coordinate gradient error.
No geometric nonsymmetry-to-cross-Gram implication is assumed proved. -/
theorem exists_rotation_gradient_energy_le_of_cross_gram_close
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M)
    {r ρ : ℝ} (hr : 0 < r) (hρ : r < ρ) {k : ℕ}
    (u v : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ) ∞ (u a) (riemannianBallOf g p ρ))
    (hv : ∀ a, ContMDiffOn I 𝓘(ℝ) ∞ (v a) (riemannianBallOf g p ρ))
    (hU : ∀ a, (∫ x, g.inner x (gradFun g (u a) x) (gradFun g (u a) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) = 1)
    (hV : ∀ a b, (∫ x, g.inner x (gradFun g (v a) x) (gradFun g (v b) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) = if a = b then 1 else 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : (k : ℝ) * ε ≤ 1 / 2) :
    let A : Matrix (Fin k) (Fin k) ℝ := fun a b =>
      ∫ x, g.inner x (gradFun g (u a) x) (gradFun g (v b) x)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]
    (∀ a b, |(A * Aᵀ) a b - if a = b then 1 else 0| ≤ ε) →
    ∃ O : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      let w : Fin k → M → ℝ := fun a x => (O (coordinateValue v x) - coordinateValue u x) a
      (∑ a, ∫ x, g.inner x (gradFun g (w a) x) (gradFun g (w a) x)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤
        (k : ℝ) * ε + (k : ℝ) ^ 2 *
          ((4 * (k : ℝ) ^ 3 *
            (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) * ε) ^ 2 := by
  dsimp only
  intro hcross
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p r
  let W := riemannianBallOf g p ρ
  let ν := μ[|U]
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hopen : IsOpen W := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hUopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hsub : riemannianClosedBallOf g p r ⊆ W := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (hr.trans hρ) |>.mpr hρ)
  have hUW : U ⊆ W := riemannianBallOf_mono g p hρ.le
  have hint {f h : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f W)
      (hh : ContMDiffOn I 𝓘(ℝ) ∞ h W) :
      Integrable (fun x => g.inner x (gradFun g f x) (gradFun g h x)) ν := by
    have hc := (contMDiffOn_inner_gradFun g hopen hf hh).continuousOn.mono hsub
    have hi : IntegrableOn (fun x => g.inner x (gradFun g f x) (gradFun g h x)) U μ :=
      (hc.integrableOn_compact (hg.closedEBall_isCompact p r) (μ := μ)).mono_set
        (fun x hx => (show riemannianEDistOf g p x < ENNReal.ofReal r from hx).le)
    simpa only [ν, ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hinner (x : M) (a b : TangentSpace I x) : inner ℝ a b = g.inner x a b := rfl
  obtain ⟨Q, hQ, henergy⟩ := InnerProductSpace.exists_orthogonal_averaged_frame_alignment
    (μ := ν) (fun a x => gradFun g (u a) x) (fun a x => gradFun g (v a) x)
    (fun a => hint (hu a) (hu a)) (fun a b => hint (hv a) (hv b))
    (fun a b => hint (hu a) (hv b)) hU hV hε hsmall hcross
  let O := Matrix.orthogonalToEuclideanIsometry Q hQ
  refine ⟨O, ?_⟩
  let w : Fin k → M → ℝ := fun a x => (O (coordinateValue v x) - coordinateValue u x) a
  have hw (a : Fin k) : w a = fun x => ∑ b, Q a b * v b x - u a x := by
    funext x
    rfl
  have hgrad (a : Fin k) (x : M) (hx : x ∈ U) :
      gradFun g (w a) x = (∑ b, Q a b • gradFun g (v b) x) - gradFun g (u a) x := by
    have hud (b : Fin k) : MDifferentiableAt I 𝓘(ℝ) (u b) x :=
      ((hu b).contMDiffAt (hopen.mem_nhds (hUW hx))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hvd (b : Fin k) : MDifferentiableAt I 𝓘(ℝ) (v b) x :=
      ((hv b).contMDiffAt (hopen.mem_nhds (hUW hx))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hsum : MDifferentiableAt I 𝓘(ℝ) (fun y => ∑ b, Q a b * v b y) x := by
      have hfun : (fun y => ∑ b, Q a b * v b y) = ∑ b, Q a b • v b := by
        funext y
        simp
      rw [hfun]
      exact MDifferentiableAt.sum (fun b _ => (hvd b).const_smul (Q a b))
    rw [hw, gradFun_sub g hsum (hud a), gradFun_matrix_rows g Q v hvd]
  have heq : (∑ a, ∫ x, g.inner x (gradFun g (w a) x) (gradFun g (w a) x) ∂ν) =
      ∑ a, ∫ x, ‖(∑ b, Q a b • gradFun g (v b) x) - gradFun g (u a) x‖ ^ 2 ∂ν := by
    apply Finset.sum_congr rfl
    intro a _
    apply integral_congr_ae
    exact ProbabilityTheory.ae_cond_of_forall_mem hUopen.measurableSet (fun x hx => by
      let t : TangentSpace I x := (∑ b, Q a b • gradFun g (v b) x) - gradFun g (u a) x
      have ht : g.inner x t t = ‖t‖ ^ 2 :=
        (hinner x t t).symm.trans (real_inner_self_eq_norm_sq t)
      exact (congrArg (fun z : TangentSpace I x => g.inner x z z) (hgrad a x hx)).trans ht)
  exact heq.trans_le henergy
end CheegerJiangNaber

namespace CheegerJiangNaber
open Bundle Manifold Set MeasureTheory WithLp
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Integral.Measure InnerProductSpace
open scoped Manifold ContDiff ENNReal ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized cross-Gram defect selects both the orthogonal
alignment and the mean translation. The explicit tolerance depends only on
ambient dimension, rank and the requested error. Geometric control of that
defect remains separate. -/
theorem exists_affine_alignment_of_cross_gram_close
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M)
    {κ R ε : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) (hscale : κ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    (hε : 0 < ε) {k : ℕ} {u v : Fin k → M → ℝ} {δu δv : ℝ}
    (hu : IsHarmonicSplittingOnBall g u p (16 * R) δu)
    (hv : IsHarmonicSplittingOnBall g v p (16 * R) δv)
    (hδu : δu ≤ 1) (hδv : δv ≤ 1)
    (hU : ∀ a, (∫ x, g.inner x (gradFun g (u a) x) (gradFun g (u a) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (12 * R)]) = 1)
    (hV : ∀ a b, (∫ x, g.inner x (gradFun g (v a) x) (gradFun g (v b) x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (12 * R)]) = if a = b then 1 else 0) :
    let A : Matrix (Fin k) (Fin k) ℝ := fun a b =>
      ∫ x, g.inner x (gradFun g (u a) x) (gradFun g (v b) x)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (12 * R)]
    (∀ a b, |(A * Aᵀ) a b - if a = b then 1 else 0| ≤
      orthogonalFrameTolerance k (affineAlignmentGradientThreshold (Module.finrank ℝ E) ε)) →
    ∃ O : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      let Z := toLp 2 (fun a => ∫ y, (O (coordinateValue v y) - coordinateValue u y) a
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (4 * R)])
      ∀ x ∈ riemannianBallOf g p (2 * R),
        ‖O (coordinateValue v x) - coordinateValue u x - Z‖ ≤ ε * R := by
  dsimp only
  intro hcross
  obtain ⟨htol, hsmall, hbudget⟩ := orthogonalFrameTolerance_spec k
    (affineAlignmentGradientThreshold_pos (Module.finrank ℝ E) hε)
  obtain ⟨O, henergy⟩ := exists_rotation_gradient_energy_le_of_cross_gram_close g hg p
    (by positivity : 0 < 12 * R) (by linarith : 12 * R < 16 * R) u v
    hu.smooth hv.smooth hU hV htol.le hsmall hcross
  refine ⟨O, ?_⟩
  exact affine_alignment_at_average_of_gradient_energy_le g hg hn p hκ hR hscale hRic hε
    hu hv hδu hδv O (henergy.trans hbudget)
end CheegerJiangNaber
