/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MetricL2Sup
import RicciFlow.Analysis.Estimates.VectorPoincare
import RicciFlow.CheegerJiangNaber.Splitting.DistanceUpper

/-! Buffered affine alignment from small actual gradient energy.
The orthogonal alignment is an explicit input. The translation is constructed
from normalized coordinate averages, and the threshold is independent of
rank and geometry. The final result uses maps on B(16R) and concludes on
B(2R), in ambient dimension at least two. This closes a buffered analytic
step of CJN `l:claim20`; selection of the rotation and the full-ball source
statement are not proved here. -/

noncomputable section
open Bundle Manifold Set MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Integral.Measure RicciFlow.Analysis.Estimates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Squared affine error for two original splitting maps upgrades to uniform
error on an interior ball. The given orthogonal alignment is retained. -/
theorem affine_alignment_of_average_sq_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M)
    {κ R ε : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) (hscale : κ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    (hε : 0 < ε) {k : ℕ} {u v : Fin k → M → ℝ} {S δu δv : ℝ}
    (hu : IsHarmonicSplittingOnBall g u p S δu)
    (hv : IsHarmonicSplittingOnBall g v p S δv) (hδu : δu ≤ 1) (hδv : δv ≤ 1)
    (hbuffer : 8 * R ≤ S)
    (O : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (Z : EuclideanSpace ℝ (Fin k))
    (hsmall : (∫ x, ‖O (coordinateValue v x) - coordinateValue u x - Z‖ ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (4 * R)]) ≤
        localL2SupThreshold (Module.finrank ℝ E) 4 ε * R ^ 2) :
    ∀ x ∈ riemannianBallOf g p (2 * R),
      ‖O (coordinateValue v x) - coordinateValue u x - Z‖ ≤ ε * R := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let f := fun x => O (coordinateValue v x) - coordinateValue u x
  have hball (r : ℝ) : riemannianBallOf g p r = Metric.ball p r := by
    ext z
    change edist p z < ENNReal.ofReal r ↔ dist z p < r
    rw [edist_lt_ofReal, dist_comm]
  have hcont : ContinuousOn f (riemannianBallOf g p S) :=
    (O.continuous.comp_continuousOn (contMDiffOn_coordinateValue hv.smooth).continuousOn).sub
      (contMDiffOn_coordinateValue hu.smooth).continuousOn
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hclosed : riemannianClosedBallOf g p (4 * R) ⊆ riemannianBallOf g p S := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < S) |>.mpr (by linarith))
  have hi : IntegrableOn (fun x => dist (f x) Z ^ 2) (riemannianBallOf g p (4 * R)) μ := by
    have hc : ContinuousOn (fun x => dist (f x) Z ^ 2)
        (riemannianClosedBallOf g p (4 * R)) := by
      intro x hx
      exact (((hcont.mono hclosed) x hx).dist continuousWithinAt_const).pow 2
    exact (hc.integrableOn_compact (hg.closedEBall_isCompact p (4 * R)) (μ := μ)).mono_set
      (fun x hx => (show riemannianEDistOf g p x < ENNReal.ofReal (4 * R) from hx).le)
  apply dist_le_of_average_sq_le_of_lipschitzOnWith g hg p hκ hR hscale hRic
    (by norm_num : (0 : ℝ) ≤ 4) hε f Z hi
    (by simpa only [f, dist_eq_norm] using hsmall)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : x ∈ Metric.ball p (S / 2) := by
    rw [← hball]
    exact riemannianBallOf_mono g p (by linarith : 3 * R ≤ S / 2) hx
  have hy' : y ∈ Metric.ball p (S / 2) := by
    rw [← hball]
    exact riemannianBallOf_mono g p (by linarith : 3 * R ≤ S / 2) hy
  have hu' := hu.dist_coordinateValue_le hg hδu x hx' y hy'
  have hv' := hv.dist_coordinateValue_le hg hδv x hx' y hy'
  calc
    dist (f x) (f y) =
        ‖(O (coordinateValue v x) - O (coordinateValue v y)) -
          (coordinateValue u x - coordinateValue u y)‖ := by
      rw [dist_eq_norm]
      congr 1
      dsimp [f]
      abel
    _ ≤ ‖O (coordinateValue v x) - O (coordinateValue v y)‖ +
        ‖coordinateValue u x - coordinateValue u y‖ := norm_sub_le _ _
    _ = dist (coordinateValue v x) (coordinateValue v y) +
        dist (coordinateValue u x) (coordinateValue u y) := by
      rw [← dist_eq_norm, ← dist_eq_norm, O.dist_map]
    _ ≤ (1 + 1) * dist x y + (1 + 1) * dist x y := add_le_add hv' hu'
    _ = (Real.toNNReal 4 : ℝ) * dist x y := by norm_num; ring
end CheegerJiangNaber

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Integral.Measure RicciFlow.Analysis.Estimates

/-- A dimension-only gradient-energy threshold for the affine comparison
on the displayed buffered balls. -/
def affineAlignmentGradientThreshold (n : ℕ) (ε : ℝ) : ℝ :=
  localL2SupThreshold n 4 ε / (16 * normalizedL2PoincareConstant n 4)

/-- The explicit affine comparison threshold is strictly positive. -/
theorem affineAlignmentGradientThreshold_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < affineAlignmentGradientThreshold n ε :=
  div_pos (localL2SupThreshold_pos n (by norm_num) hε)
    (mul_pos (by norm_num) (normalizedL2PoincareConstant_pos n 4))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Small actual gradient energy after a specified orthogonal alignment
produces uniform affine alignment, with translation the normalized coordinate
average. Both maps retain their original coordinates. -/
theorem affine_alignment_at_average_of_gradient_energy_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M)
    {κ R ε : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) (hscale : κ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    (hε : 0 < ε) {k : ℕ} {u v : Fin k → M → ℝ} {δu δv : ℝ}
    (hu : IsHarmonicSplittingOnBall g u p (16 * R) δu)
    (hv : IsHarmonicSplittingOnBall g v p (16 * R) δv)
    (hδu : δu ≤ 1) (hδv : δv ≤ 1)
    (O : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    let w : Fin k → M → ℝ := fun a x =>
      (O (coordinateValue v x) - coordinateValue u x) a
    (∑ a, ∫ y, g.inner y (gradFun g (w a) y) (gradFun g (w a) y)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (12 * R)]) ≤
        affineAlignmentGradientThreshold (Module.finrank ℝ E) ε →
    let Z : EuclideanSpace ℝ (Fin k) := toLp 2 (fun a => ∫ y, w a y
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (4 * R)])
    ∀ x ∈ riemannianBallOf g p (2 * R),
      ‖O (coordinateValue v x) - coordinateValue u x - Z‖ ≤ ε * R := by
  dsimp only
  intro hgrad
  let w : Fin k → M → ℝ := fun a x =>
    (O (coordinateValue v x) - coordinateValue u x) a
  let Z : EuclideanSpace ℝ (Fin k) := toLp 2 (fun a => ∫ y, w a y
    ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (4 * R)])
  have hu1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 (coordinateValue u)
      (riemannianBallOf g p (16 * R)) :=
    contMDiffOn_coordinateValue (fun a => (hu.smooth a).of_le (by simp))
  have hv1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 (coordinateValue v)
      (riemannianBallOf g p (16 * R)) :=
    contMDiffOn_coordinateValue (fun a => (hv.smooth a).of_le (by simp))
  have hwmap : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1
      (fun x => O (coordinateValue v x) - coordinateValue u x)
      (riemannianBallOf g p (16 * R)) :=
    (O.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp_contMDiffOn hv1).sub hu1
  have hw (a : Fin k) : ContMDiffOn I 𝓘(ℝ) 1 (w a) (riemannianBallOf g p (16 * R)) :=
    (PiLp.proj 2 (fun _ : Fin k => ℝ) a).contMDiff.comp_contMDiffOn hwmap
  have hp := integral_cond_norm_sub_average_sq_le_uniform_gradient g hg hn p hκ
    (by positivity : 0 < 4 * R) (by linarith : 3 * (4 * R) < 16 * R)
    (by nlinarith : κ * (4 * R) ≤ 4) hRic hw
  have hC := normalizedL2PoincareConstant_pos (Module.finrank ℝ E) 4
  have hs : (∫ x, ‖O (coordinateValue v x) - coordinateValue u x - Z‖ ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (4 * R)]) ≤
      localL2SupThreshold (Module.finrank ℝ E) 4 ε * R ^ 2 := by
    change (∫ x, ‖toLp 2 (fun a => w a x - ∫ y, w a y
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (4 * R)])‖ ^ 2
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (4 * R)]) ≤ _
    apply hp.trans
    rw [show 3 * (4 * R) = 12 * R by ring]
    apply (mul_le_mul_of_nonneg_left hgrad (by positivity)).trans_eq
    unfold affineAlignmentGradientThreshold
    have hc := (normalizedL2PoincareConstant_pos (Module.finrank ℝ E) 4).ne'
    field_simp
    ring
  exact affine_alignment_of_average_sq_le g hg p hκ hR hscale hRic hε hu hv hδu hδv
    (by linarith : 8 * R ≤ 16 * R) O Z hs
end CheegerJiangNaber
