/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ChartBMO
import RicciFlow.CheegerNaber2015.PoissonHessian.CoordinateMoments
import Mathlib.Topology.TietzeExtension

/-! # Moment gain for each actual coordinate Hessian entry on the original chart -/

noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers Integral.L2
variable {n : ℕ}
local notation "Xn" => Coordinates n
local notation "Ib" => ModelIndex n
universe u

private theorem setAverage_congr_of_eqOn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) {u v : X → ℝ} (h : EqOn u v S) :
    (⨍ z in S, u z ∂μ) = ⨍ z in S, v z ∂μ :=
  setAverage_congr_fun hS (.of_forall fun _ hz => h hz)

/-- A chart function smooth only near the testing region suffices for John–Nirenberg. -/
theorem local_lintegral_rpow_of_bmo_and_mean {u : Xn → ℝ} {r q M A : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 ≤ A) (hq : 0 < q)
    (hu : ContinuousOn u (closedBall 0 (6 * r)))
    (hBMO : ∀ z : Xn, ∀ s : ℝ, 0 < s → closedBall z s ⊆ ball 0 (6 * r) →
      (⨍ w in ball z s, ‖u w - ⨍ y in ball z s, u y‖) ≤ M)
    (hm : ‖⨍ y in ball 0 r, u y‖ ≤ A) :
    (∫⁻ z in ball 0 r, ENNReal.ofReal (‖u z‖ ^ q)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ q * (oscillationMoment n q M + A ^ q)) *
        volume (ball (0 : Xn) r) := by
  let S := closedBall (0 : Xn) (6 * r)
  let v : C(S,ℝ) := ⟨S.domRestrict u,continuousOn_iff_continuous_domRestrict.mp hu⟩
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq (s := S) isClosed_closedBall v
  have he : EqOn F u S := fun z hz => congrArg (fun (f : C(S,ℝ)) => f ⟨z,hz⟩) hF
  have hsub : ball (0 : Xn) r ⊆ S := (ball_subset_ball (by linarith : r ≤ 6 * r)).trans
    ball_subset_closedBall
  have hl := setAverage_congr_of_eqOn (μ := volume) isOpen_ball.measurableSet (he.mono hsub)
  have hI := lintegral_rpow_of_bmo_and_mean hr hM hA hq F.continuous.measurable
    ((F.continuous.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set
      ball_subset_closedBall) (fun z s hs hzs => ?_) (hl ▸ hm)
  · rw [← setLIntegral_congr_fun isOpen_ball.measurableSet
      (fun z hz => congrArg (fun c : ℝ => ENNReal.ofReal (‖c‖^q)) (he (hsub hz)))]
    exact hI
  · have hz : ball z s ⊆ S := ball_subset_closedBall.trans (hzs.trans ball_subset_closedBall)
    have hme := setAverage_congr_of_eqOn (μ := volume) isOpen_ball.measurableSet (he.mono hz)
    rw [hme,setAverage_congr_of_eqOn isOpen_ball.measurableSet (fun w hw =>
      congrArg (fun b : ℝ => ‖b - ⨍ y in ball z s, u y‖) (he (hz hw)))]
    exact hBMO z s hs hzs

/-- Every positive power of each unmodified Euclidean Hessian entry has bounded mean on the
same coordinate ball. The choices are uniform across manifolds and functions. -/
theorem exists_unit_chart_coordinate_moments (hn : 2 ≤ n) (m : ℝ) {L R G q : ℝ}
    (hL : 0 ≤ L) (hR : 0 < R) (hR' : R ≤ 1 / 8) (hG : 0 ≤ G) (hq : 0 < q) :
    ∃ r C : ℝ, 0 < r ∧ 6 * r ≤ 1/2 ∧ L*(6 * r) ≤ 1/4 ∧ 0 ≤ C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Xn M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) {o : M}
      {φ : OpenPartialHomeomorph Xn M}, IsEllipticChart g m L o 1 φ →
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      ∀ F : compactlySupportedSmoothFunctions (𝓡 n) M, LocalPoissonControl g o F.val R G →
      ∀ i j : Ib, (∫⁻ z in ball 0 r, ENNReal.ofReal (|secondEntry (F.val ∘ φ) i j z| ^ q)) ≤
        ENNReal.ofReal C * volume (ball (0 : Xn) r) := by
  obtain ⟨r,M₀,A,hr,hr1,hrL,hM,hA,H⟩ := exists_unit_chart_hessian_bmo.{u} hn m hL hR hR' hG
  let C := (2 : ℝ) ^ q * (oscillationMoment n q M₀ + A ^ q)
  refine ⟨r,|C|,hr,hr1,hrL,abs_nonneg C,?_⟩
  intro M _ _ _ _ _ _ _ g hg o φ he hRic F hF i j
  obtain ⟨hB,hm⟩ := H g hg he hRic F hF i j
  have hc := continuousOn_secondEntry isOpen_ball (he.chart.contDiffOn_scalar_comp
    F.val.contMDiff.contMDiffOn) i j
  exact (local_lintegral_rpow_of_bmo_and_mean hr hM hA hq (hc.mono (closedBall_subset_ball
    (by linarith : 6 * r<1))) hB hm).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (le_abs_self C)) le_rfl)

end DifferentialGeometry.PoissonHessian
