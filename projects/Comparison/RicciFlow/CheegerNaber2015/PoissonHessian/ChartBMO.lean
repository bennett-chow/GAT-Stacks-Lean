/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.TestBalls
import RicciFlow.CheegerNaber2015.PoissonHessian.TerminalRemainder
import RicciFlow.CheegerNaber2015.PoissonHessian.ComparisonJetBounds

/-! # Bounded mean oscillation for the ordinary Hessian of the original Poisson solution -/

noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.L2

private theorem norm_setAverage_le_of_bounded_approximation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S) (h0 : μ S ≠ 0) (ht : μ S ≠ ⊤)
    {u b : X → ℝ} (hu : IntegrableOn u S μ) (hb : IntegrableOn b S μ) {A D : ℝ}
    (he : (⨍ z in S, ‖u z - b z‖ ∂μ) ≤ A) (hD : ∀ z ∈ S, |b z| ≤ D) :
    ‖⨍ z in S, u z ∂μ‖ ≤ A + D := by
  apply (norm_integral_le_integral_norm u).trans
  have h := setIntegral_mono_on hu.norm ((hu.sub hb).norm.add (integrableOn_const (C := D) ht))
    hS (fun z hz => ((norm_add_le (u z - b z) (b z)).trans
      (add_le_add le_rfl (hD z hz))) |> fun hh => by
        simpa only [sub_add_cancel,Pi.add_apply,Pi.sub_apply] using hh)
  have hh : (⨍ z in S, ‖u z‖ ∂μ) ≤ ⨍ z in S, ‖u z-b z‖ + D ∂μ := by
    simp only [setAverage_eq,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (measureReal_nonneg : 0 ≤ μ.real S))
  rw [setAverage_fun_add (hu.fun_sub hb).norm (integrableOn_const ht),setAverage_const h0 ht] at hh
  exact hh.trans (add_le_add he le_rfl)

universe u
variable {n : ℕ}
local notation "Xn" => Coordinates n
local notation "Ib" => ModelIndex n

/-- Uniform radius, bounded mean oscillation, and one bounded uncentered mean. Only actual
values, Laplacians, gradient bounds and exterior points are used as Poisson inputs. -/
theorem exists_unit_chart_hessian_bmo (hn : 2 ≤ n) (m : ℝ) {L R G : ℝ}
    (hL : 0 ≤ L) (hR : 0 < R) (hR' : R ≤ 1 / 8) (hG : 0 ≤ G) :
    ∃ r M₀ A₀ : ℝ, 0 < r ∧ 6*r ≤ 1/2 ∧ L*(6*r) ≤ 1/4 ∧ 0 < M₀ ∧ 0 ≤ A₀ ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Xn M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) {o : M}
      {φ : OpenPartialHomeomorph Xn M}, IsEllipticChart g m L o 1 φ →
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      ∀ F : compactlySupportedSmoothFunctions (𝓡 n) M, LocalPoissonControl g o F.val R G →
      ∀ i j : Ib, let u := secondEntry (F.val ∘ φ) i j
      (∀ a : Xn, ∀ s : ℝ, 0 < s → closedBall a s ⊆ ball 0 (6*r) →
        (⨍ z in ball a s, ‖u z - ⨍ w in ball a s, u w‖) ≤ M₀) ∧
        ‖⨍ z in ball 0 r, u z‖ ≤ A₀ := by
  let α := (1/2 : ℝ≥0)
  have hα : 0 < α := by norm_num [α]
  have hR1 : R ≤ 1 := by linarith
  obtain ⟨t,ht,ht₁,htL,K,H⟩ := exists_comparison_jet_bounds.{u} (n := n) (by omega) m hL
    hR hR1 hα (by norm_num [α])
  let r := coordinateTestRadius t R L
  have hr : 0 < r := coordinateTestRadius_pos ht hR hL
  obtain ⟨htest,hr₁,hLr⟩ := coordinateTestRadius_bounds ht (by linarith) hR hR1 hL
  change 12*r ≤ t*R at htest
  change 6*r ≤ 1/2 at hr₁
  change L*(6*r) ≤ 1/4 at hLr
  let d := 2/t
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let d₀ := R/r
  have hd₀ : 0 ≤ d₀ := div_nonneg hR.le hr.le
  let E := terminalMeanBound n m L G d
  let E₀ := terminalMeanBound n m L G d₀
  let D := summedOscillationBound n K α
  let M₀ := 1 + |2*(E+D)|
  let A₀ := |E₀ + K * modelBasisBound n ^ 2|
  refine ⟨r,M₀,A₀,hr,hr₁,hLr,by dsimp [M₀]; positivity,abs_nonneg _,?_⟩
  intro M _ _ _ _ _ _ _ g hg o φ he hRic F hF i k
  let u := secondEntry (F.val ∘ φ) i k
  have h6 : ball (0 : Xn) (6*r) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have hfU := he.chart.contDiffOn_scalar_comp F.val.contMDiff.contMDiffOn
  have hcu : ContinuousOn u (ball 0 1) := continuousOn_secondEntry isOpen_ball hfU i k
  have hgeo (z : Xn) (hz : z ∈ ball 0 (6*r)) : φ z ∈ riemannianBallOf g o (1/2) :=
    inner_chart_image_mem he (mem_ball_zero_iff.mp hz) (by linarith) hLr
  have hhalf := riemannianBallOf_mono g o (by norm_num : (1/2:ℝ) ≤ 1)
  have hdata (a : Xn) (ha : a ∈ ball 0 (6*r)) :
      Nonempty (ComparisonSequence g (φ a) F.val R) ∧
      ∀ y ∈ riemannianBallOf g (φ a) R,
        |F.val y - F.val (φ a)| ≤ G * (riemannianEDistOf g (φ a) y).toReal := by
    obtain ⟨y,hy⟩ := hF.exterior _ (hhalf (hgeo a ha))
    have h₂ := ball_subset_unit_of_inner_center (hgeo a ha) (by linarith : 2*R ≤ 1/2)
    refine ⟨exists_comparisonSequence hg hn (φ a) y hR hR' hy hRic F hF.size
      (fun z hz => hF.laplace z (h₂ hz)),?_⟩
    intro z hz
    have hzU := ball_subset_unit_of_inner_center (hgeo a ha) (by linarith : R ≤ 1/2) hz
    rw [abs_sub_comm]
    exact hF.lipschitz _ (hhalf (hgeo a ha)) z hzU
  have htestmean (a : Xn) {s : ℝ} (hs : 0 < s) (hsub : closedBall a s ⊆ ball 0 (6*r))
      (h : ComparisonSequence g (φ a) F.val R) (j : ℕ) (hsj : s ≤ t * comparisonRadius R j)
      {d' : ℝ} (hd' : 0 ≤ d') (hjs : comparisonRadius R j ≤ d'*s) :
      (⨍ z in ball a s, ‖u z - secondEntry (h.scalar j ∘ φ) i k z‖) ≤
        terminalMeanBound n m L G d' := by
    have ha := hsub (mem_closedBall_self hs.le)
    apply h.mean_secondEntry_error_le hg hn hR hR1 hRic he F.val.contMDiff hG (hdata a ha).2
      j hs hd' hjs (hsub.trans h6) _ _ i k
    · intro x hx
      apply chart_test_mem_quarter he (h6 ha) (h6 (hsub (ball_subset_closedBall hx))) hx
        (comparisonRadius_pos hR j) hsj htL
    · intro x hx
      exact hF.gradient _ (hhalf (hgeo x (hsub (ball_subset_closedBall hx))))
  constructor
  · intro a s hs hsub
    have ha := hsub (mem_closedBall_self hs.le)
    have ha' : ‖a‖ ≤ 1/2 := (mem_ball_zero_iff.mp ha).le.trans hr₁
    have hs' := test_radius_le (by omega : 0<n) hs.le hsub
    obtain ⟨j,hsj,hjs⟩ := exists_comparisonRadius hR ht hs (by linarith)
    obtain ⟨h⟩ := (hdata a ha).1
    let v := secondEntry (h.scalar j ∘ φ) i k
    have hv := he.chart.contDiffOn_scalar_comp (h.smooth j).contMDiffOn
    obtain ⟨hbase,hinc⟩ := H g hg he hRic a ha' F.val h
    have he₁ := htestmean a hs hsub h j hsj hd hjs.le
    have hos := setAverage_oscillation_of_approximation
      (((hcu.mono (hsub.trans h6)).integrableOn_compact (isCompact_closedBall ..)).mono_set
        ball_subset_closedBall) isOpen_ball.measurableSet (measure_ball_pos volume a hs).ne'
      measure_ball_lt_top.ne v ((((continuousOn_secondEntry isOpen_ball hv i k).mono
        (hsub.trans h6)).integrableOn_compact (isCompact_closedBall ..)).mono_set
        ball_subset_closedBall)
      (v a) he₁ (fun x hx => h.secondEntry_oscillation he hR ha' ht (by linarith) hα (j := j)
        hsj hbase hinc (ball_subset_closedBall hx) (h6 (hsub (ball_subset_closedBall hx))) i k)
    apply hos.trans
    exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  · have hsub : closedBall (0 : Xn) r ⊆ ball 0 (6*r) := closedBall_subset_ball (by linarith)
    obtain ⟨h⟩ := (hdata 0 (mem_ball_self (by linarith))).1
    obtain ⟨hbase,_⟩ := H g hg he hRic 0 (by norm_num) F.val h
    have H₀ := htestmean 0 hr hsub h 0 (by rw [comparisonRadius_zero]; linarith) hd₀
      (by rw [comparisonRadius_zero]; dsimp [d₀]; field_simp; exact le_rfl)
    have hv := he.chart.contDiffOn_scalar_comp (h.smooth 0).contMDiffOn
    apply (norm_setAverage_le_of_bounded_approximation isOpen_ball.measurableSet
      (measure_ball_pos volume (0 : Xn) hr).ne' measure_ball_lt_top.ne
      (((hcu.mono (hsub.trans h6)).integrableOn_compact (isCompact_closedBall ..)).mono_set
        ball_subset_closedBall) ((((continuousOn_secondEntry isOpen_ball hv i k).mono
          (hsub.trans h6)).integrableOn_compact (isCompact_closedBall ..)).mono_set
        ball_subset_closedBall)
      H₀ (fun z hz => (abs_bilinear_entry_le _ i k).trans (mul_le_mul_of_nonneg_right
        (hbase z (closedBall_subset_closedBall (by linarith : r ≤ t*R) (ball_subset_closedBall hz)))
        (sq_nonneg _)))).trans (le_abs_self _)

end DifferentialGeometry.PoissonHessian
