/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ComparisonSequence
import RicciFlow.CheegerNaber2015.PoissonHessian.ChartEnergy

/-! # Coordinate mean error of the terminal approximation on the actual test ball -/

noncomputable section
open Set Metric Manifold Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure HarmonicRadius Tensor0SBundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle (𝓡 n) M)] {g : SmoothRiemannianMetric (𝓡 n) M}
    {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M} {a : Coordinates n} {m L : ℝ}
    {f : M → ℝ} {R : ℝ}
local notation "Xn" => Coordinates n
local notation "Ib" => ModelIndex n
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def comparisonSlope (n : ℕ) (G : ℝ) := harmonicSlopeFactor n * (smoothReplacementFactor n + G)

omit [T2Space (TangentBundle (𝓡 n) M)] in
theorem ComparisonSequence.gradient_le (h : ComparisonSequence g (φ a) f R)
    (hg : RiemannianMetricComplete g) (hn : 0 < n) (hR : 0 < R) (hR' : R ≤ 1)
    (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ))) {G : ℝ} (hG : 0 ≤ G)
    (hLip : ∀ y ∈ riemannianBallOf g (φ a) R,
      |f y - f (φ a)| ≤ G * (riemannianEDistOf g (φ a) y).toReal) (j : ℕ) {y : M}
    (hy : y ∈ riemannianClosedBallOf g (φ a) (comparisonRadius R j / 4)) :
    Real.sqrt (normGradSqFun g (h.scalar j) y) ≤ comparisonSlope n G := by
  have hdim : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by simpa only [hdim] using hn.ne'⟩
  let c := comparisonRadius R j
  have hc : 0 < c := comparisonRadius_pos hR j
  have hcR : c ≤ R := comparisonRadius_le hR.le j
  have hA : 0 ≤ smoothReplacementFactor n := mul_nonneg (by norm_num) (barrierFactor_pos n).le
  have hbound (x : M) (hx : x ∈ riemannianBallOf g (φ a) c) :
      |h.scalar j x - f (φ a)| ≤ (smoothReplacementFactor n + G) * c := by
    have hxR := riemannianBallOf_mono g (φ a) hcR hx
    have hdist : (riemannianEDistOf g (φ a) x).toReal ≤ c := (ENNReal.toReal_lt_of_lt_ofReal hx).le
    apply (abs_sub_le _ (f x) _).trans ((add_le_add (h.error j x hx) (hLip _ hxR)).trans ?_)
    change smoothReplacementFactor n * c^2 + G * _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hdist hG,mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hc.le (hcR.trans hR')) hA]
  have H := sqrt_gradient_le_of_harmonic_height hg (φ a) hc (hcR.trans hR') (add_nonneg hA hG)
    (h.smooth j).contMDiffOn (h.harmonic j) hbound
    (fun z _ => by simpa only [hdim] using hRic z) hy
  simpa only [hdim,comparisonSlope] using H

def terminalMeanBound (n : ℕ) (m L G d : ℝ) :=
  let H := smoothReplacementEnergy n * (Real.exp (n - 1 : ℕ) * d ^ n) / m ^ n
  coordinateMetricBound n L * (1+H) +
    chartHessianDrift n m 1 * (coordinateSlope n L G + coordinateSlope n L (comparisonSlope n G))

/-- A finite comparison radius comparable to the test radius gives an absolute mean error.
The height and covariance estimates here come from the chosen harmonic replacement. -/
theorem ComparisonSequence.mean_secondEntry_error_le (h : ComparisonSequence g (φ a) f R)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ n) (hR : 0 < R) (hR' : R ≤ 1)
    (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ))) (he : IsEllipticChart g m L o 1 φ)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) {G : ℝ} (hG : 0 ≤ G)
    (hLip : ∀ y ∈ riemannianBallOf g (φ a) R,
      |f y - f (φ a)| ≤ G * (riemannianEDistOf g (φ a) y).toReal)
    (j : ℕ) {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hcomp : comparisonRadius R j ≤ d * s)
    (hU : closedBall a s ⊆ ball 0 1)
    (hball : ∀ x ∈ ball a s, φ x ∈ riemannianClosedBallOf g (φ a) (comparisonRadius R j / 4))
    (hgrad : ∀ x ∈ ball a s, Real.sqrt (normGradSqFun g f (φ x)) ≤ G) (i k : Ib) :
    (⨍ z in ball a s, ‖secondEntry (f ∘ φ) i k z - secondEntry (h.scalar j ∘ φ) i k z‖) ≤
      terminalMeanBound n m L G d := by
  let c := comparisonRadius R j
  let b := h.scalar j
  let w (x : M) := f x - b x
  let S := ball a s
  let B := riemannianBallOf g (φ a) (c/2)
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let Hg (x : M) := normSq0S g x 2 (hessTensorAt g w x)
  let E := smoothReplacementEnergy n
  let V := Real.exp (n - 1 : ℕ) * d ^ n
  let P := coordinateMetricBound n L
  let J := chartHessianDrift n m 1 *
    (coordinateSlope n L G + coordinateSlope n L (comparisonSlope n G))
  have hn' : 0 < n := by omega
  have hdim : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by simpa only [hdim] using hn'.ne'⟩
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc : 0 < c := comparisonRadius_pos hR _
  have hc1 : c ≤ 1 := (comparisonRadius_le hR.le j).trans hR'
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w := hf.sub (h.smooth j)
  have hHg : Continuous Hg := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hw.contMDiffOn (mem_univ x)
  have hNN (x : M) : 0 ≤ Hg x := normSq0S_nonneg g x 2 _
  have hB := riemannianBall_volume_ne_zero_ne_top g hg (φ a) (show 0 < c/2 by positivity)
  have hBU : B ⊆ riemannianClosedBallOf g (φ a) (c/2) :=
    fun x hx => (show riemannianEDistOf g (φ a) x < _ from hx).le
  have hi : IntegrableOn Hg B μ := (hHg.continuousOn.integrableOn_compact
    (hg.closedEBall_isCompact _ _)).mono_set hBU
  have hIE := lintegral_le_of_mean_le μ B hi (.of_forall hNN) hB.1 hB.2 (h.energy j)
  have hsub (z : Xn) (hz : z ∈ S) := hU (ball_subset_closedBall hz)
  have hinc : φ '' S ⊆ B := by
    rintro _ ⟨z,hz,rfl⟩
    exact (show riemannianEDistOf g (φ a) (φ z) ≤ ENNReal.ofReal (c/4) from hball _ hz).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < c/2)).mpr (by linarith))
  have hE : 0 ≤ E := mul_nonneg (sq_nonneg _) (subquadraticFactor_pos hn').le
  have hV : 0 ≤ V := mul_nonneg (Real.exp_pos _).le (pow_nonneg hd _)
  have hP : 0 ≤ P := sq_nonneg _
  have himg : ContinuousOn φ (closedBall a s) := he.chart.smooth.continuousOn.mono hU
  have hiHg : IntegrableOn (Hg ∘ φ) S volume :=
    ((hHg.comp_continuousOn himg).integrableOn_compact (isCompact_closedBall ..)).mono_set
      ball_subset_closedBall
  have hmean := chart_mean_le_of_intrinsic_lintegral he hs hsub hinc Hg hHg hNN hE hV
    (intrinsic_volume_le_euclidean_ball hn' hg hRic (φ a) a (by positivity) (by linarith)
      hs hd (by change c ≤ d*s at hcomp; linarith)) hIE hiHg
  let F (z : Xn) := ‖secondEntry (f ∘ φ) i k z - secondEntry (b ∘ φ) i k z‖
  have hcf := he.chart.contDiffOn_scalar_comp hf.contMDiffOn
  have hcb := he.chart.contDiffOn_scalar_comp (h.smooth j).contMDiffOn
  have hiF : IntegrableOn F S volume := ((((continuousOn_secondEntry isOpen_ball hcf i k).sub
    (continuousOn_secondEntry isOpen_ball hcb i k)).norm.mono hU).integrableOn_compact
      (isCompact_closedBall ..)).mono_set ball_subset_closedBall
  have hSf : volume S ≠ ⊤ := measure_ball_lt_top.ne
  have hS0 : volume S ≠ 0 := (measure_ball_pos volume a hs).ne'
  have hcst (b : ℝ) : IntegrableOn (fun _ : Xn => b) S volume := integrableOn_const hSf
  have hmon := setIntegral_mono_on hiF (((hcst 1).add hiHg).const_mul P |>.add (hcst J))
    isOpen_ball.measurableSet (fun z hz => show F z ≤ P*(1+Hg (φ z))+J by
      have hzU := hsub z hz
      let z' : coordinateBall n 1 := ⟨z,hzU⟩
      have hzH := abs_secondEntry_le_intrinsic he hw.contMDiffOn z' i k
      have hdiff : secondEntry (w ∘ φ) i k z = secondEntry (f ∘ φ) i k z -
          secondEntry (b ∘ φ) i k z := secondEntry_sub_on isOpen_ball hcf hcb hzU i k
      change |secondEntry (f ∘ φ) i k z - secondEntry (b ∘ φ) i k z| ≤ _
      rw [← hdiff]
      apply hzH.trans (add_le_add (mul_le_mul_of_nonneg_left _ hP)
        (mul_le_mul_of_nonneg_left _ (chartHessianDrift_nonneg n m zero_lt_one)))
      · nlinarith [Real.sq_sqrt (hNN (φ z)),sq_nonneg (Real.sqrt (Hg (φ z))-1)]
      · have hder := fderiv_fun_sub ((hcf.contDiffAt (isOpen_ball.mem_nhds hzU)).differentiableAt
          (by simp)) ((hcb.contDiffAt (isOpen_ball.mem_nhds hzU)).differentiableAt (by simp))
        change ‖fderiv ℝ (fun x => (f ∘ φ) x - (b ∘ φ) x) z‖ ≤ _
        rw [hder]
        exact (norm_sub_le _ _).trans (add_le_add (norm_fderiv_comp_le he hf.contMDiffOn z'
          (hgrad _ hz)) (norm_fderiv_comp_le he (h.smooth j).contMDiffOn z'
            (h.gradient_le hg hn' hR hR' hRic hG hLip j (hball _ hz)))))
  have hh : (⨍ z in S, F z) ≤ ⨍ z in S, P*(1+(Hg ∘ φ) z) + J := by
    simp only [setAverage_eq,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hmon (inv_nonneg.mpr (measureReal_nonneg : 0 ≤ volume.real S))
  rw [setAverage_fun_add (((hcst 1).fun_add hiHg).const_mul P) (hcst J),
    setAverage_const hS0 hSf,average_const_mul,setAverage_fun_add (hcst 1) hiHg,
    setAverage_const hS0 hSf] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmean) hP) le_rfl)

end DifferentialGeometry.PoissonHessian
