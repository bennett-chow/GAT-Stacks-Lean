/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.DyadicSlope
import RicciFlow.CheegerNaber2015.PoissonHessian.ExteriorAnchor
import RicciFlow.CheegerNaber2015.PoissonHessian.LocalDatum
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound

/-! # The interior gradient estimate (7.23) for bounded variable Poisson forcing -/

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Integral.Measure Integral.L2

def gradientFactor (n : ℕ) (v : ℝ) : ℝ :=
  let R := anchorRadius n v
  max (interiorSlopeFactor n R) (32 / R)

theorem gradientFactor_pos (n : ℕ) {v : ℝ} (hv : 0 < v) : 0 < gradientFactor n v :=
  (div_pos (by norm_num) (anchorRadius_pos n hv)).trans_le (le_max_right _ _)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle (𝓡 n) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original bounded Poisson solution is intrinsically Lipschitz on the open ball
of radius seven fourths. In particular its actual Riemannian gradient obeys (7.23). -/
theorem poisson_interior_lipschitz_and_gradient (hn : 2 ≤ n) (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g) (p : M) {v : ℝ} (hv : 0 < v)
    (hvol : v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1))
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p 2) (-((n - 1 : ℕ) : ℝ)))
    {u : M → ℝ} (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ u (riemannianBallOf g p 2))
    (hu₀ : ∀ x ∈ riemannianBallOf g p 2, |u x| ≤ 1)
    (hΔ : ∀ x ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g u x| ≤ 1) :
    (∀ x ∈ riemannianBallOf g p (7 / 4), ∀ y ∈ riemannianBallOf g p (7 / 4),
      |u x - u y| ≤ gradientFactor n v * (riemannianEDistOf g x y).toReal) ∧
    ∀ x ∈ riemannianBallOf g p (7 / 4), Real.sqrt (normGradSqFun g u x) ≤ gradientFactor n v := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
  let K := riemannianClosedBallOf g p (15/8)
  let U := riemannianBallOf g p 2
  let V := riemannianBallOf g p (7 / 4)
  let R := anchorRadius n v
  have hR : 0 < R := anchorRadius_pos n hv
  have hR' : R ≤ 1/240 := anchorRadius_le _ _
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hV : IsOpen V := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hKU : K ⊆ U := fun x hx =>
    (show riemannianEDistOf g p x ≤ ENNReal.ofReal (15/8) from hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<2)).mpr (by norm_num))
  have hVK : V ⊆ K := fun x hx =>
    (show riemannianEDistOf g p x < ENNReal.ofReal (7 / 4) from hx).le.trans
      (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨F,hFb,hFu⟩ := exists_bounded_compact_smooth_datum (hg.closedEBall_isCompact p (15/8))
    hU hKU hu zero_le_one hu₀
  let C : ℝ≥0 := ⟨gradientFactor n v,(gradientFactor_pos n hv).le⟩
  have hLip (x : M) (hx : x ∈ V) (y : M) (hy : y ∈ V) : |u x - u y| ≤ (C:ℝ)*dist x y := by
    rcases eq_or_ne x y with rfl|hne
    · simp
    have hd : 0 < dist x y := dist_pos.mpr hne
    by_cases hsmall : 16 * dist x y ≤ R
    · obtain ⟨z,hz⟩ := exists_exterior_anchor (by omega) g hg p hv hvol hRic hx
      have hpx : dist p x < 7 / 4 := ENNReal.toReal_lt_of_lt_ofReal hx
      have hbuffer (w : M) (hw : w ∈ riemannianBallOf g x (30 * R)) : w ∈ K := by
        have hxw : dist x w < 30*R := ENNReal.toReal_lt_of_lt_ofReal hw
        change riemannianEDistOf g p w ≤ ENNReal.ofReal (15/8)
        exact ((ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p w)).mpr
          (show dist p w < 15/8 by linarith only [hpx,hxw,hR',dist_triangle p x w])).le
      have hsmallR := riemannianBallOf_mono g x (by linarith : R ≤ 30*R)
      have hFΔ (w : M) (hw : w ∈ riemannianBallOf g x R) :
          |laplacian (LeviCivita g) g F.val w| ≤ 1 := by
        have hwK := hbuffer w (hsmallR hw)
        rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g F.val.contMDiff.contMDiffAt
          (hu.contMDiffAt (hU.mem_nhds (hKU hwK))) (hFu w hwK)]
        exact hΔ w (hKU hwK)
      have hRlocal : ricciBoundedBelowOn g (riemannianBallOf g x (30 * R))
          (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 : ℕ) : ℝ)) := by
        simpa only [finrank_euclideanSpace_fin] using
          (show ricciBoundedBelowOn g (riemannianBallOf g x (30 * R)) (-((n-1:ℕ):ℝ)) from
            fun w hw => hRic w (hKU (hbuffer w hw)))
      have hh := radial_poisson_slope g hg (by simpa only [finrank_euclideanSpace_fin] using hn)
        x y z hR (by linarith) hz hRlocal F hFb hFΔ hd hsmall
      rw [finrank_euclideanSpace_fin,(hFu x (hVK hx)).self_of_nhds,
        (hFu y (hVK hy)).self_of_nhds] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
    · have hd' : 2 ≤ (32 / R)*dist x y := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hR]; linarith
      exact (abs_sub _ _).trans ((add_le_add (hu₀ x (hKU (hVK hx))) (hu₀ y (hKU (hVK hy)))).trans
        (by norm_num; exact hd'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)))
  refine ⟨hLip,?_⟩
  have hVlip : LipschitzOnWith C u V := lipschitzOnWith_iff_dist_le_mul.mpr
    (fun _ hx _ hy => by simpa only [Real.dist_eq] using hLip _ hx _ hy)
  obtain ⟨b,hb,he⟩ := hVlip.extend_real
  intro x hx
  have heq : u =ᶠ[𝓝 x] b := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact he hy
  have hgrad : gradFun g u x = gradFun g b x := by
    rw [gradFun_def,gradFun_def,heq.mfderiv_eq]
    rfl
  change Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)) ≤ _
  rw [hgrad]
  exact grad_norm_le_lip_all g hb

end DifferentialGeometry.PoissonHessian
