/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.HarmonicApproximation
import RicciFlow.CheegerNaber2015.PoissonHessian.HarmonicSlope

/-! # A Lipschitz estimate from successive harmonic replacements of bounded Poisson data -/

noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Integral.L2

def interiorSlopeFactor (n : ℕ) (R : ℝ) : ℝ :=
  harmonicSlopeFactor n / R + 8 * harmonicSlopeFactor n * barrierFactor n * R + 64 * barrierFactor n

theorem interiorSlopeFactor_nonneg (n : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ interiorSlopeFactor n R := by
  unfold interiorSlopeFactor
  positivity [harmonicSlopeFactor_nonneg n, (barrierFactor_pos n).le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]

/-- The oscillation of the original function between its center and any nearby point is
linear in distance. The successive harmonic increments have summable slopes. -/
theorem radial_poisson_slope (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (x y z : M) {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 4)
    (hfar : 6 * R ≤ (riemannianEDistOf g x z).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g x (30 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (f : compactlySupportedSmoothFunctions I M) (hbound : ∀ w, |f.val w| ≤ 1)
    (hΔ : ∀ w ∈ riemannianBallOf g x R, |laplacian (LeviCivita g) g f.val w| ≤ 1)
    (hd : 0 < (riemannianEDistOf g x y).toReal)
    (hsmall : 16 * (riemannianEDistOf g x y).toReal ≤ R) :
    |f.val x - f.val y| ≤ interiorSlopeFactor (Module.finrank ℝ E) R *
      (riemannianEDistOf g x y).toReal := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let d := (riemannianEDistOf g x y).toReal
  let A := barrierFactor (Module.finrank ℝ E)
  let C := harmonicSlopeFactor (Module.finrank ℝ E)
  have hA : 0 ≤ A := (barrierFactor_pos _).le
  have hC : 0 ≤ C := harmonicSlopeFactor_nonneg _
  let r (j : ℕ) := R * (1/2:ℝ)^j
  have hr (j : ℕ) : 0 < r j := mul_pos hR (pow_pos (by norm_num) _)
  have hr' (j : ℕ) : r j ≤ R := mul_le_of_le_one_right hR.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hs (j : ℕ) : r (j+1) = r j / 2 := by simp only [r,pow_succ]; ring
  have hr0 : r 0 = R := by simp [r]
  let B (j : ℕ) := riemannianBallOf g x (r j)
  have hB (j : ℕ) : IsOpen (B j) := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hsub (j : ℕ) : B (j+1) ⊆ B j := riemannianBallOf_mono g x (by rw [hs]; linarith [hr j])
  have hRicj (j : ℕ) : ricciBoundedBelowOn g (B j) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) :=
    fun w hw => hRic w (riemannianBallOf_mono g x (by linarith [hr' j] : r j ≤ 30*R) hw)
  have ha (j : ℕ) := exists_harmonic_uniform_approximation g hg hn x z (hr j) ((hr' j).trans hR')
    (by linarith [hr' j]) (fun w hw => hRic w (riemannianBallOf_mono g x
      (by linarith [hr' j] : 30*r j≤30*R) hw)) f hbound
    (fun w hw => hΔ w (riemannianBallOf_mono g x (hr' j) hw))
  choose b hb hh hbb he using ha
  have hdy (j : ℕ) (hy : 16*d ≤ r j) :
      |b j x - b j y| ≤ (C/R + 8*C*A*(R-r j))*d := by
    induction j with
    | zero =>
      have hb0 := radial_harmonic_slope g hg x y (hr 0) ((hr' 0).trans (by linarith)) zero_le_one
        hy (hRicj 0) (hb 0) (hh 0) (hbb 0)
      simpa only [hr0,sub_self,mul_zero,add_zero,mul_one,C,d] using hb0
    | succ j ih =>
      have hj : r (j+1) ≤ r j := by rw [hs]; linarith [hr j]
      let v (w : M) := b (j+1) w - b j w
      have hv : ContMDiffOn I 𝓘(ℝ) ∞ v (B (j+1)) := (hb _).sub ((hb j).mono (hsub j))
      have hvh (w : M) (hw : w ∈ B (j+1)) : laplacian (LeviCivita g) g v w = 0 := by
        rw [show v = _ from rfl,laplacian_sub_at_of_contMDiffAt (LeviCivita g) g
          ((hb _).contMDiffAt ((hB _).mem_nhds hw))
          ((hb j).contMDiffAt ((hB j).mem_nhds (hsub j hw))),hh _ w hw,hh j w (hsub j hw),sub_self]
      have hve (w : M) (hw : w ∈ B (j+1)) : |v w| ≤ 2*A*(r j)^2 := by
        have h₁ := he (j+1) w hw
        have h₂ := he j w (hsub j hw)
        have h₃ := abs_sub_le (b (j+1) w) (f.val w) (b j w)
        rw [abs_sub_comm (f.val w)] at h₃
        change |b (j+1) w-b j w| ≤ _
        nlinarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left
          (sq_le_sq₀ (hr _).le (hr _).le |>.mpr hj) hA]
      have hstep := radial_harmonic_slope g hg x y (hr (j+1)) ((hr' _).trans (by linarith))
        (show 0≤2*A*(r j)^2 by positivity) hy (hRicj _) hv hvh hve
      change |v x-v y| ≤ C*(2*A*(r j)^2)/r (j+1)*d at hstep
      have hcalc : C*(2*A*(r j)^2)/r (j+1) = 4*C*A*r j := by
        rw [hs]; field_simp [(hr j).ne']; ring
      rw [hcalc] at hstep
      have hI := ih (hy.trans hj)
      have hspl : b (j+1) x-b (j+1) y = (v x-v y) + (b j x-b j y) := by dsimp [v]; ring
      rw [hspl,hs]
      exact (abs_add_le _ _).trans ((add_le_add hstep hI).trans_eq (by ring))
  have hd' : 0 < d := hd
  have hp : 0 < 16*d/R := by positivity
  obtain ⟨j,hjlo,hjhi⟩ := exists_nat_pow_near_of_lt_one hp
    ((div_le_one hR).mpr hsmall) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hdj : 16*d ≤ r j := by
    simpa only [r,mul_comm R] using (div_le_iff₀ hR).mp hjhi
  have hjd : r j < 32*d := by
    have hlt := (lt_div_iff₀ hR).mp hjlo
    rw [pow_succ] at hlt
    dsimp only [r]
    linarith only [hlt]
  have hxB : x ∈ B j := by
    change riemannianEDistOf g x x < _
    rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (hr j)
  have hyB : y ∈ B j := (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g x y)).mpr
    (show d < r j by linarith)
  have he₁ := he j x hxB
  have he₂ := he j y hyB
  have hmain := hdy j hdj
  have hsub' := abs_sub_le (f.val x) (b j x) (f.val y)
  rw [abs_sub_comm (f.val x) (b j x)] at hsub'
  have hsub'' := abs_sub_le (b j x) (b j y) (f.val y)
  have hsq : (r j)^2 ≤ 32*d := by
    have hr1 : r j ≤ 1 := (hr' j).trans (by linarith)
    nlinarith only [mul_le_of_le_one_left (hr j).le hr1,hjd]
  change |f.val x-f.val y| ≤ (C/R+8*C*A*R+64*A)*d
  nlinarith only [he₁,he₂,hsub',hsub'',hmain,
    mul_le_mul_of_nonneg_left hsq hA,show 0 ≤ 8*C*A*r j*d by positivity]

end DifferentialGeometry.PoissonHessian
