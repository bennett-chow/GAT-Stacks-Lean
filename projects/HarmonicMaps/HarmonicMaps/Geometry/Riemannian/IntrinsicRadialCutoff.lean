/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.RadialProfiles
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow
import HarmonicMaps.Analysis.Calculus.FiniteSubpartition
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Physical radial cutoffs and their finite subpartition

One fixed real bump is applied to the actual half squared distance on its
smooth normal window and extended by zero. The plateau and support radii
are `3*r` and `4*r`. The same finite physical family is normalized once,
before any normal-chart pullback is chosen.
-/

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian

private def physicalRadialProfile : ContDiffBump (0 : ℝ) :=
  ⟨9 / 32, 1 / 2, by norm_num, by norm_num⟩

private theorem physicalRadialProfile_zero {t : ℝ} (ht : 1 / 2 ≤ t) :
    physicalRadialProfile t = 0 := by
  apply physicalRadialProfile.zero_of_le_dist
  change (1 / 2 : ℝ) ≤ dist t 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith : 0 ≤ t)]
  exact ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The original physical bump, with plateau radius `3*r` and support radius
`4*r`, uses an actual smoothness window of radius `2*ρ`. -/
def intrinsicRadialCutoff (g : SmoothRiemannianMetric I M) (x : M)
    (ρ r : ℝ) : M → ℝ :=
  (riemannianBallOf g x (2 * ρ)).indicator
    (fun q => physicalRadialProfile
      (((1 / 2 : ℝ) * (riemannianEDistOf g x q).toReal ^ 2) / (4 * r) ^ 2))

/-- One universal constant bounds the metric gradient of every actual radial
bump. Its center, geometry and physical scale are chosen afterwards. -/
theorem exists_intrinsicRadialCutoff_uniform_bounds :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ},
        0 ≤ K → 0 < ι →
        (∀ y ∈ riemannianBallOf g p (3 / 2),
          ENNReal.ofReal ι ≤ framedInjRadius g y) →
        (∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
          LinearIndependent ℝ ![v, w] →
            |DifferentialGeometry.Geometry.Riemannian.sectionalCurvature g y v w| ≤ K ^ 2) →
        let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
        ∀ r : ℝ, 0 < r → r ≤ ρ / 4 →
        ∀ x ∈ riemannianBallOf g p (3 / 2),
          ContMDiff I 𝓘(ℝ) ∞ (intrinsicRadialCutoff g x ρ r) ∧
          HasCompactSupport (intrinsicRadialCutoff g x ρ r) ∧
          tsupport (intrinsicRadialCutoff g x ρ r) ⊆
            riemannianClosedBallOf g x (4 * r) ∧
          (∀ q, intrinsicRadialCutoff g x ρ r q ∈ Icc (0 : ℝ) 1) ∧
          (∀ q ∈ riemannianClosedBallOf g x (3 * r),
            intrinsicRadialCutoff g x ρ r q = 1) ∧
          ∀ q, r * Real.sqrt (g.inner q
            (gradFun g (intrinsicRadialCutoff g x ρ r) q)
            (gradFun g (intrinsicRadialCutoff g x ρ r) q)) ≤ C := by
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    physicalRadialProfile.hasCompactSupport
    (physicalRadialProfile.contDiff (n := (⊤ : ℕ∞))) (by simp)
  have hder (t : ℝ) : |deriv (physicalRadialProfile : ℝ → ℝ) t| ≤ (B : ℝ) := by
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hB (x₀ := t)
  refine ⟨(B : ℝ) / 4, by positivity, ?_⟩
  intro g p K ι hK hι hinj hsec
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → _
  intro r hr hrρ x hx
  obtain ⟨hρ, _, hwindow⟩ :=
    NormalCoordinates.squaredDistance_potential_on_uniform_ball
      g p hK hι hinj hsec
  change 0 < ρ at hρ
  obtain ⟨_, hcompact, hsmooth, heikonal⟩ := hwindow x hx
  let f : M → ℝ := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g x q).toReal ^ 2
  change ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g x (2 * ρ)) at hsmooth
  have h4r : 0 < 4 * r := by positivity
  have hbuffer : 4 * r < 2 * ρ := by linarith
  have hcompact4 : IsCompact (riemannianClosedBallOf g x (4 * r)) :=
    hcompact.of_isClosed_subset (Metric.isClosed_riemannianClosedBallOf g x (4 * r))
      (fun q hq => hq.trans (ENNReal.ofReal_le_ofReal hbuffer.le))
  have hb := contMDiff_radialProfile_zeroExtension g x h4r hbuffer hcompact4
    hsmooth physicalRadialProfile.contDiff (fun _ ht => physicalRadialProfile_zero ht)
  change ContMDiff I 𝓘(ℝ) ∞ (intrinsicRadialCutoff g x ρ r) ∧
    HasCompactSupport (intrinsicRadialCutoff g x ρ r) ∧
    tsupport (intrinsicRadialCutoff g x ρ r) ⊆ riemannianClosedBallOf g x (4 * r) ∧
    ∀ q ∈ riemannianBallOf g x (2 * ρ),
      gradFun g (intrinsicRadialCutoff g x ρ r) q =
        (deriv (physicalRadialProfile : ℝ → ℝ) (f q / (4 * r) ^ 2) /
          (4 * r) ^ 2) • gradFun g f q at hb
  refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ riemannianBallOf g x (2 * ρ)
    · rw [intrinsicRadialCutoff, indicator_of_mem hq]
      exact ⟨physicalRadialProfile.nonneg, physicalRadialProfile.le_one⟩
    · rw [intrinsicRadialCutoff, indicator_of_notMem hq]
      exact ⟨le_rfl, zero_le_one⟩
  · intro q hq
    have hqR : q ∈ riemannianBallOf g x (2 * ρ) :=
      hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr
        (by linarith))
    have hd : (riemannianEDistOf g x q).toReal ≤ 3 * r :=
      (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt hqR) (by positivity)).mp hq
    rw [intrinsicRadialCutoff, indicator_of_mem hqR]
    apply physicalRadialProfile.one_of_mem_closedBall
    change dist (f q / (4 * r) ^ 2) 0 ≤ 9 / 32
    have hf₀ : 0 ≤ f q / (4 * r) ^ 2 := by dsimp [f]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hf₀]
    apply (div_le_iff₀ (sq_pos_of_pos h4r)).mpr
    dsimp only [f]
    nlinarith [ENNReal.toReal_nonneg (a := riemannianEDistOf g x q)]
  · intro q
    by_cases hq : q ∈ tsupport (intrinsicRadialCutoff g x ρ r)
    · have hq4 := hb.2.2.1 hq
      have hqR : q ∈ riemannianBallOf g x (2 * ρ) :=
        hq4.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr
          hbuffer)
      have hd : (riemannianEDistOf g x q).toReal ≤ 4 * r :=
        (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt hqR) h4r.le).mp hq4
      have hgradf : Real.sqrt (g.inner q (gradFun g f q) (gradFun g f q)) =
          (riemannianEDistOf g x q).toReal := by
        have he : g.inner q (gradFun g f q) (gradFun g f q) =
            (riemannianEDistOf g x q).toReal ^ 2 := by
          calc
            _ = 2 * f q := (heikonal q hqR).1
            _ = _ := by dsimp only [f]; ring
        rw [he, Real.sqrt_sq ENNReal.toReal_nonneg]
      rw [hb.2.2.2 q hqR, sqrt_inner_smul, hgradf, abs_div,
        abs_of_nonneg (sq_nonneg (4 * r))]
      calc
        r * (|deriv (physicalRadialProfile : ℝ → ℝ) (f q / (4 * r) ^ 2)| /
            (4 * r) ^ 2 * (riemannianEDistOf g x q).toReal)
            ≤ r * ((B : ℝ) / (4 * r) ^ 2 * (4 * r)) := by
              apply mul_le_mul_of_nonneg_left _ hr.le
              exact mul_le_mul
                (div_le_div_of_nonneg_right (hder _) (sq_nonneg (4 * r))) hd
                ENNReal.toReal_nonneg (div_nonneg B.coe_nonneg (sq_nonneg (4 * r)))
        _ = (B : ℝ) / 4 := by field_simp [hr.ne']
    · have hz : intrinsicRadialCutoff g x ρ r =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.mp hq
      have hzeroD : mfderiv I 𝓘(ℝ) (intrinsicRadialCutoff g x ρ r) q = 0 := by
        rw [hz.mfderiv_eq, mfderiv_const]
        simp only [ContinuousLinearMap.comp_zero]
      have hzero := gradientFun_eq_zero_of_mfderiv_eq_zero
        g (intrinsicRadialCutoff g x ρ r) hzeroD
      change gradFun g (intrinsicRadialCutoff g x ρ r) q = 0 at hzero
      rw [hzero]
      simpa using (show (0 : ℝ) ≤ (B : ℝ) / 4 from by positivity)

/-- The literal finite normalization of the physical radial bumps is a smooth
compact subpartition. It has exact original-metric support and full coverage
as a neighborhood germ, including the empty finite family without exceptions. -/
theorem intrinsicRadialCutoff_finite_subpartition
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] →
        |DifferentialGeometry.Geometry.Riemannian.sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ r : ℝ, 0 < r → r ≤ ρ / 4 →
    ∀ {α : Type*} (J : Finset α) (xi : α → M),
      (∀ i ∈ J, xi i ∈ riemannianBallOf g p (3 / 2)) →
      let β := fun i => intrinsicRadialCutoff g (xi i) ρ r
      let φ := smoothNormalize J β (1 / 1000) (1 / 100)
      (∀ i ∈ J, ContMDiff I 𝓘(ℝ) ∞ (φ i) ∧ HasCompactSupport (φ i) ∧
        tsupport (φ i) = tsupport (β i) ∧
        tsupport (φ i) ⊆ riemannianClosedBallOf g (xi i) (4 * r)) ∧
      (∀ i ∈ J, ∀ q, 0 ≤ φ i q) ∧
      (∀ q, ∑ i ∈ J, φ i q ≤ 1) ∧
      ∀ q, (∃ i ∈ J, q ∈ riemannianBallOf g (xi i) (3 * r)) →
        (fun y => ∑ i ∈ J, φ i y) =ᶠ[𝓝 q] (fun _ => 1) := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro r hr hrρ α J xi hxi
  let β := fun i => intrinsicRadialCutoff g (xi i) ρ r
  let φ := smoothNormalize J β (1 / 1000) (1 / 100)
  obtain ⟨_, _, hbounds⟩ := exists_intrinsicRadialCutoff_uniform_bounds (I := I) (M := M)
  have hb (i : α) (hi : i ∈ J) := hbounds g p hK hι hinj hsec r hr hrρ (xi i) (hxi i hi)
  have hβ (i : α) (hi : i ∈ J) : ContMDiff I 𝓘(ℝ) ∞ (β i) := (hb i hi).1
  have hn (i : α) (hi : i ∈ J) (q : M) : 0 ≤ β i q := (hb i hi).2.2.2.1 q |>.1
  have hS : ContMDiff I 𝓘(ℝ) ∞ (fun q => ∑ i ∈ J, β i q) :=
    ContMDiff.sum hβ
  have hφ (i : α) (hi : i ∈ J) : ContMDiff I 𝓘(ℝ) ∞ (φ i) :=
    (hβ i hi).div₀ ((Real.contDiff_smoothMaxConst (1 / 1000) (1 / 100)).contMDiff.comp hS)
      (fun _ => (Real.smoothMaxConst_pos (by norm_num) (by norm_num)).ne')
  have hts (i : α) : tsupport (φ i) = tsupport (β i) := by
    change closure (Function.support (smoothNormalize J β (1 / 1000) (1 / 100) i)) = _
    rw [support_smoothNormalize J β (by norm_num) (by norm_num)]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨hφ i hi, ?_, hts i, ?_⟩
    · change IsCompact (tsupport (φ i))
      rw [hts i]
      exact (hb i hi).2.1
    · rw [hts i]
      exact (hb i hi).2.2.1
  · intro i hi q
    exact smoothNormalize_nonneg J β (by norm_num) (by norm_num) (hn i hi q)
  · intro q
    have hh := sum_abs_smoothNormalize_le_one J β
      (ε := 1 / 1000) (a := 1 / 100) (by norm_num) (by norm_num) q
      (fun i hi => hn i hi q)
    exact (Finset.sum_le_sum (fun i _ => le_abs_self (φ i q))).trans hh
  · rintro q ⟨i, hi, hq⟩
    have hU : IsOpen (riemannianBallOf g (xi i) (3 * r)) :=
      isOpen_lt (continuous_riemannianEDist g (xi i)) continuous_const
    filter_upwards [hU.mem_nhds hq] with y hy
    apply sum_smoothNormalize_eq_one J β (by norm_num) (by norm_num)
    have hyclosed : y ∈ riemannianClosedBallOf g (xi i) (3 * r) := by
      change riemannianEDistOf g (xi i) y ≤ ENNReal.ofReal (3 * r)
      exact (show riemannianEDistOf g (xi i) y < ENNReal.ofReal (3 * r) from hy).le
    have hone : β i y = 1 := (hb i hi).2.2.2.2.1 y hyclosed
    have hsum := Finset.single_le_sum (fun j hj => hn j hj y) hi
    rw [hone] at hsum
    linarith

end DifferentialGeometry.Geometry.Riemannian

end
