/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BallMoment
import RicciFlow.VolumeDichotomy.PotentialBalls

/-! # The dyadic estimate in the single-slice curvature moment

After canonical self-similarity, the moving-ball spacetime estimate in
Li–Wang II, Corollary 6.24, bounds a weighted radial integral. Testing on
[R,2R] gives the growth of the actual curvature moment on closed balls.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- A finite weighted radial integral controls each dyadic annulus with one
constant. The rate includes the borderline radius R = 1. -/
theorem radial_moment_growth_of_integrable {m : ℝ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hm : MonotoneOn m (Ici 1)) (h0 : ∀ r, 1 ≤ r → 0 ≤ m r)
    (hi : IntegrableOn (fun r : ℝ => r ^ (-q-1) * m r) (Ici 1) volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → m R ≤ C * R ^ q := by
  let k := -q-1
  let I := ∫ r : ℝ in Ici 1, r ^ k * m r
  have hpos : 0 < (2 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) _
  have hi0 : 0 ≤ᵐ[volume.restrict (Ici (1:ℝ))] (fun r : ℝ => r ^ k * m r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    exact mul_nonneg (Real.rpow_nonneg (by linarith [show 1 ≤ r from hr]) _) (h0 r hr)
  have hI : 0 ≤ I := integral_nonneg_of_ae hi0
  refine ⟨I / 2 ^ k + 1, by positivity, ?_⟩
  intro R hR
  have hRpos : 0 < R := by linarith
  have hsub : Icc R (2*R) ⊆ Ici 1 := fun _ hy => hR.trans hy.1
  have hlower := setIntegral_mono_on
    (integrableOn_const (μ := volume) (s := Icc R (2*R))
      (C := (2*R)^k * m R) measure_Icc_lt_top.ne) (hi.mono_set hsub) measurableSet_Icc
    (fun r hr => mul_le_mul
      (Real.rpow_le_rpow_of_nonpos (hRpos.trans_le hr.1) hr.2 (by dsimp [k]; linarith))
      (hm hR (hsub hr) hr.1) (h0 R hR) (Real.rpow_nonneg (hRpos.trans_le hr.1).le k))
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : R ≤ 2*R)] at hlower
  have hupper := setIntegral_mono_set hi hi0 (Eventually.of_forall fun _ hy => hsub hy)
  have hbound : R * ((2*R)^k * m R) ≤ I := by
    simpa only [show 2*R-R = R by ring] using hlower.trans hupper
  have hscale : R ^ q * (R * (2*R)^k) = 2^k := by
    calc
      _ = 2^k * ((R^q * R^(1:ℝ)) * R^k) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hRpos.le, Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hRpos, ← Real.rpow_add hRpos, show q+1+k=0 by dsimp [k]; ring,
          Real.rpow_zero, mul_one]
  have hb := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hRpos.le q)
  have hmR : m R ≤ (I / 2^k) * R^q := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hpos).mpr
    calc
      m R * 2^k = R^q * (R * ((2*R)^k * m R)) := by rw [← hscale]; ring
      _ ≤ _ := by simpa only [mul_comm I] using hb
  exact hmR.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hRpos.le q))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The radial bound for open-ball curvature passes to Li–Wang's closed-ball
contract at the same center and for every exponent in its range. -/
theorem liWangBallMomentAt_of_radial_integrability (g : SmoothRiemannianMetric I M) (p : M)
    (hrad : ∀ ε : ℝ, 0 < ε → ε < 1 →
      let μ := riemannianVolumeMeasure I M g
      let u := fun x => riemannNorm g x ^ (2 - ε)
      (∀ R : ℝ, 1 ≤ R → IntegrableOn u (riemannianBallOf g p R) μ) ∧
      IntegrableOn (fun r : ℝ => r ^ (-3-2*ε) *
        ∫ x in riemannianBallOf g p r, u x ∂μ) (Ici 1) volume) :
    LiWangBallMomentAt g p := by
  intro ε hε hε1
  let μ := riemannianVolumeMeasure I M g
  let u := fun x => riemannNorm g x ^ (2-ε)
  let m := fun r => ∫ x in riemannianBallOf g p r, u x ∂μ
  have hu (x : M) : 0 ≤ u x := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  obtain ⟨hballs, hint⟩ := hrad ε hε hε1
  have hm : MonotoneOn m (Ici 1) := by
    intro r hr s hs hrs
    exact setIntegral_mono_set (hballs s hs) (Eventually.of_forall hu)
      (Eventually.of_forall fun _ hy => riemannianBallOf_mono g p hrs hy)
  obtain ⟨C, hC, hbound⟩ := radial_moment_growth_of_integrable (q := 2+2*ε)
    (by linarith) hm (fun _ _ => integral_nonneg hu)
    (by simpa only [show -(2+2*ε)-1 = -3-2*ε by ring] using hint)
  refine ⟨C * (2:ℝ)^(2+2*ε), by positivity, ?_⟩
  intro R hR
  have h2 : 1 ≤ 2*R := by linarith
  have hsub : riemannianClosedBallOf g p R ⊆ riemannianBallOf g p (2*R) := by
    intro y hy
    change riemannianEDistOf g p y ≤ ENNReal.ofReal R at hy
    change riemannianEDistOf g p y < ENNReal.ofReal (2*R)
    apply hy.trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith : 0 ≤ R)).mpr (by linarith)
  refine ⟨(hballs _ h2).mono_set hsub, ?_⟩
  calc
    _ ≤ m (2*R) := setIntegral_mono_set (hballs _ h2) (Eventually.of_forall hu)
      (Eventually.of_forall fun _ hy => hsub hy)
    _ ≤ _ := hbound _ h2
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ R)]; ring

/-- On a normalized shrinker the local curvature integrals are finite by
properness of the potential. At a fixed minimizing center, the only additional
analytic premise is finiteness of the weighted radial integrals. -/
theorem liWangBallMoment_of_radial_integrability
    [I.Boundaryless] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (hrad : ∀ ε : ℝ, 0 < ε → ε < 1 →
      IntegrableOn (fun r : ℝ => r ^ (-3-2*ε) *
        ∫ x in riemannianBallOf g p r, riemannNorm g x ^ (2-ε) ∂riemannianVolumeMeasure I M g)
        (Ici 1) volume) : LiWangBallMomentStatement g f := by
  refine ⟨p, hp, liWangBallMomentAt_of_radial_integrability g p ?_⟩
  intro ε hε hε1
  refine ⟨?_, hrad ε hε hε1⟩
  intro R hR
  obtain ⟨A, _, hball⟩ := ball_subset_potential_sublevel hn p
  have hesc := (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn)
    |>.eventually_gt_atTop (A * R ^ 2)
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp hesc
  have hsub : riemannianBallOf g p R ⊆ K := by
    intro x hx
    by_contra hnot
    exact (not_lt_of_ge (show f x ≤ A * R^2 from hball R hR hx)) (hout hnot)
  have hrm : Continuous (riemannNorm g) :=
    Real.continuous_sqrt.comp (Tensor0SBundle.normSq0S_cont g (metricRm04 g))
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hcont := (Real.continuous_rpow_const (by linarith : 0 ≤ 2-ε)).comp hrm
  exact (hcont.continuousOn.integrableOn_compact hK).mono_set hsub

end RicciFlow.VolumeDichotomy
