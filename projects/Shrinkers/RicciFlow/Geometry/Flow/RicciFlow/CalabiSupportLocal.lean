/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Comparison.Distance.RicciMetricGerm

/-!
# Calabi distance supports with a super-Ricci inequality near the ball only

Bamler I's distance upper support from a Ricci metric germ
(`MetricFamily.exists_joint_distance_upper_support_of_ricci_le_on_ball_of_super_ricci_at`)
assumes the super-Ricci contact inequality `-2 Ric ≤ ∂ₜ g` at EVERY point of the manifold,
while its proof uses it only along the two Calabi geodesics. Here the inequality is assumed only
on the closed ball of radius `d(O, x)`, which contains both geodesics. This is what allows the
auxiliary complete metric of a relatively compact ball, which agrees with the flow only near
the ball, to be used on a noncompact incomplete manifold (Bamler, *Compactness theory of super
Ricci flows*, Lemma 9.19, gap G1).

The proofs are those of `RicciMetricGerm`, `MetricLength` and `MetricRicci`; only the
super-Ricci hypothesis is localized.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `arcLength_deriv_sub_laplacian_branchRadius_ge_along`
from `arcLength_deriv_sub_laplacian_branchRadius_ge_of_ricci_le_near_start` in
`Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean`;
`distance_upper_support_of_tail_joint_on_closedBall` from private `distance_upper_support_of_tail`
in `Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean`;
`exists_joint_distance_upper_support_of_complete_on_closedBall` from
`exists_distance_upper_support_of_ricci_le_on_ball` in
`Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean`. Changes: a smooth family of metrics on
an open time set `J` in place of a Ricci flow solution, with the super-Ricci inequality assumed only
on a closed ball; the proofs are those of this repository's `RicciMetricGerm` (itself adapted from
the same DG file) with that hypothesis localised.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.MetricFamily
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology ContDiff
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped ENNReal Manifold

namespace RicciFlow.Geometry.LocalBarrier

section Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The super-Ricci inequality along a curve bounds its energy variation by the Ricci
integral. Unlike `deriv_curveEnergy_ge_ricci`, the inequality is assumed only on the curve. -/
theorem deriv_curveEnergy_ge_ricci_along
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {a b : ℝ} (hab : a ≤ b)
    (hSR : ∀ r ∈ Icc a b, ∀ v : TangentSpace I (γ r),
      -2 * ricciTensor (g t) (γ r) v v ≤ deriv (fun s => (g s).inner (γ r) v v) t) :
    -2 * (∫ r in a..b, ricciTensor (g t) (γ r)
      (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))) ≤
        deriv (fun s => curveEnergy (g s) γ a b) t := by
  let Q := fun p : ℝ × ℝ => (g p.1).inner (γ p.2)
    (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ))
  let D := fun r => deriv (fun s => Q (s, r)) t
  let R := fun r => ricciTensor (g t) (γ r)
    (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
  have hQ : ContDiffOn ℝ ∞ Q (J ×ˢ univ) :=
    curveEnergyDensity_contDiffOn_metricFamily g hg
      (fun p : ℝ × ℝ => γ p.2) (hγ.comp contDiff_snd.contMDiff)
  have hD : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have hqr : ContDiffAt ℝ 1 Q (t, r) :=
      (hQ.of_le (by simp)).contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ r⟩)
    have hfd : ContDiffAt ℝ 0 (fun r => fderiv ℝ (fun s => Q (s, r)) t) r := by
      apply ContDiffAt.fderiv (n := (1 : WithTop ℕ∞)) (m := (0 : WithTop ℕ∞))
      · exact hqr.comp (r, t) (by fun_prop)
      · fun_prop
      · norm_num
    exact hfd.continuousAt.clm_apply continuousAt_const
  have hV := (velocity_contMDiff hγ).continuous
  have hRic := (ricciTensor_contMDiff (g t)).continuous.comp hγ.continuous
  have htotal := Continuous.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M => ℝ)
    (b := γ) (ψ := fun r => ricciTensor (g t) (γ r))
    (v := fun r => mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
    (w := fun r => mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) hRic hV hV
  have hR : Continuous R :=
    (continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp htotal
  have hderiv := hasDerivAt_curveEnergy_metricFamily g hJ hg γ hγ a b ht
  rw [hderiv.deriv]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hR.intervalIntegrable a b).const_mul (-2)) (hD.intervalIntegrable a b)
    (fun r hr => hSR r hr (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)))
  simpa only [intervalIntegral.integral_const_mul] using hi

/-- Unit-speed length variation under the super-Ricci inequality along the curve only. -/
theorem deriv_arcLength_ge_ricci_of_unit_along
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) {t : ℝ} (ht : t ∈ J)
    (hSR : ∀ r ∈ Icc a b, ∀ v : TangentSpace I (γ r),
      -2 * ricciTensor (g t) (γ r) v v ≤ deriv (fun s => (g s).inner (γ r) v v) t)
    (hab : a ≤ b)
    (hunit : ∀ r, (g t).inner (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r) = 1) :
    -(∫ r in a..b, ricciTensor (g t) (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) ≤
        deriv (fun s => arcLength (g s) γ a b) t := by
  have hv (r : ℝ) : curveVelocity (I := I) γ r ≠ 0 := by
    intro hz
    have h := hunit r
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hd := hasDerivAt_arcLength_metricFamily g hJ hg γ hγ hv a b ht
  have he := deriv_curveEnergy_ge_ricci_along g hJ hg ht γ hγ hab hSR
  rw [(hasDerivAt_curveEnergy_metricFamily g hJ hg γ hγ a b ht).deriv] at he
  rw [hd.deriv]
  change -(∫ r in a..b, ricciTensor (g t) (γ r)
    (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) ≤
    ∫ r in a..b, deriv (fun s => (g s).inner (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) t /
      (2 * Real.sqrt ((g t).inner (γ r)
        (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)))
  simp_rw [hunit, Real.sqrt_one, mul_one]
  rw [intervalIntegral.integral_div]
  change -2 * (∫ r in a..b, ricciTensor (g t) (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) ≤
    (∫ r in a..b, deriv (fun s => (g s).inner (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) t) at he
  linarith

/-- A Ricci upper bound along a unit-speed curve bounds its length variation from below,
under the super-Ricci inequality along the curve only. -/
theorem deriv_arcLength_ge_of_unit_ricci_le_along
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) {t : ℝ} (ht : t ∈ J)
    (hSR : ∀ r ∈ Icc a b, ∀ v : TangentSpace I (γ r),
      -2 * ricciTensor (g t) (γ r) v v ≤ deriv (fun s => (g s).inner (γ r) v v) t)
    {K : ℝ} (hab : a ≤ b)
    (hunit : ∀ r, (g t).inner (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r) = 1)
    (hRic : ∀ r ∈ Icc a b, ricciTensor (g t) (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r) ≤ K) :
    -K * (b-a) ≤ deriv (fun s => arcLength (g s) γ a b) t := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_ricciTensor_velocity (g t) γ hγ).intervalIntegrable a b)
    (intervalIntegrable_const (a := a) (b := b) (c := K)) hRic
  rw [intervalIntegral.integral_const] at hi
  have hd := deriv_arcLength_ge_ricci_of_unit_along g hJ hg γ hγ a b ht
    hSR hab hunit
  simp only [smul_eq_mul] at hi
  nlinarith

end Variation

section Calabi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The Laplacian comparison for a branch radius with the super-Ricci inequality assumed only
along the minimizing geodesic. -/
theorem arcLength_deriv_sub_laplacian_branchRadius_ge_along
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hEnorm : IsMetricNorm (I := I) (M := M) (g t))
    (p : M) (u : TangentSpace I p) {L r K : Real}
    (hr : 0 < r) (hrL : r ≤ L) (hK : 0 ≤ K)
    (hu : (g t).inner p u u = 1)
    (B : ExponentialInverseBranch (I := I) (g t) hEnorm p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈ B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Icc 0 L) →
      η 0 = p → η L = intrinsicGeodesic (I := I) (g t) hEnorm p u L →
      arcLength (I := I) (g t)
        (intrinsicGeodesic (I := I) (g t) hEnorm p u) 0 L ≤
          arcLength (I := I) (g t) η 0 L)
    (hRic : ∀ s ∈ Icc (0 : Real) r,
      let γ := intrinsicGeodesic (I := I) (g t) hEnorm p u
      ricciTensor (I := I) (g t) (γ s)
        (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s) ≤ K)
    (hSR : ∀ s ∈ Icc (0 : Real) L,
      ∀ v : TangentSpace I (intrinsicGeodesic (I := I) (g t) hEnorm p u s),
        -2 * ricciTensor (g t) (intrinsicGeodesic (I := I) (g t) hEnorm p u s) v v ≤
          deriv (fun s' => (g s').inner (intrinsicGeodesic (I := I) (g t) hEnorm p u s) v v) t) :
    let γ := intrinsicGeodesic (I := I) (g t) hEnorm p u;
    -((Module.finrank Real E - 1 : Real) * Analysis.CutoffProfile.derivBound ^ 2 / r + K * r) ≤
      deriv (fun s => arcLength (I := I) (g s) γ 0 L) t -
        laplacian (I := I) (LeviCivita (I := I) (g t)) (g t)
          (branchRadius (I := I) (g t) B) (γ L) := by
  let γ := intrinsicGeodesic (I := I) (g t) hEnorm p u
  let Ric := fun s => ricciTensor (I := I) (g t) (γ s)
    (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s)
  let φ : Real → Real := fun s => 1 - Analysis.CutoffProfile.value (1 + s / r)
  have hL : 0 < L := hr.trans_le hrL
  have hγ : ContMDiff 𝓘(Real, Real) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) (g t) hEnorm p u
  have hunit (s : Real) : (g t).inner (γ s)
      (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) (g t) hEnorm p u s).trans hu
  have hvel (s : Real) : curveVelocity (I := I) γ s ≠ 0 := by
    intro hv
    have hs := hunit s
    rw [hv, map_zero] at hs
    exact zero_ne_one hs
  have htime : -(∫ s in (0 : Real)..L, Ric s) ≤
      deriv (fun s => arcLength (I := I) (g s) γ 0 L) t :=
    deriv_arcLength_ge_ricci_of_unit_along g hJ hg γ hγ 0 L ht
      hSR hL.le hunit
  have hφ : ContDiff Real ∞ φ :=
    contDiff_const.sub (Analysis.CutoffProfile.contDiff.comp (contDiff_const.add
      (contDiff_id.div_const r)))
  have hφ0 : φ 0 = 0 := by simp only [φ, zero_div, add_zero, Analysis.CutoffProfile.one_of_le_one
    le_rfl, sub_self]
  have hφL : φ L = 1 := by
    have harg : 2 ≤ 1 + L / r := by
      have h : 1 ≤ L / r := (le_div_iff₀ hr).mpr (by simpa using hrL)
      linarith
    simp only [φ, Analysis.CutoffProfile.zero_of_two_le harg, sub_zero]
  have hlap := branchLap_le_ricci_integral_of_minimizing (I := I) (g t) hEnorm p u L hL hu B hsrc
    hmin φ hφ hφ0 hφL
  have hR : IntervalIntegrable Ric MeasureTheory.volume 0 L :=
    (continuous_ricciTensor_velocity (g t) γ hγ).intervalIntegrable 0 L
  have hn : 0 ≤ (Module.finrank Real E - 1 : Real) := by
    have hdim : 1 ≤ Module.finrank Real E := Nat.pos_of_ne_zero (NeZero.ne _)
    have hdimR : (1 : Real) ≤ Module.finrank Real E := by exact_mod_cast hdim
    linarith
  have hcancel := Analysis.CutoffProfile.integral_deriv_sq_add_weighted_le_of_bound_near_zero hr hrL
    hn hK hR hRic
  have hint1 : IntervalIntegrable (fun s => (Module.finrank Real E - 1 : Real) * deriv φ s ^ 2)
    MeasureTheory.volume 0 L :=
    ((contDiff_infty_iff_deriv.mp hφ).2.continuous.pow 2).intervalIntegrable 0 L |>.const_mul _
  have hint2 : IntervalIntegrable (fun s => φ s ^ 2 * Ric s) MeasureTheory.volume 0 L :=
    hR.continuousOn_mul (hφ.continuous.pow 2).continuousOn
  have hid : (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 + (1 - φ s ^
    2) * Ric s)) =
      (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 - φ s ^ 2 * Ric s))
        +
        ∫ s in (0 : Real)..L, Ric s := by
    rw [← intervalIntegral.integral_add (hint1.sub hint2) hR]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  change (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 + (1 - φ s ^ 2)
    * Ric s)) ≤ _ at hcancel
  rw [hid] at hcancel
  dsimp only at hlap
  change laplacian (I := I) (LeviCivita (I := I) (g t)) (g t)
      (branchRadius (I := I) (g t) B) (γ L) ≤
    (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 - φ s ^ 2 * Ric s))
      at hlap
  change _ ≤ deriv (fun s => arcLength (I := I) (g s) γ 0 L) t - _
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The joint Calabi upper support of a tail, with the super-Ricci inequality assumed only on
the closed ball of radius `d(O, x)`, which contains both Calabi geodesics. -/
theorem distance_upper_support_of_tail_joint_on_closedBall
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hEnorm : IsMetricNorm (I := I) (M := M) (g t))
    {O x : M} {r R a K : ℝ}
    (tail : CalabiTail (I := I) (g t) hEnorm O x r)
    (hr : r = (riemannianEDist I O x).toReal)
    (ha : 0 < a) (haell : a ≤ tail.terminalLength) (hreach : tail.initialLength + a < R)
    (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDist I O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (g t) y v v ≤
        K * (g t).inner y v v)
    (hSR : ∀ y : M, riemannianEDist I O y ≤ ENNReal.ofReal r →
      ∀ v : TangentSpace I y, -2 * ricciTensor (g t) y v v ≤
        deriv (fun s => (g s).inner y v v) t) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = r ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (g t) (ρ t) y) x ∧
      (g t).inner x (gradientFun (I := I) (g t) (ρ t) x)
        (gradientFun (I := I) (g t) (ρ t) x) = 1 ∧
      -((Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / a +
        K * (tail.initialLength + a)) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (g t)) (g t) (ρ t) x := by
  classical
  have hleft_fin : riemannianEDist I O tail.splitPoint ≠ (⊤ : ENNReal) := by
    rw [tail.initial_edist]
    exact ENNReal.ofReal_ne_top
  obtain ⟨vLeft, hvLeft_exp, hvLeft_norm⟩ :=
    minExp_of_ne_top (I := I) (g t) hEnorm O tail.splitPoint hleft_fin
  have hvLeft_norm' : Real.sqrt ((g t).inner O vLeft vLeft) = tail.initialLength := by
    rw [hvLeft_norm, tail.initial_edist, ENNReal.toReal_ofReal tail.initialLength_nonneg]
  let eLeft : TangentSpace I O := tail.initialLength⁻¹ • vLeft
  let γ := intrinsicGeodesic (I := I) (g t) hEnorm O eLeft
  let e : TangentSpace I tail.splitPoint := tail.terminalLength⁻¹ • tail.endpointVector
  let δ : M → ℝ → M := fun y => intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint
    (tail.terminalLength⁻¹ • (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
      (tail.branch.inv y))
  let L₁ := fun s => arcLength (I := I) (g s) γ 0 tail.initialLength
  let L₂ := fun s y => arcLength (I := I) (g s) (δ y) 0 tail.terminalLength
  let ρ := fun s y => L₁ s + L₂ s y
  let ρ₀ := fun y => tail.initialLength + branchRadius (I := I) (g t) tail.branch y
  have hleft_sq : (g t).inner O vLeft vLeft = tail.initialLength ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) (g t) O vLeft), hvLeft_norm']
  have heLeft : (g t).inner O eLeft eLeft = 1 := by
    dsimp only [eLeft]
    rw [gInner_smul_self, hleft_sq]
    field_simp [tail.initialLength_pos.ne']
  have hleft_scale : tail.initialLength • eLeft = vLeft := by
    dsimp only [eLeft]
    rw [smul_smul, mul_inv_cancel₀ tail.initialLength_pos.ne', one_smul]
  have hγzero : γ 0 = O := intrinsicGeodesic_zero (I := I) (g t) hEnorm O eLeft
  have hγend : γ tail.initialLength = tail.splitPoint := by
    dsimp only [γ]
    rw [← intrinsicGeodesic_smul (I := I) (g t) hEnorm O eLeft tail.initialLength,
      hleft_scale, ← expMapIntrinsic_def]
    exact hvLeft_exp
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) (g t) hEnorm O eLeft
  have hδ (y : M) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (δ y) := intrinsicGeodesic_contMDiff (I := I) (g t) hEnorm
    tail.splitPoint _
  have hδzero (y : M) : δ y 0 = tail.splitPoint := intrinsicGeodesic_zero (I := I) (g t) hEnorm
    tail.splitPoint _
  have hδend (y : M) (hy : y ∈ tail.branch.dom) : δ y tail.terminalLength = y := by
    dsimp only [δ]
    rw [← intrinsicGeodesic_smul, smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul,
      ← expMapIntrinsic_def]
    exact tail.branch.right_inv hy
  have hL₁ : L₁ t = tail.initialLength := by
    dsimp only [L₁, γ]
    rw [arcLength_radial, heLeft, Real.sqrt_one, sub_zero, mul_one]
  have hL₂ (y : M) : L₂ t y = branchRadius (I := I) (g t) tail.branch y := by
    dsimp only [L₂, δ]
    rw [arcLength_radial, sub_zero, gInner_smul_self,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr
        tail.terminalLength_pos),
      ← mul_assoc, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_mul]
    rfl
  have hρslice : ρ t = ρ₀ := by
    funext y
    exact congrArg₂ (· + ·) hL₁ (hL₂ y)
  have hnonneg (s : ℝ) (y : M) : 0 ≤ ρ s y :=
    add_nonneg
      (intervalIntegral.integral_nonneg tail.initialLength_nonneg
        (fun _ _ => Real.sqrt_nonneg _))
      (intervalIntegral.integral_nonneg tail.terminalLength_pos.le
        (fun _ _ => Real.sqrt_nonneg _))
  have hupper : ∀ᶠ y in 𝓝 x, ∀ s : ℝ,
      riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y) := by
    filter_upwards [tail.branch.hom.open_target.mem_nhds tail.target_mem] with y hy s
    have hed := edistOf_le_two_arcs (I := I) (g s) tail.initialLength_nonneg
      tail.terminalLength_pos.le
      (hγ.of_le (by simp)).contMDiffOn ((hδ y).of_le (by simp)).contMDiffOn
      (hγend.trans (hδzero y).symm)
    rw [hγzero, hδend y hy] at hed
    have hL₁n : 0 ≤ L₁ s := intervalIntegral.integral_nonneg tail.initialLength_nonneg (fun _ _ =>
      Real.sqrt_nonneg _)
    have hL₂n : 0 ≤ L₂ s y := intervalIntegral.integral_nonneg tail.terminalLength_pos.le (fun _ _
      => Real.sqrt_nonneg _)
    simpa only [ρ, L₁, L₂, ENNReal.ofReal_add hL₁n hL₂n] using hed
  have hγunit (q : ℝ) : (g t).inner (γ q)
      (curveVelocity (I := I) γ q) (curveVelocity (I := I) γ q) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) (g t) hEnorm O eLeft q).trans heLeft
  have hγvel (q : ℝ) : curveVelocity (I := I) γ q ≠ 0 := by
    intro hzero
    have h := hγunit q
    rw [hzero, map_zero] at h
    exact zero_ne_one h
  have hL₁joint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => L₁ z.1) (t, x) := by
    have hlength : ContDiffAt ℝ ∞ L₁ t := by
      apply arcLength_contDiffAt_metricFamily g hJ hg (fun z : ℝ × ℝ => γ z.2)
        (hγ.comp contDiff_snd.contMDiff).contMDiffOn 0 tail.initialLength ht
      intro _ q _
      exact hγvel q
    exact hlength.comp_contMDiffAt (f := fun z : ℝ × M => z.1)
      (x := (t, x)) contMDiffAt_fst
  have hL₂joint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => L₂ z.1 z.2) (t, x) :=
    tail.arcLength_contMDiffAt_metricFamily g hJ hg ht hEnorm
  have hjoint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => ρ z.1 z.2) (t, x) := hL₁joint.add hL₂joint
  have hδxeq : δ x = intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e := by
    have hinv : tail.branch.inv x = (tail.endpointVector : E) := by
      have h := tail.branch.left_inv tail.source_mem
      have hexp : expMapIntrinsic (I := I) (g t) hEnorm tail.splitPoint
          ((tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
            (tail.endpointVector : E)) = x := by
        convert! tail.exp_eq using 1
      rw [hexp] at h
      exact h
    have hround : (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
        (tail.endpointVector : E) = tail.endpointVector := by
      with_unfolding_all
        exact (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm_apply_apply
          tail.endpointVector
    dsimp only [δ, e]
    rw [hinv, hround]
  have he : (g t).inner tail.splitPoint e e = 1 :=
    tail.inner_normalized_tangent
  have hδunit (q : ℝ) : (g t).inner (δ x q)
      (curveVelocity (I := I) (δ x) q) (curveVelocity (I := I) (δ x) q) = 1 := by
    rw [hδxeq]
    exact (intrinsicGeodesic_speedSq_eq (I := I) (g t) hEnorm tail.splitPoint e q).trans he
  have hδvel (q : ℝ) : curveVelocity (I := I) (δ x) q ≠ 0 := by
    intro hzero
    have h := hδunit q
    rw [hzero, map_zero] at h
    exact zero_ne_one h
  have hR : 0 < R := (add_pos tail.initialLength_pos ha).trans hreach
  have hγball (q : ℝ) (hq : q ∈ Icc (0 : ℝ) tail.initialLength) :
      riemannianEDist I O (γ q) < ENNReal.ofReal R := by
    have hd := intrinsicGeodesic_riemannianEDist_le (I := I) (g t) hEnorm O eLeft hq.1
    rw [intrinsicGeodesic_zero, heLeft, Real.sqrt_one, sub_zero, one_mul] at hd
    have hqR : q < R := by linarith [hq.2]
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hqR)
  have hδball (q : ℝ) (hq : q ∈ Icc (0 : ℝ) a) :
      riemannianEDist I O (δ x q) < ENNReal.ofReal R := by
    have hd := intrinsicGeodesic_riemannianEDist_le (I := I) (g t) hEnorm tail.splitPoint e hq.1
    rw [intrinsicGeodesic_zero, he, Real.sqrt_one, sub_zero, one_mul] at hd
    rw [← hδxeq] at hd
    calc
      riemannianEDist I O (δ x q) ≤ riemannianEDist I O tail.splitPoint + riemannianEDist I
        tail.splitPoint (δ x q) := Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal tail.initialLength + ENNReal.ofReal q := add_le_add tail.initial_edist.le
        hd
      _ = ENNReal.ofReal (tail.initialLength + q) := (ENNReal.ofReal_add tail.initialLength_nonneg
        hq.1).symm
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith [hq.2])
  have hleftTime := hasDerivAt_arcLength_metricFamily g hJ hg γ
    hγ hγvel 0 tail.initialLength ht
  have hrightTime := hasDerivAt_arcLength_metricFamily g hJ hg (δ x)
    (hδ x) hδvel 0 tail.terminalLength ht
  have hL₁diff : DifferentiableAt ℝ L₁ t := hleftTime.differentiableAt
  have hL₂diff : DifferentiableAt ℝ (fun s => L₂ s x) t := hrightTime.differentiableAt
  have hrsum : tail.initialLength + tail.terminalLength = r := tail.length_sum
  have hγcl (q : ℝ) (hq : q ∈ Icc (0 : ℝ) tail.initialLength) :
      riemannianEDist I O (γ q) ≤ ENNReal.ofReal r := by
    have hd := intrinsicGeodesic_riemannianEDist_le (I := I) (g t) hEnorm O eLeft hq.1
    rw [intrinsicGeodesic_zero, heLeft, Real.sqrt_one, sub_zero, one_mul] at hd
    exact hd.trans (ENNReal.ofReal_le_ofReal (by linarith [hq.2, tail.terminalLength_pos]))
  have hL₁lower : -K * tail.initialLength ≤ deriv L₁ t := by
    have hi := deriv_arcLength_ge_of_unit_ricci_le_along g hJ hg γ hγ
      0 tail.initialLength ht (fun q hq v => hSR (γ q) (hγcl q hq) v)
      tail.initialLength_nonneg hγunit
      (fun q hq => by
        have hi := hRic (γ q) (hγball q hq) (curveVelocity (I := I) γ q)
        simpa only [hγunit, mul_one] using hi)
    simpa only [sub_zero] using hi
  have hend : intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e tail.terminalLength = x :=
    tail.intrinsicGeodesic_normalized_tangent_ell
  have hscale : tail.terminalLength • e = tail.endpointVector := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul]
  have hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint (tail.terminalLength •
    e) ∈ tail.branch.hom.source := by
    rw [hscale]
    with_unfolding_all exact tail.source_mem
  have hmin : ∀ η : ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 tail.terminalLength) →
      η 0 = tail.splitPoint → η tail.terminalLength = intrinsicGeodesic (I := I) (g t) hEnorm
        tail.splitPoint e tail.terminalLength →
      arcLength (I := I) (g t)
        (intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e) 0 tail.terminalLength ≤
        arcLength (I := I) (g t) η 0 tail.terminalLength := by
    intro η hη hη0 hηell
    exact tail.arcLength_normalized_tangent_le hr hη hη0 (hηell.trans hend)
  have hRicNear : ∀ q ∈ Icc (0 : ℝ) a,
      let σ := intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e;
      ricciTensor (I := I) (g t) (σ q)
        (curveVelocity (I := I) σ q) (curveVelocity (I := I) σ q) ≤ K := by
    intro q hq
    have h := hRic (δ x q) (hδball q hq) (curveVelocity (I := I) (δ x) q)
    rw [hδunit, mul_one] at h
    rw [hδxeq] at h
    exact h
  have hδcl (q : ℝ) (hq : q ∈ Icc (0 : ℝ) tail.terminalLength) :
      riemannianEDist I O (intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e q) ≤
        ENNReal.ofReal r := by
    have hd := intrinsicGeodesic_riemannianEDist_le (I := I) (g t) hEnorm tail.splitPoint e hq.1
    rw [intrinsicGeodesic_zero, he, Real.sqrt_one, sub_zero, one_mul] at hd
    calc
      riemannianEDist I O (intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e q) ≤
          riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint
            (intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e q) :=
        Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal tail.initialLength + ENNReal.ofReal q :=
        add_le_add tail.initial_edist.le hd
      _ = ENNReal.ofReal (tail.initialLength + q) :=
        (ENNReal.ofReal_add tail.initialLength_nonneg hq.1).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith [hq.2])
  have hrightLower :=
    arcLength_deriv_sub_laplacian_branchRadius_ge_along
    (I := I) g hJ hg ht hEnorm tail.splitPoint e ha haell hK he tail.branch hsrc hmin hRicNear
    (fun q hq v => hSR _ (hδcl q hq) v)
  dsimp only at hrightLower
  rw [hend, ← hδxeq] at hrightLower
  have hu : 0 < (g t).inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  obtain ⟨U, hUopen, hxU, hbrU⟩ := branchRadius_open (I := I) tail.branch tail.source_mem hu
  rw [tail.exp_eq] at hxU
  have hbrSpace : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (branchRadius (I := I) (g t) tail.branch) y := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact ((hbrU y hy).contMDiffAt (hUopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hbrGrad : MDiffAt (T% fun y : M => gradientFun (I := I) (g t)
      (branchRadius (I := I) (g t) tail.branch) y) x :=
    gradientFun_mdiffOn (I := I) (g t) hUopen hbrU hxU
  have hlap : laplacian (I := I) (LeviCivita (I := I) (g t))
      (g t) ρ₀ x = laplacian (I := I) (LeviCivita (I := I) (g t))
      (g t) (branchRadius (I := I) (g t) tail.branch) x :=
    laplacian_add_const (I := I) (LeviCivita (I := I) (g t))
      (g t) tail.initialLength hbrSpace hbrGrad
  obtain ⟨hρ₀smooth, hρ₀x, hρ₀space, hρ₀grad, hρ₀sq⟩ :=
    calabi_support_regularity (I := I) (g t) hEnorm tail
  refine ⟨ρ, hjoint, ?_, hnonneg, hupper, hL₁diff.add hL₂diff, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρslice]
    exact hρ₀x
  · rw [hρslice]
    exact hρ₀smooth
  · rw [hρslice]
    exact hρ₀space
  · rw [hρslice]
    exact hρ₀grad
  · rw [hρslice]
    exact hρ₀sq
  · have hd : deriv (fun s => ρ s x) t = deriv L₁ t + deriv (fun s => L₂ s x) t :=
      hL₁diff.hasDerivAt.add hL₂diff.hasDerivAt |>.deriv
    rw [hd, hρslice, hlap]
    change -(_ + K * (tail.initialLength + a)) ≤ deriv L₁ t + deriv (fun s => L₂ s x) t - _
    change -(_ + K * a) ≤ deriv (fun s => L₂ s x) t - _ at hrightLower
    linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The joint distance upper support at a point at distance at least `R`, for a metric family
complete at the contact time, with the Ricci bound on the `R`-ball and the super-Ricci
inequality only on the closed ball of radius `d(O, x)`. -/
theorem exists_joint_distance_upper_support_of_complete_on_closedBall
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    {R K : ℝ}
    (hcomplete : RiemannianMetricComplete (I := I) (g t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (g t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (g t) y v v ≤
        K * (g t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (I := I) (g t) O x).toReal)
    (hSR : ∀ y : M, riemannianEDistOf (I := I) (g t) O y ≤ riemannianEDistOf (I := I) (g t) O x →
      ∀ v : TangentSpace I y, -2 * ricciTensor (g t) y v v ≤
        deriv (fun s => (g s).inner y v v) t) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = (riemannianEDistOf (I := I) (g t) O x).toReal ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (g t) (ρ t) y) x ∧
      (g t).inner x (gradientFun (I := I) (g t) (ρ t) x)
        (gradientFun (I := I) (g t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (g t)) (g t) (ρ t) x := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨(g t).inner, (g t).contMDiff.continuous,
      by intro y v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) (g t) := by
    intro y w
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  let r := (riemannianEDist I O x).toReal
  have hx' : R ≤ r := hx
  have hr : 0 < r := hR.trans_le hx'
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) := by
    intro htop
    have hz : r = 0 := by simp only [r, htop, ENNReal.toReal_top]
    linarith
  obtain ⟨v, hv_exp, hv_norm⟩ := minExp_of_ne_top (I := I) (g t) hEnorm O x hfin
  let s₀ := R / (4 * r)
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hR (mul_pos (by norm_num) hr), ?_⟩
    apply (div_lt_one (mul_pos (by norm_num) hr)).mpr
    linarith
  have hs₀half : s₀ ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hr)).mpr
    linarith
  obtain ⟨tail, hleft, hell⟩ := exists_calabiTail_of_split (I := I) (g t) hEnorm (r := r) v hv_exp
    hv_norm hr rfl s₀ hs₀ hs₀half
  have hleft' : tail.initialLength = R / 4 := by
    rw [hleft]
    dsimp only [s₀]
    field_simp [hr.ne']
  have hell' : R / 2 ≤ tail.terminalLength := by
    linarith [tail.length_sum]
  have hreach : tail.initialLength + R / 2 < R := by rw [hleft']; linarith
  obtain ⟨ρ, hjoint, hρx, hnonneg, hupper, htime, hsmooth, hspace, hgrad, hnorm, hbound⟩ :=
    distance_upper_support_of_tail_joint_on_closedBall (I := I) g hJ hg ht
      hEnorm tail rfl (half_pos hR) hell' hreach hK hRic
      (fun y hy v => hSR y (by rwa [ENNReal.ofReal_toReal hfin] at hy) v)
  refine ⟨ρ, hjoint, hρx, hnonneg, hupper, htime, hsmooth, hspace, hgrad, hnorm, ?_⟩
  have hcoef : (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / (R / 2) =
      2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R := by ring
  rw [hcoef, hleft'] at hbound
  have hKpart : K * (R / 4 + R / 2) ≤ K * R := mul_le_mul_of_nonneg_left (by linarith) hK
  linarith

end Calabi

end RicciFlow.Geometry.LocalBarrier
