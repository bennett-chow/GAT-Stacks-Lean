/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeRadialDescentSplit
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Basic
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Metric.CurveSpeed

/-! # Box 2.18, (D-2a): integral curves of `-∇r` are unit-speed descent curves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, behind l.770 (`|∇r| = 1`).
This file proves the child (D-2a) `Box218RadialIntegralCurveDescentStatement`
(`Box218ConeRadialDescentSplit.lean`) outright (`box218RadialIntegralCurveDescent`).

*Proof.* Write `F = f - c ≥ 0` (from `|∇f|² = F`), `R = 2√F(a)` and
`V = -(√F)⁻¹ ∇f` (`radialUnitField`, junk `0` where `F = 0`). Then `dF(V) = -√F` everywhere
(also where `F = 0`) and `|V|² ≤ 1`. Along the curve `h = F ∘ γ` has `h' = -√h` on `(0, R)`,
and so does `q(t) = (R - t)² / 4`. Hence `((h - q)²)' = -2 (h - q)(√h - √q) ≤ 0`, and
`(h - q)²` vanishes at `0`, so `h = q` on `[0, R)`: `r(γ t) = R - t > 0`. There `V` is smooth,
so `γ` is `C¹` on `(0, R)` (`IsMIntegralCurveAt.contMDiffAt_two`) with speed `|V| ≤ 1`, whence
`d_g(γ s, γ t) ≤ t - s` for `0 < s ≤ t < R`; the endpoint `s = 0` follows from the continuity
of `γ` at `0` and `eventually_riemannianEDist_lt`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bundle DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

namespace RadialDescent

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- `|∇f|² = f - c` forces `f ≥ c`. -/
theorem sub_nonneg_of_gradNormSq (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (c : ℝ)
    (hE : ∀ y, g.inner y (gradientFun (I := 𝓡 n) g f y) (gradientFun (I := 𝓡 n) g f y) =
      f y - c) (y : M) : 0 ≤ f y - c := by
  rw [← hE y]
  rcases eq_or_ne (gradientFun (I := 𝓡 n) g f y) 0 with hv | hv
  · rw [hv]
    simp
  · exact (g.pos y _ hv).le

/-- `df(V) = -√(f - c)` for `V = radialUnitField g f c`, also where `f = c`. -/
theorem mfderiv_radialUnitField (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (c : ℝ)
    (hE : ∀ y, g.inner y (gradientFun (I := 𝓡 n) g f y) (gradientFun (I := 𝓡 n) g f y) =
      f y - c) (y : M) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y (radialUnitField g f c y) = -Real.sqrt (f y - c) := by
  have h1 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y (gradientFun (I := 𝓡 n) g f y) = f y - c := by
    rw [← hE y]
    exact (Connection.gradFun_metricDual (I := 𝓡 n) g f y _).symm
  unfold radialUnitField
  rw [map_smul, h1]
  change -(Real.sqrt (f y - c))⁻¹ * (f y - c) = -Real.sqrt (f y - c)
  rw [neg_mul, inv_mul_eq_div, Real.div_sqrt]

/-- `|V|² ≤ 1` for `V = radialUnitField g f c`. -/
theorem inner_radialUnitField_le_one (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (c : ℝ)
    (hE : ∀ y, g.inner y (gradientFun (I := 𝓡 n) g f y) (gradientFun (I := 𝓡 n) g f y) =
      f y - c) (y : M) :
    g.inner y (radialUnitField g f c y) (radialUnitField g f c y) ≤ 1 := by
  unfold radialUnitField
  rw [map_smul, map_smul, _root_.smul_apply, hE y]
  change -(Real.sqrt (f y - c))⁻¹ * (-(Real.sqrt (f y - c))⁻¹ * (f y - c)) ≤ 1
  have hF := sub_nonneg_of_gradNormSq g f c hE y
  rw [show -(Real.sqrt (f y - c))⁻¹ * (-(Real.sqrt (f y - c))⁻¹ * (f y - c)) =
      (Real.sqrt (f y - c) ^ 2)⁻¹ * (f y - c) by ring, Real.sq_sqrt hF]
  rcases eq_or_lt_of_le hF with h | h
  · rw [← h]
    simp
  · rw [inv_mul_cancel₀ h.ne']

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Points near `q` in the manifold topology are near `q` in the Riemannian distance of `g`
(Mathlib's `eventually_riemannianEDist_lt` for the Riemannian bundle structure of `g`). -/
theorem eventually_riemannianEDistOf_lt_of_nhds (g : SmoothRiemannianMetric (𝓡 n) M) (q : M)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ y in 𝓝 q, riemannianEDistOf (I := 𝓡 n) g q y < ε := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact eventually_riemannianEDist_lt (𝓡 n) q hε

/-- `V` is smooth where `f > c`. -/
theorem radialUnitField_contMDiffAt (g : SmoothRiemannianMetric (𝓡 n) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) {y : M} (hy : 0 < f y - c) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent 1
      (fun x => (⟨x, radialUnitField g f c x⟩ : TangentBundle (𝓡 n) M)) y := by
  have hgrad := Connection.gradFun_contMDiff_total_section (I := 𝓡 n) g hf y
  have hsq : Real.sqrt (f y - c) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hφC : ContDiffAt ℝ ∞ (fun t => -(Real.sqrt (t - c))⁻¹) (f y) :=
    (((Real.contDiffAt_sqrt hy.ne').comp (f y) (contDiffAt_id.sub contDiffAt_const)).inv
      hsq).neg
  have hφ : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => -(Real.sqrt (f x - c))⁻¹) y :=
    hφC.contMDiffAt.comp y (hf y)
  exact (hφ.smul_section hgrad).of_le (by simp)

end RadialDescent

open RadialDescent

/-- **(D-2a)** `Box218RadialIntegralCurveDescentStatement`: an integral curve of `-∇r`,
`r = 2√(f - c)`, on `[0, r(a))` from `a` is a unit-speed descent curve with
`r(γ t) = r(a) - t`. -/
theorem box218RadialIntegralCurveDescent : Box218RadialIntegralCurveDescentStatement := by
  intro n M _ _ _ _ g f c hE a γ hγ0 hγ
  set R := 2 * Real.sqrt (f a - c) with hR
  have hF0 : ∀ y, 0 ≤ f y - c := sub_nonneg_of_gradNormSq g f c hE
  have hderAt : ∀ t ∈ Ioo 0 R, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (radialUnitField g f c (γ t))) := fun t ht =>
    (hγ.isMIntegralCurveAt (Ico_mem_nhds_iff.mpr ht)).hasMFDerivAt
  -- `h = f ∘ γ - c` solves `h' = -√h` on `(0, R)`
  have hder : ∀ t ∈ Ioo 0 R,
      HasDerivAt (fun τ => f (γ τ) - c) (-Real.sqrt (f (γ t) - c)) t := by
    intro t ht
    have hfd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) :=
      (f.contMDiff (γ t)).mdifferentiableAt (by simp)
    have h := hfd.hasMFDerivAt.comp t (hderAt t ht)
    have h' : HasDerivAt (f ∘ γ)
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) (radialUnitField g f c (γ t))) t := by
      have h'' : HasFDerivAt (f ∘ γ) (ContinuousLinearMap.toSpanSingleton ℝ
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) (radialUnitField g f c (γ t)) : ℝ)) t := by
        refine (hasMFDerivAt_iff_hasFDerivAt.mp h).congr_fderiv ?_
        refine ContinuousLinearMap.ext_ring ?_
        change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) ((1 : ℝ) • radialUnitField g f c (γ t)) =
          (1 : ℝ) • (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t) (radialUnitField g f c (γ t)) : ℝ)
        rw [one_smul, one_smul]
      exact h''
    rw [mfderiv_radialUnitField g f c hE] at h'
    exact h'.sub_const c
  -- the radial identity `h = (R - t)² / 4`
  have hrad : ∀ t ∈ Ico 0 R, f (γ t) - c = (R - t) ^ 2 / 4 := by
    have hcont : ContinuousOn (fun τ => (f (γ τ) - c - (R - τ) ^ 2 / 4) ^ 2) (Ico 0 R) := by
      have hfc : ContinuousOn (fun τ => f (γ τ)) (Ico 0 R) :=
        f.contMDiff.continuous.comp_continuousOn hγ.continuousOn
      exact ((hfc.sub continuousOn_const).sub (by fun_prop)).pow 2
    have hd : ∀ τ ∈ interior (Ico 0 R),
        HasDerivWithinAt (fun τ => (f (γ τ) - c - (R - τ) ^ 2 / 4) ^ 2)
          (2 * (f (γ τ) - c - (R - τ) ^ 2 / 4) * ((R - τ) / 2 - Real.sqrt (f (γ τ) - c)))
          (interior (Ico 0 R)) τ := by
      intro τ hτ
      rw [interior_Ico] at hτ
      have hq : HasDerivAt (fun σ : ℝ => (R - σ) ^ 2 / 4) (-((R - τ) / 2)) τ := by
        have h := (((hasDerivAt_id τ).const_sub R).pow 2).div_const 4
        convert h using 1 <;> first
          | rfl
          | (rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; simp only [id]; push_cast; ring)
      have h := ((hder τ hτ).sub hq).pow 2
      refine HasDerivAt.hasDerivWithinAt ?_
      convert h using 1
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      simp only [Pi.sub_apply]
      push_cast
      ring
    have hnonpos : ∀ τ ∈ interior (Ico 0 R),
        2 * (f (γ τ) - c - (R - τ) ^ 2 / 4) * ((R - τ) / 2 - Real.sqrt (f (γ τ) - c)) ≤ 0 := by
      intro τ hτ
      rw [interior_Ico] at hτ
      have hsq : Real.sqrt ((R - τ) ^ 2 / 4) = (R - τ) / 2 := by
        rw [show (R - τ) ^ 2 / 4 = ((R - τ) / 2) ^ 2 by ring]
        exact Real.sqrt_sq (by linarith [hτ.2])
      rcases le_total (f (γ τ) - c) ((R - τ) ^ 2 / 4) with hle | hle
      · have h1 := Real.sqrt_le_sqrt hle
        rw [hsq] at h1
        have h2 : f (γ τ) - c - (R - τ) ^ 2 / 4 ≤ 0 := by linarith
        have h3 : 0 ≤ (R - τ) / 2 - Real.sqrt (f (γ τ) - c) := by linarith
        nlinarith
      · have h1 := Real.sqrt_le_sqrt hle
        rw [hsq] at h1
        have h2 : 0 ≤ f (γ τ) - c - (R - τ) ^ 2 / 4 := by linarith
        have h3 : (R - τ) / 2 - Real.sqrt (f (γ τ) - c) ≤ 0 := by linarith
        nlinarith
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 R) hcont hd hnonpos
    intro t ht
    have h0 : (0 : ℝ) ∈ Ico 0 R := ⟨le_rfl, lt_of_le_of_lt ht.1 ht.2⟩
    have hle := hanti h0 ht ht.1
    have hE0 : f (γ 0) - c - (R - 0) ^ 2 / 4 = 0 := by
      rw [hγ0, hR, sub_zero, mul_pow, Real.sq_sqrt (hF0 a)]
      ring
    simp only [hE0] at hle
    have hsq0 : (f (γ t) - c - (R - t) ^ 2 / 4) ^ 2 = 0 :=
      le_antisymm (by simpa using hle) (sq_nonneg _)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq0)
  have hpos : ∀ t ∈ Ico 0 R, 0 < f (γ t) - c := fun t ht => by
    rw [hrad t ht]
    have : 0 < R - t := by linarith [ht.2]
    positivity
  -- interior distance bound
  have hC1 : ∀ t ∈ Ioo 0 R, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 γ t := fun t ht =>
    ((hγ.isMIntegralCurveAt (Ico_mem_nhds_iff.mpr ht)).contMDiffAt_two
      (radialUnitField_contMDiffAt g f.contMDiff c (hpos t (Ioo_subset_Ico_self ht)))).of_le
      (by norm_num)
  have hspeed : ∀ t ∈ Ioo 0 R, Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) ≤ 1 := by
    intro t ht
    rw [(hderAt t ht).mfderiv]
    change Real.sqrt (g.inner (γ t) ((1 : ℝ) • radialUnitField g f c (γ t))
      ((1 : ℝ) • radialUnitField g f c (γ t))) ≤ 1
    rw [one_smul]
    calc Real.sqrt (g.inner (γ t) (radialUnitField g f c (γ t)) (radialUnitField g f c (γ t)))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (inner_radialUnitField_le_one g f c hE (γ t))
      _ = 1 := Real.sqrt_one
  have hint : ∀ s t : ℝ, 0 < s → s ≤ t → t < R →
      riemannianEDistOf (I := 𝓡 n) g (γ s) (γ t) ≤ ENNReal.ofReal (t - s) := by
    intro s t hs hst htR
    have hcont : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc s t) := fun σ hσ =>
      (hC1 σ ⟨lt_of_lt_of_le hs hσ.1, lt_of_le_of_lt hσ.2 htR⟩).contMDiffWithinAt
    have h := riemannianEDistOf_le_of_curve_speed_bound (C := 1) g hst hcont
      (fun σ hσ => hspeed σ ⟨hs.trans hσ.1, hσ.2.trans htR⟩)
    rwa [ENNReal.ofReal_one, one_mul] at h
  refine ⟨?_, ?_⟩
  · intro s t hs hst htR
    rcases hs.lt_or_eq with hs' | hs'
    · exact hint s t hs' hst htR
    subst hs'
    rcases hst.lt_or_eq with ht' | ht'
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hR0 : 0 < R := ht'.trans htR
      have hcw : ContinuousWithinAt γ (Ico 0 R) 0 := hγ.continuousWithinAt ⟨le_rfl, hR0⟩
      have hnear := eventually_riemannianEDistOf_lt_of_nhds g (γ 0) (ENNReal.coe_pos.mpr hε)
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 R] 0 :=
        nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hR0) Ioo_subset_Ico_self)
      have hev := (hcw.tendsto.mono_left hle).eventually hnear
      obtain ⟨σ, hσ1, hσ2⟩ := (hev.and (Ioo_mem_nhdsGT ht')).exists
      calc riemannianEDistOf (I := 𝓡 n) g (γ 0) (γ t)
          ≤ riemannianEDistOf (I := 𝓡 n) g (γ 0) (γ σ) +
              riemannianEDistOf (I := 𝓡 n) g (γ σ) (γ t) :=
            riemannianEDistOf_triangle g _ _ _
        _ ≤ ε + ENNReal.ofReal (t - σ) := add_le_add hσ1.le (hint σ t hσ2.1 hσ2.2.le htR)
        _ ≤ ENNReal.ofReal (t - 0) + ε := by
            rw [add_comm]
            exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith [hσ2.1])) le_rfl
    · subst ht'
      rw [riemannianEDistOf_self]
      exact zero_le
  · intro t ht0 htR
    rw [hrad t ⟨ht0, htR⟩, show (R - t) ^ 2 / 4 = ((R - t) / 2) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    ring

end RicciFlow.Bamler.Structure
