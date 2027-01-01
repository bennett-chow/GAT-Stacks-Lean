/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HomothetyFlowDomainSmoothSplit
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! # Box 2.18, (HD-2L′): a `C¹` conformal map is locally `λ`-Lipschitz for `d_g`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.
The frozen child (HD-2L) `RiemannianConformalLocalLipschitzStatement`
(`HomothetyFlowConformalSplit.lean`) asks only for differentiability of `Φ` on `U`. Mathlib's
`riemannianEDist` is an infimum over `C¹` paths, and for a merely differentiable `Φ` the image
`Φ ∘ σ` of a `C¹` path need not be `C¹`. This file proves the add-only primed sibling (HD-2L′)
`RiemannianConformalLocalLipschitzStatement'`, with the extra hypothesis `ContMDiffOn 1 Φ U`.

* `riemannianConformalLocalLipschitz'`: (HD-2L′), PROVED. A `d_g`-ball `B(p, c)` lies in `U`
  (`setOfPred_riemannianEDist_lt_subset_nhds`); on `V = B(p, c/4)` a `C¹` path from `x` to `y` of
  length `< r ≤ c/2` stays in `B(p, c)`; `Φ` maps it to a `C¹` path of length `λ` times its length.
* `homothetyFlowMap_contMDiffOn`: `Φ_τ` is `C¹` on the open `D_τ` (TauCeti maximal flow, J514).
* `coneRadialFlowLocalHalf_of_children'`: (HD-2) over (Hv-1), (Hv-2) and (HD-2L′).
* `coneRadialFlowLocalHalf_of_jacobiInner`: (HD-2) over (Cf-2) alone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Manifold Bundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **(HD-2L′): a `C¹` conformal map is locally `λ`-Lipschitz for `d_g`.** As (HD-2L)
`RiemannianConformalLocalLipschitzStatement`, with `Φ` moreover `C¹` on the open set `U`. -/
def RiemannianConformalLocalLipschitzStatement' : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (lam : ℝ), 0 < lam →
    ∀ (U : Set M) (Φ : M → M), IsOpen U → ContMDiffOn (𝓡 n) (𝓡 n) 1 Φ U →
    (∀ a ∈ U, MDifferentiableAt (𝓡 n) (𝓡 n) Φ a ∧
      ∀ v w : TangentSpace (𝓡 n) a,
        g.inner (Φ a) (mfderiv (𝓡 n) (𝓡 n) Φ a v) (mfderiv (𝓡 n) (𝓡 n) Φ a w) =
          lam ^ 2 * g.inner a v w) →
    ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
      riemannianEDistOf (I := 𝓡 n) g (Φ x) (Φ y) ≤
        ENNReal.ofReal lam * riemannianEDistOf (I := 𝓡 n) g x y

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **(HD-2L′) PROVED.** Take `c > 0` with `B(p, c) ⊆ U` and `V = B(p, c/4)`. For `x, y ∈ V`
and `d(x, y) < r ≤ c/2`, a `C¹` path `σ` from `x` to `y` of length `< r` stays in `B(p, c)`
(`d(p, σ t) ≤ d(p, x) + L(σ|[0,t])`), so `Φ ∘ σ` is `C¹` with speed `λ |σ'|` and
`d(Φ x, Φ y) ≤ λ r`. Let `r ↓ d(x, y)`. -/
theorem riemannianConformalLocalLipschitz' : RiemannianConformalLocalLipschitzStatement' := by
  intro n M _ _ _ _ g lam hlam U Φ hU hΦ hconf p hp
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 n)
  have : RegularSpace M := inferInstance
  obtain ⟨c, hc, hcU⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 n) (hU.mem_nhds hp)
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.mpr hc
  set B : ℝ≥0∞ := ENNReal.ofReal ((c : ℝ) / 2) with hB
  have hV := eventually_riemannianEDist_lt (𝓡 n) p
    (c := ENNReal.ofReal ((c : ℝ) / 4)) (ENNReal.ofReal_pos.2 (by positivity))
  refine ⟨_, hV, fun x hx y hy => ?_⟩
  change riemannianEDist (𝓡 n) p x < _ at hx
  change riemannianEDist (𝓡 n) p y < _ at hy
  change riemannianEDist (𝓡 n) (Φ x) (Φ y) ≤ ENNReal.ofReal lam * riemannianEDist (𝓡 n) x y
  set L : ℝ≥0∞ := ENNReal.ofReal lam with hL
  have hL0 : L ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  have hLt : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hDB : riemannianEDist (𝓡 n) x y < B := by
    calc riemannianEDist (𝓡 n) x y ≤ riemannianEDist (𝓡 n) x p + riemannianEDist (𝓡 n) p y :=
          riemannianEDist_triangle
      _ < ENNReal.ofReal ((c : ℝ) / 4) + ENNReal.ofReal ((c : ℝ) / 4) := by
          rw [riemannianEDist_comm]; exact ENNReal.add_lt_add hx hy
      _ = B := by
          rw [hB, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- the key estimate for one admissible radius `r`
  have key : ∀ r, riemannianEDist (𝓡 n) x y < r → r ≤ B →
      riemannianEDist (𝓡 n) (Φ x) (Φ y) ≤ L * r := by
    intro r hr hrB
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (I := 𝓡 n) hr
    have himg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
      intro t ht
      apply hcU
      change riemannianEDist (𝓡 n) p (γ t) < ((c : ℝ≥0) : ℝ≥0∞)
      have h1 : riemannianEDist (𝓡 n) x (γ t) < B := by
        calc riemannianEDist (𝓡 n) x (γ t) ≤ pathELength (𝓡 n) γ 0 t :=
              riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl
                ht.1
          _ ≤ pathELength (𝓡 n) γ 0 1 := pathELength_mono le_rfl ht.2
          _ < r := hlen
          _ ≤ B := hrB
      calc riemannianEDist (𝓡 n) p (γ t)
          ≤ riemannianEDist (𝓡 n) p x + riemannianEDist (𝓡 n) x (γ t) :=
            riemannianEDist_triangle
        _ < ENNReal.ofReal ((c : ℝ) / 4) + B := ENNReal.add_lt_add hx h1
        _ ≤ ((c : ℝ≥0) : ℝ≥0∞) := by
            rw [hB, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by linarith)
    have hΦγ : CMDiff[Icc (0 : ℝ) 1] 1 (Φ ∘ γ) := hΦ.comp hγ himg
    have hlenΦ : pathELength (𝓡 n) (Φ ∘ γ) 0 1 = L * pathELength (𝓡 n) γ 0 1 := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
        ← lintegral_const_mul' _ _ hLt]
      refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      have hγt : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t :=
        (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
      have hγU := himg t (Ioo_subset_Icc_self ht)
      rw [mfderiv_comp_apply t (hconf (γ t) hγU).1 hγt]
      have hn : ‖mfderiv (𝓡 n) (𝓡 n) Φ (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)‖ =
          lam * ‖mfderiv 𝓘(ℝ) (𝓡 n) γ t 1‖ := by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
        change Real.sqrt (g.inner _ _ _) = lam * Real.sqrt (g.inner _ _ _)
        rw [(hconf (γ t) hγU).2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
      rw [← ofReal_norm, ← ofReal_norm, hn, ENNReal.ofReal_mul hlam.le]
    calc riemannianEDist (𝓡 n) (Φ x) (Φ y) ≤ pathELength (𝓡 n) (Φ ∘ γ) 0 1 :=
          riemannianEDist_le_pathELength hΦγ (by simp [hγ0]) (by simp [hγ1]) zero_le_one
      _ = L * pathELength (𝓡 n) γ 0 1 := hlenΦ
      _ ≤ L * r := mul_le_mul_right hlen.le L
  have hdiv : riemannianEDist (𝓡 n) (Φ x) (Φ y) / L ≤ riemannianEDist (𝓡 n) x y := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    have hr' : riemannianEDist (𝓡 n) x y < min r B := lt_min hr hDB
    exact (ENNReal.div_le_of_le_mul' (key _ hr' (min_le_right _ _))).trans (min_le_left _ _)
  rw [mul_comm]
  exact (ENNReal.div_le_iff hL0 hLt).1 hdiv

section Homothety

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **`Φ_τ` is `C¹` on the open flow domain `D_τ`** (`τ ≥ 0`): it agrees on `D_τ` with the
time-`τ` maximal flow of `W = -2∇f`, which is smooth on the open maximal flow domain (TauCeti). -/
theorem homothetyFlowMap_contMDiffOn (g : SmoothRiemannianMetric (𝓡 n) M)
    (f : C^∞⟮𝓡 n, M; ℝ⟯) {τ : ℝ} (hτ : 0 ≤ τ) :
    ContMDiffOn (𝓡 n) (𝓡 n) 1 (homothetyFlowMap g f τ) (homothetyFlowDomain g f τ) := by
  have hv := (contMDiff_coneRadialHomothetyField g f).of_le 
    (show (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)
  have hFopen := TauCeti.isOpen_maximalIntegralCurveFlowDomain hv
  have hDopen := (homothetyFlowDomainSmooth M g f τ hτ).1
  have hsm := TauCeti.contMDiffOn_maximalIntegralCurve (n := 1) le_rfl hv
  intro a ha
  have hmem : (a, τ) ∈ TauCeti.maximalIntegralCurveFlowDomain (coneRadialHomothetyField g f) := by
    rw [homothetyFlowDomain_eq_preimage g f hτ] at ha
    exact ha
  have hat := (hsm.contMDiffAt (hFopen.mem_nhds hmem)).comp a
    (contMDiffAt_id.prodMk contMDiffAt_const)
  refine (hat.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hDopen.mem_nhds ha] with x hx
  exact homothetyFlowMap_eq_maximalIntegralCurve g f hτ hx

end Homothety

/-- **(HD-2) over (Hv-1), (Hv-2) and (HD-2L′).** As `coneRadialFlowLocalHalf_of_children`, with
the `C¹` hypothesis of (HD-2L′) supplied by `homothetyFlowMap_contMDiffOn`. -/
theorem coneRadialFlowLocalHalf_of_children' (huniq : HomothetyFlowCurveUniqueStatement)
    (hconf : HomothetyFlowConformalStatement)
    (hlip : RiemannianConformalLocalLipschitzStatement') :
    ConeRadialFlowLocalHalfStatement := by
  intro n M _ _ _ _ g f hhess γ hγ
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨hopen, hD⟩ := hconf M g f hhess (Real.log 2) hlog
  have h4 : Real.exp (-2 * Real.log 2) = (1 / 2 : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; push_cast; ring, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  obtain ⟨V, hV, hVlip⟩ := hlip M g (1 / 2) (by norm_num) _ _ hopen
    (homothetyFlowMap_contMDiffOn g f hlog)
    (fun a ha => ⟨(hD a ha).1, fun v w => by rw [(hD a ha).2 v w, h4]⟩) (γ 0) ⟨γ, rfl, hγ⟩
  refine ⟨V, hV, fun γ₁ γ₂ h₁ h₂ hγ₁ hγ₂ => ?_⟩
  rw [← homothetyFlowMap_eq_of_isMIntegralCurveOn huniq g f hlog hγ₁,
    ← homothetyFlowMap_eq_of_isMIntegralCurveOn huniq g f hlog hγ₂]
  calc _ ≤ ENNReal.ofReal (1 / 2) * riemannianEDistOf (I := 𝓡 n) g (γ₁ 0) (γ₂ 0) :=
        hVlip _ h₁ _ h₂
    _ = _ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv,
          mul_comm]

/-- **(HD-2) over (Cf-2) alone.** (Hv-1) `homothetyFlowCurveUnique`, (Cf-1)
`homothetyFlowDomainSmooth` and (HD-2L′) are proved, and (Hv-2) follows from (Cf-1) and (Cf-2). -/
theorem coneRadialFlowLocalHalf_of_jacobiInner (hjac : HomothetyFlowJacobiInnerStatement) :
    ConeRadialFlowLocalHalfStatement :=
  coneRadialFlowLocalHalf_of_children' homothetyFlowCurveUnique
    (homothetyFlowConformal_of_children homothetyFlowDomainSmooth hjac)
    riemannianConformalLocalLipschitz'

end RicciFlow.Bamler.Structure
