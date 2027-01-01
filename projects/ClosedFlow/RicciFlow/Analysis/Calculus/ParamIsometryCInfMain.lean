/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.ParamIsometryCInfConvergence
import RicciFlow.Analysis.Calculus.ParamIsometryCInfBounds
import RicciFlow.Analysis.Calculus.ParamIsometryCInfADMConv
import RicciFlow.Analysis.Calculus.CInfConvergenceOfBounds

/-! # Parametrised isometries with a time vector converge in `C^∞`

Hamilton, *A compactness property for solutions of the Ricci flow* (1995), §4; Bamler II,
arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

`paramIsometryCInfConvergence_of_solvedField` proves `ParamIsometryCInfConvergenceStatement`
over Lane A's generic `SolvedFieldCPConvergenceStatement` (fields solving a coercive linear
system with right side tending to `0` tend to `0` in `C^∞`).

*Proof.* The space-time map `F̃_k (σ, z) = (σ, F_k (σ, z))` on `ℝ × ℝⁿ` is an isometry from
`paramIsoADM b_k t^b_k` to `paramIsoADM a_k t^a_k` (`paramIsoADM_pullback`: the isometry equation
and the time law are exactly the pullback identity of these metrics with shift and lapse `1`).
Both families tend to `m (q, v, w) + s s'` in `C^∞` (`paramIsoADM_tendsto`), which is smooth and
positive definite. `F̃_k` maps each compact `K ⊆ U` eventually into a closed thickening of `K`
inside `V`. So the isometry bootstrap on `ℝ × ℝⁿ` (`isometryDerivBounds_of_mapsTo_finDim`) bounds
every derivative of `F̃_k`, hence of `F_k`, on compacta, and Arzelà–Ascoli with the `C⁰` limit
(`mapCInfConvergenceOnCompacts_of_bounds`) gives `F_k → (σ, z) ↦ z` in `C^∞` on compacta.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.Analysis

/-- Local notation for `ℝⁿ` with its Euclidean structure. -/
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- **Parametrised isometries with a convergent time vector converge in `C^∞`**, over the
solved-field statement. See the module docstring. -/
theorem paramIsometryCInfConvergence_of_solvedField
    (hsf : Calculus.SolvedFieldCPConvergenceStatement.{0}) :
    ParamIsometryCInfConvergenceStatement := by
  intro n U V F a b m ta tb hU hV hUV hm hpos hmB haB hbB htaL htbL ha hb hta htb hasm hbsm
    htasm htbsm hiso hconv
  obtain ⟨hPa, hSa, hCa⟩ := paramIsoADM_tendsto hsf hV hm hpos haB htaL ha hta hasm htasm
  obtain ⟨hPb, hSb, hCb⟩ := paramIsoADM_tendsto hsf hU (fun x hx => hm x (hUV hx))
    (fun q hq => hpos q (hUV hq)) hbB htbL hb htb hbsm htbsm
  -- the limit space-time metric
  have hlim : (paramIsoADM m fun _ => 0) = fun x : (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) × (ℝ × 𝔼[n]) =>
      m (x.1.1, x.1.2, x.2.1.2, x.2.2.2) + x.2.1.1 * x.2.2.1 :=
    funext (paramIsoADM_zero m)
  have hlimc : ∀ W ⊆ V, ContDiffOn ℝ ∞ (paramIsoADM m fun _ => 0) (W ×ˢ univ) := by
    intro W hWV x hx
    rw [hlim]
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 := hm (x.1.1, x.1.2, x.2.1.2, x.2.2.2) (hWV hx.1)
    exact (h1.comp x (by fun_prop)).add (by fun_prop)
  have hlimpos : ∀ W ⊆ V, ∀ z ∈ W, ∀ X : ℝ × 𝔼[n], X ≠ 0 →
      0 < (paramIsoADM m fun _ => 0) (z, X, X) := by
    intro W hWV z hz X hX
    rw [paramIsoADM_zero]
    by_cases h2 : X.2 = 0
    · have h1 : X.1 ≠ 0 := fun h1 => hX (Prod.ext h1 h2)
      obtain ⟨B, hB⟩ := hmB z
      have h0 : m (z.1, z.2, X.2, X.2) = 0 := by
        rw [hB, h2, map_zero]
      dsimp only
      rw [h0, zero_add]
      exact mul_self_pos.2 h1
    · have := hpos z (hWV hz) X.2 h2
      dsimp only
      nlinarith [mul_self_nonneg X.1]
  -- the space-time maps
  set Ft : ℕ → ℝ × 𝔼[n] → ℝ × 𝔼[n] := fun k x => (x.1, F k x) with hFt
  have hmaps : ∀ K ⊆ U, IsCompact K → ∃ K₂ ⊆ V, IsCompact K₂ ∧
      ∀ᶠ k in atTop, MapsTo (Ft k) K K₂ := by
    intro K hKU hK
    obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV (hKU.trans hUV)
    refine ⟨cthickening δ K, hδV, hK.cthickening, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv K hKU hK) δ hδ] with k hk x hx
    refine Metric.mem_cthickening_of_dist_le (Ft k x) x δ K hx ?_
    simp only [hFt, Prod.dist_eq, dist_self]
    exact max_le hδ.le (by rw [dist_comm]; exact (hk x hx).le)
  have hisoFt : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (Ft k) x ∧
      ∀ X Y, paramIsoADM (b k) (tb k) (x, X, Y) = paramIsoADM (a k) (ta k)
        (Ft k x, fderiv ℝ (Ft k) x X, fderiv ℝ (Ft k) x Y) := by
    intro K hKU hK
    obtain ⟨K₂, hK₂V, hK₂, hK₂m⟩ := hmaps K hKU hK
    filter_upwards [hiso K hKU hK, hPb K hKU hK, hPa K₂ hK₂V hK₂, hK₂m] with k h1 h2 h3 h4 x hx
    obtain ⟨hFx, hisx, htx⟩ := h1 x hx
    set D := fderiv ℝ (F k) x with hDdef
    have hFd : HasFDerivAt (F k) D (x.1, x.2) := (hFx.differentiableAt (by simp)).hasFDerivAt
    have hG : fderiv ℝ (fun z => F k (x.1, z)) x.2 =
        D.comp (ContinuousLinearMap.inr ℝ ℝ 𝔼[n]) :=
      (hFd.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)).fderiv
    have hP : fderiv ℝ (fun σ => F k (σ, x.2)) x.1 1 = D (1, 0) := by
      have hl : HasFDerivAt (fun σ => F k (σ, x.2))
          (D.comp (ContinuousLinearMap.inl ℝ ℝ 𝔼[n])) x.1 :=
        hFd.comp x.1 (hasFDerivAt_prodMk_left x.1 x.2)
      rw [hl.fderiv]
      rfl
    have hFtd : HasFDerivAt (Ft k) ((ContinuousLinearMap.fst ℝ ℝ 𝔼[n]).prod D) x :=
      hasFDerivAt_fst.prodMk (hFx.differentiableAt (by simp)).hasFDerivAt
    refine ⟨contDiffAt_fst.prodMk hFx, fun X Y => ?_⟩
    rw [hG] at hisx
    rw [hG, hP] at htx
    have hpull := paramIsoADM_pullback (x := x) (y := (x.1, F k x)) (haB k _) (hbB k x)
      (htaL k _) (htbL k x) (paramIsoForm_invertible (haB k _) (h3 _ (h4 hx)))
      (paramIsoForm_invertible (hbB k x) (h2 x hx))
      (D.comp (ContinuousLinearMap.inr ℝ ℝ 𝔼[n])) (D (1, 0)) hisx htx X Y
    have hDX : ∀ Z : ℝ × 𝔼[n], D Z = Z.1 • D (1, 0) +
        D.comp (ContinuousLinearMap.inr ℝ ℝ 𝔼[n]) Z.2 := by
      intro Z
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [hFtd.fderiv]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst']
    rw [hDX X, hDX Y]
    exact hpull
  have hbnd := isometryDerivBounds_of_mapsTo_finDim U V Ft
    (fun k => paramIsoADM (a k) (ta k)) (fun k => paramIsoADM (b k) (tb k))
    (paramIsoADM m fun _ => 0) (paramIsoADM m fun _ => 0) hU hV (hlimc V subset_rfl)
    (hlimpos V subset_rfl) (fun z => paramIsoADM_bilinear _ (hmB z)) (hlimc U hUV)
    (hlimpos U hUV) (fun z => paramIsoADM_bilinear _ (hmB z))
    (fun k z => paramIsoADM_bilinear _ (haB k z)) (fun k z => paramIsoADM_bilinear _ (hbB k z))
    hCa hCb hSa hSb hisoFt hmaps
  refine mapCInfConvergenceOnCompacts_of_bounds hU (fun K hKU hK => ?_) (fun K hKU hK r => ?_)
    (fun z hz => (hconv {z} (singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at
      (mem_singleton z))
  · filter_upwards [hiso K hKU hK] with k hk z hz
    exact (hk z hz).1
  · obtain ⟨C, hC⟩ := hbnd K hKU hK r
    refine ⟨C, ?_⟩
    filter_upwards [hC, hisoFt K hKU hK] with k hk hk' z hz
    have hcomp : F k = (ContinuousLinearMap.snd ℝ ℝ 𝔼[n]) ∘ Ft k := rfl
    rw [hcomp]
    calc ‖iteratedFDeriv ℝ r ((ContinuousLinearMap.snd ℝ ℝ 𝔼[n]) ∘ Ft k) z‖
        ≤ ‖ContinuousLinearMap.snd ℝ ℝ 𝔼[n]‖ * ‖iteratedFDeriv ℝ r (Ft k) z‖ :=
          (ContinuousLinearMap.snd ℝ ℝ 𝔼[n]).norm_iteratedFDeriv_comp_left
            ((hk' z hz).1.of_le (mod_cast le_top)) le_rfl
      _ ≤ 1 * C := by
          gcongr
          · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
              simpa using norm_snd_le y
          · exact hk z hz
      _ = C := one_mul C

end RicciFlow.Analysis
