/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchSliceProof
import RicciFlow.Bamler.Structure.RiemannianTransplantChangeOfVariablesChildren
import RicciFlow.Bamler.Structure.Thm1550RowTransplantRegularityProof

/-! # Theorem 15.60, the pinch of the row slices: (P3) over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
proof, TeX lines 5470–5479. `thm1560RowTransplantPinchGradient_of_children` proves the frozen
leaf (P3) `Thm1560RowTransplantPinchGradientStatement E` (`Thm1560RowTransplantPinchChildren`)
over (P2) `Thm1560RowTransplantPinchJacobianStatement E` and two children frozen here:

* (P3a) `Thm1560RowTransplantPinchGradientLowerStatement E`: `g_{s₀} ≤ λ Ψ^* g_k(T_k + σ)` on
  `supp v`, uniformly in `k` and in the window, for the `s₀`-slice `Ψ = Ψ^β_{k,s₀}`;
* (P3b) `Thm1560RowTransplantPinchGradientJacobianStatement E`: `|∇J_k|²_{g_{s₀}} ≤ Λ` on
  `supp v`, `J_k` the Jacobian of `Ψ^β_{k,s₀}` against `g_k(T_k + s₀)`.

*Assembly.* By (P1) (`thm1560RowTransplantPinchSlice`), at `σ = s₀`, `Ψ` is eventually smooth,
injective, with bijective differential on an open `U ⊇ supp v`, so `J > 0` is smooth on `U`
(`riemannianTransplantJacobian_pos_contMDiffOn`) and `w = v / J` is smooth with
`supp w ⊆ supp v`. By (P2), `J ≥ 1/2` on `supp v`; with (P3b),
`|∇w|² ≤ 2 v² J⁻⁴ |∇J|² + 2 J⁻² |∇v|² ≤ 32 B² Λ + 8 G_v`. The transplant over `supp v` equals
the one over `supp w` (`thm1560PG_transplant_congr_set`), and `thm1560PG_transplant_gradient_le`
(the `λ`-form of `thm1550Transplant_gradient_le`) with (P3a) gives `|∇e|² ≤ λ (32 B² Λ + 8 G_v)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Generic lemmas -/

section Generic

/-- The transplant does not see the choice of a set `S` between `supp w` and the injectivity
domain. -/
theorem thm1560PG_transplant_congr_set {N P : Type*} [TopologicalSpace N] {m : N → P}
    {U S : Set N} {w : N → ℝ} (hinj : InjOn m U) (hSU : S ⊆ U) (hwS : tsupport w ⊆ S) :
    thm1550Transplant m S w = thm1550Transplant m (tsupport w) w := by
  have h0S : ∀ q ∉ S, w q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport fun h => hq (hwS h)
  funext x
  by_cases hx : x ∈ m '' tsupport w
  · obtain ⟨q, hq, rfl⟩ := hx
    rw [thm1550Transplant_apply_of_injOn hinj hSU h0S (hSU (hwS hq)),
      thm1550Transplant_apply_of_injOn hinj (hwS.trans hSU)
        (fun _ h => image_eq_zero_of_notMem_tsupport h) (hSU (hwS hq))]
  · rw [thm1550Transplant_eq_zero_of_notMem hx]
    by_cases hx' : x ∈ m '' S
    · obtain ⟨q, hq, rfl⟩ := hx'
      rw [thm1550Transplant_apply_of_injOn hinj hSU h0S (hSU hq)]
      exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨q, h, rfl⟩
    · exact thm1550Transplant_eq_zero_of_notMem hx'

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

/-- **The gradient of the transplant, `λ`-form.** If `g ≤ λ m^* g'` on `supp w` and
`|∇w|²_g ≤ G` there, then `|∇e|²_{g'} ≤ λ G` everywhere (`thm1550Transplant_gradient_le` is
`λ = 2`). -/
theorem thm1560PG_transplant_gradient_le [T2Space P] (g : SmoothRiemannianMetric (𝓡 d) N)
    (g' : SmoothRiemannianMetric 𝓘(ℝ, E) P) {m : N → P} {U : Set N} {w : N → ℝ} {G l : ℝ}
    (hU : IsOpen U) (hm : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ m U) (hinj : InjOn m U)
    (hloc : ∀ q ∈ tsupport w, IsLocalDiffeomorphAt (𝓡 d) 𝓘(ℝ, E) ∞ m q)
    (hw : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ w) (hwc : HasCompactSupport w) (hwU : tsupport w ⊆ U)
    (hl : 0 < l)
    (hlow : ∀ q ∈ tsupport w, ∀ Y : TangentSpace (𝓡 d) q, g.inner q Y Y ≤
      l * g'.inner (m q) (mfderiv (𝓡 d) 𝓘(ℝ, E) m q Y) (mfderiv (𝓡 d) 𝓘(ℝ, E) m q Y))
    (hG0 : 0 ≤ G)
    (hG : ∀ q ∈ tsupport w, g.inner q (gradientFun g w q) (gradientFun g w q) ≤ G) (z : P) :
    g'.inner z (gradientFun g' (thm1550Transplant m (tsupport w) w) z)
      (gradientFun g' (thm1550Transplant m (tsupport w) w) z) ≤ l * G := by
  set e := thm1550Transplant m (tsupport w) w with he
  have hcl : IsClosed (m '' tsupport w) :=
    (IsCompact.image_of_continuousOn hwc (hm.continuousOn.mono hwU)).isClosed
  by_cases hz : z ∈ m '' tsupport w
  · obtain ⟨q, hq, rfl⟩ := hz
    have hl' := hloc q hq
    have hed : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ e :=
      thm1550Transplant_contMDiff hU hm hinj hloc hw hwc hwU
    set X := gradientFun g' e (m q) with hX
    obtain ⟨Y, hY⟩ : ∃ Y : TangentSpace (𝓡 d) q, mfderiv (𝓡 d) 𝓘(ℝ, E) m q Y = X :=
      ⟨(hl'.mfderivToContinuousLinearEquiv (by simp)).symm X,
        (hl'.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply X⟩
    have heq : e ∘ m =ᶠ[𝓝 q] w := by
      filter_upwards [hU.mem_nhds (hwU hq)] with y hy
      exact thm1550Transplant_apply_of_injOn hinj hwU
        (fun _ h => image_eq_zero_of_notMem_tsupport h) hy
    have hmv : mvfderiv (𝓡 d) (e ∘ m) q = mvfderiv (𝓡 d) w q := by
      unfold mvfderiv
      rw [heq.mfderiv_eq, heq.eq_of_nhds]
      rfl
    have hA : g'.inner (m q) X X = g.inner q (gradientFun g w q) Y := by
      rw [inner_gradientFun g w q Y, ← hmv, ← hY,
        MDifferentiableAt.mvfderiv_comp_apply ((hed (m q)).mdifferentiableAt (by simp))
          (hl'.mdifferentiableAt (by simp)), hY, hX, inner_gradientFun]
    have hb := hlow q hq Y
    rw [hY, hA] at hb
    have h0 := metric_inner_self_nonneg g q (l • gradientFun g w q - Y)
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h0
    rw [g.symm q Y (gradientFun g w q)] at h0
    have hGq := hG q hq
    rw [hA]
    have h1 : l * g.inner q (gradientFun g w q) Y ≤ l * (l * G) := by
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGq hl.le) hl.le]
    exact le_of_mul_le_mul_left h1 hl
  · have hz0 : e =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hcl.isOpen_compl.mem_nhds hz] with y hy
      exact thm1550Transplant_eq_zero_of_notMem hy
    rw [gradientFun_eq_zero_of_mfderiv_eq_zero g' e
      (by rw [hz0.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero])]
    simp only [map_zero]
    nlinarith [mul_nonneg hl.le hG0]

/-- **The gradient of a quotient.** At a point where `v`, `J` are differentiable, `J ≥ 1/2`,
`|v| ≤ B`, `|∇v|² ≤ G_v`, `|∇J|² ≤ Λ`: `|∇(v / J)|² ≤ 32 B² Λ + 8 G_v`. -/
theorem thm1560PG_gradient_div_le (g : SmoothRiemannianMetric (𝓡 d) N) {v J : N → ℝ} {p : N}
    (hv : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) v p) (hJ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) J p)
    (hJ2 : 1 / 2 ≤ J p) {B Gv Λ : ℝ} (hB : |v p| ≤ B)
    (hGv : g.inner p (gradientFun g v p) (gradientFun g v p) ≤ Gv)
    (hΛ : g.inner p (gradientFun g J p) (gradientFun g J p) ≤ Λ) :
    g.inner p (gradientFun g (fun q => v q / J q) p) (gradientFun g (fun q => v q / J q) p) ≤
      32 * B ^ 2 * Λ + 8 * Gv := by
  have hJp : 0 < J p := by linarith
  have hfun : (fun q => v q / J q) = fun q => v q * J q ^ (-1 : ℝ) := by
    funext q
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hm2 : J p ^ ((-1 : ℝ) - 1) = (J p)⁻¹ ^ 2 := by
    rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hJp.le, Real.rpow_two, inv_pow]
  rw [hfun, gradientFun_mul g hv (mdifferentiableAt_rpow (-1) hJ hJp),
    gradientFun_rpow g (-1) hJ hJp, smul_smul, hm2, Real.rpow_neg_one]
  set b := (J p)⁻¹ with hb
  set a := v p * (-1 * b ^ 2) with ha
  set X := gradientFun g J p with hX
  set W := gradientFun g v p with hW
  have hb0 : 0 ≤ b := inv_nonneg.2 hJp.le
  have hb2 : b ≤ 2 := by
    rw [hb, inv_le_comm₀ hJp (by norm_num)]
    linarith
  have hbb : b * b ≤ 4 := by
    have := mul_le_mul hb2 hb2 hb0 (by norm_num)
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hvv : v p * v p ≤ B ^ 2 := by
    rw [← abs_mul_abs_self (v p), sq]
    exact mul_le_mul hB hB (abs_nonneg _) hB0
  have haa : a * a ≤ 16 * B ^ 2 := by
    have : a * a = v p * v p * ((b * b) * (b * b)) := by rw [ha]; ring
    rw [this]
    have h4 : (b * b) * (b * b) ≤ 16 := by
      have := mul_le_mul hbb hbb (mul_nonneg hb0 hb0) (by norm_num)
      linarith
    have := mul_le_mul hvv h4 (mul_nonneg (mul_nonneg hb0 hb0) (mul_nonneg hb0 hb0))
      (sq_nonneg B)
    linarith
  have hXX := metric_inner_self_nonneg g p X
  have hWW := metric_inner_self_nonneg g p W
  have h1 : a * a * g.inner p X X ≤ 16 * B ^ 2 * Λ :=
    mul_le_mul haa hΛ hXX (by positivity)
  have h2 : b * b * g.inner p W W ≤ 4 * Gv := mul_le_mul hbb hGv hWW (by norm_num)
  have h0 := metric_inner_self_nonneg g p (a • X - b • W)
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h0
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm p W X] at h0 ⊢
  nlinarith

end Generic

/-! ## The two children -/

variable (E) in
/-- **(P3a), rows: the `s₀`-slice is uniformly expanding for the metrics of the window.** Over
the binders of (P3): there is `λ > 0` with `g_{s₀}(Y, Y) ≤ λ g_k(T_k + σ)(dΨ Y, dΨ Y)` on
`supp v`, `Ψ = Ψ^β_{k,s₀}`, for large `k` and every `σ` in the window.

*Route.* At `σ = s₀` this is the `C⁰` part of `slice_metric` (`λ = 2`, as in
`thm1550RTR_exists_open_slice_lower`). For `σ ≠ s₀` the point `Ψ(p)` is read at time
`T_k + σ` along the static worldline of `M_k`: by `time_vector` (`ψ_* ∂_t - ∂_t → 0` in `C¹` on
the compactum `c₀(L₀ × window)` of `W_β`, `L₀` a compact neighbourhood of `supp v`), the
point `Ψ(p)` is `Ψ^β_{k,σ}(y_k(σ))` with `y_k(σ) → p` and `d(y_k(σ))/dp → id` uniformly; then
`joint_metric` (`C⁰`) gives `Ψ^* g_k(T_k + σ) → g_σ` uniformly, and `g_σ`, `g_{s₀}` are
equivalent on the compact `supp v × window` (smooth chart Ricci flow).

*Refute pass.* Non-vacuity: as (P3). Static flat `T⁴` row: `λ = 2`. Shrinking cylinder: the
metrics on the window are uniformly equivalent, true. Junk: `mfderiv` is the true differential
at `p ∈ supp v` for large `k` (P1). The constant is chosen before `k`. Verdict: true. -/
def Thm1560RowTransplantPinchGradientLowerStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → ∀ α β : A.ι,
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ), s₀ < s₁ →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
        ∀ (L : Set c₁.Carrier) (δ : ℝ), IsCompact L → 0 < δ →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
          σ ∈ interior c₀.times ∧ σ + (s₁ - s₀) ∈ interior c₁.times) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ + (s₁ - s₀) ∈ c₁.times, ∀ q ∈ L,
          c₁.toSpaceTime (q, ⟨σ + (s₁ - s₀), hσ⟩) ∈ A.dom α) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ ∈ c₀.times, ∀ p ∈ tsupport v,
          c₀.toSpaceTime (p, ⟨σ, hσ⟩) ∈ A.dom β) →
          ∃ l : ℝ, 0 < l ∧ ∀ᶠ k in atTop, ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ p ∈ tsupport v,
            ∀ W : TangentSpace (𝓡 c₀.dim) p, (c₀.metric s₀).inner p W W ≤
              l * ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)).inner
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀ p)
                (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E)
                  (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀) p W)
                (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E)
                  (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀) p W)

variable (E) in
/-- **(P3b), rows: the Jacobians of the `s₀`-slices have a `k`-uniform gradient bound on
`supp v`.** Over the binders of (P3).

*Route.* Cover `supp v` by finitely many charts `c'` with compacta `K ⊆ c'.target`; by
`slice_metric` at `p = 1` (`c₀(supp v, s₀) ⊆ W_β` by the window binder at `σ = s₀`) the
coordinate metrics of `Ψ^* g_k(T_k + s₀)` converge in `C¹` to those of `g_{s₀}`; `J_k` is
`√(det(Ψ^* g_k) / det g_{s₀})` in the chart basis (`riemannianTransplant_density_eq_jacobian`,
`riemannianTransplant_gramDet_ratio`), a smooth function of the coefficients on the compact set
of positive definite matrices they eventually lie in, so `J_k → 1` in `C¹` on `supp v`.

*Refute pass.* Non-vacuity: as (P3). Static flat `T⁴` row: `J ≡ 1`, `Λ = 0`. Junk: off the
differentiability set `gradientFun` is `0`; on `supp v` the slice is a local diffeomorphism for
large `k` (P1). The constant is chosen before `k`. `hflat` is not used. Verdict: true. -/
def Thm1560RowTransplantPinchGradientJacobianStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → ∀ α β : A.ι,
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ), s₀ < s₁ →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
        ∀ (L : Set c₁.Carrier) (δ : ℝ), IsCompact L → 0 < δ →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ),
          σ ∈ interior c₀.times ∧ σ + (s₁ - s₀) ∈ interior c₁.times) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ + (s₁ - s₀) ∈ c₁.times, ∀ q ∈ L,
          c₁.toSpaceTime (q, ⟨σ + (s₁ - s₀), hσ⟩) ∈ A.dom α) →
        (∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ hσ : σ ∈ c₀.times, ∀ p ∈ tsupport v,
          c₀.toSpaceTime (p, ⟨σ, hσ⟩) ∈ A.dom β) →
          ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ k in atTop, ∀ p ∈ tsupport v,
            (c₀.metric s₀).inner p
              (gradientFun (c₀.metric s₀) (riemannianTransplantJacobian (c₀.metric s₀)
                ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s₀))
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀)) p)
              (gradientFun (c₀.metric s₀) (riemannianTransplantJacobian (c₀.metric s₀)
                ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s₀))
                (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀)) p) ≤ Λ

/-! ## The closer -/

/-- **(P3) over (P2), (P3a), (P3b).** -/
theorem thm1560RowTransplantPinchGradient_of_children
    (h2 : Thm1560RowTransplantPinchJacobianStatement.{u} E)
    (hLow : Thm1560RowTransplantPinchGradientLowerStatement.{u} E)
    (hJac : Thm1560RowTransplantPinchGradientJacobianStatement.{u} E) :
    Thm1560RowTransplantPinchGradientStatement.{u} E := by
  intro _ Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀ h01
    v hv hvc L δ hL hδ htimes hWα hWβ
  have hP1 := thm1560RowTransplantPinchSlice Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat
    κ hκ A hflat α β c₁ c₀ s₁ s₀ h01 v hv hvc L δ hL hδ htimes hWα hWβ
  have hP2 := h2 Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β c₁ c₀ s₁ s₀
    h01 v hv hvc L δ hL hδ htimes hWα hWβ (1 / 2) (by norm_num)
  obtain ⟨l, hl, hlow⟩ := hLow Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β
    c₁ c₀ s₁ s₀ h01 v hv hvc L δ hL hδ htimes hWα hWβ
  obtain ⟨Λ, hΛ0, hΛ⟩ := hJac Y Z hlim hRic φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β
    c₁ c₀ s₁ s₀ h01 v hv hvc L δ hL hδ htimes hWα hWβ
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  -- the gradient bound of `v`
  obtain ⟨Gv, hGv0, hGv⟩ : ∃ G : ℝ, 0 ≤ G ∧ ∀ q ∈ tsupport v,
      (c₀.metric s₀).inner q (gradientFun (c₀.metric s₀) v q)
        (gradientFun (c₀.metric s₀) v q) ≤ G := by
    let X : ContMDiffSection (𝓡 c₀.dim) (EuclideanSpace ℝ (Fin c₀.dim)) ∞
        (TangentSpace (𝓡 c₀.dim) : c₀.Carrier → Type _) :=
      ⟨fun q => gradientFun (c₀.metric s₀) v q, gradientFun_smooth (c₀.metric s₀) hv⟩
    have hc := (contMDiff_metric_inner (c₀.metric s₀) X X).continuous
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hvc hc.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
    have h := hC q hq
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  -- the sup bound of `v`
  obtain ⟨Cv, hCv⟩ := hv.continuous.bounded_above_of_compact_support hvc
  have hB : ∀ q, |v q| ≤ max Cv 0 := fun q => by
    rw [← Real.norm_eq_abs]
    exact (hCv q).trans (le_max_left _ _)
  set B := max Cv 0 with hBdef
  have hG0 : 0 ≤ 32 * B ^ 2 * Λ + 8 * Gv :=
    add_nonneg (mul_nonneg (by positivity) hΛ0) (by linarith)
  refine ⟨Real.sqrt (l * (32 * B ^ 2 * Λ + 8 * Gv)), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hP1, hP2, hlow, hΛ] with k hk1 hk2 hk3 hk4
  intro σ hσ z
  obtain ⟨-, U, hUo, hvU, hsm, hinj, hbij⟩ := hk1 s₀ hs₀
  have hloc : ∀ q ∈ U, IsLocalDiffeomorphAt (𝓡 c₀.dim) 𝓘(ℝ, E) ∞
      (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀) q :=
    fun q hq => riemannianTransplant_isLocalDiffeomorphAt hUo hsm hbij hq
  obtain ⟨hJpos, hJsm⟩ := riemannianTransplantJacobian_pos_contMDiffOn (c₀.metric s₀)
    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s₀)) hUo hloc hinj
  set J := riemannianTransplantJacobian (c₀.metric s₀)
    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s₀))
    (thm1560RowSliceMap (Z (φ (κ k))) (A.map β k) c₀ s₀) with hJdef
  have htw : tsupport (fun p => v p / J p) ⊆ tsupport v :=
    closure_mono fun p hp h => hp (by simp only [h, zero_div])
  have hwc : HasCompactSupport (fun p => v p / J p) :=
    hvc.of_isClosed_subset (isClosed_tsupport _) htw
  have hwU : tsupport (fun p => v p / J p) ⊆ U := htw.trans hvU
  have hw : ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ (fun p => v p / J p) := by
    intro p
    by_cases hp : p ∈ tsupport v
    · exact (hv p).div₀ (hJsm.contMDiffAt (hUo.mem_nhds (hvU hp))) (hJpos p (hvU hp)).ne'
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hp] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_div]
  have hGw : ∀ q ∈ tsupport (fun p => v p / J p),
      (c₀.metric s₀).inner q (gradientFun (c₀.metric s₀) (fun p => v p / J p) q)
        (gradientFun (c₀.metric s₀) (fun p => v p / J p) q) ≤ 32 * B ^ 2 * Λ + 8 * Gv := by
    intro q hq
    have hqv := htw hq
    have hJq := (abs_le.1 ((hk2 s₀ hs₀).2 q hqv)).1
    exact thm1560PG_gradient_div_le (c₀.metric s₀) ((hv q).mdifferentiableAt (by simp))
      ((hJsm.contMDiffAt (hUo.mem_nhds (hvU hqv))).mdifferentiableAt (by simp))
      (by linarith) (hB q) (hGv q hqv) (hk4 q hqv)
  rw [thm1560PG_transplant_congr_set hinj hvU htw, Real.sq_sqrt (mul_nonneg hl.le hG0)]
  exact thm1560PG_transplant_gradient_le (c₀.metric s₀)
    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)) hUo hsm hinj
    (fun q hq => hloc q (hwU hq)) hw hwc hwU hl (fun q hq W => hk3 σ hσ q (htw hq) W) hG0 hGw z

end RicciFlow.Bamler.Structure
