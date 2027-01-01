/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.FiberChartGraphParamGen
import RicciFlow.Analysis.Manifold.Coarea.FiberChartOfAmbientChartCapture
import RicciFlow.Bamler.Structure.Prop173FloorReductionGenFloorChains

/-! # A plane chart of a level set from an ambient chart and a graph parametrization

Riemannian, Ricci-flow-free part of the fiber chart (`Prop173FloorSelectionGenFiberChart`).
Let `ψ : E → M` be a `(1 ± θ)` chart at `z` on `B(0, R)`, `θ ≤ 1/20`, and `F : E → W` a map
whose zero set is `ψ⁻¹(Σ)` on `B(0, R)`, with `F 0 = 0` and derivative within `1/100` of a
coisometry, where `dim E = dim W + 2`. With the graph parametrization `γ`
(`exists_graph_param_gen`), `Φ = ψ ∘ γ : ℝ² → M` is a smooth injective chart of `Σ` on
`B(0, R/10)` with `(1 - θ)‖e‖² ≤ |dΦ e|² ≤ 2 ‖e‖²`, and every point of `Σ` at distance
`< R/20` from `z` is `Φ v` with `|v| < R/20` (ball capture by `ψ`, then the capture clause of
the graph). Finally `subsetPathEDist_le_of_plane_chart` bounds the path distance in `Σ` from
`Φ 0` to `Φ v` by `2 √P |v|` along `s ↦ Φ(sin(π s / 2) v)`.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Bamler.Structure

local notation "R2" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Path distance through a plane chart.** If `Φ` is smooth on `B(0, R)`, maps it into `S`,
and `|dΦ e|² ≤ P ‖e‖²` there, then `d^S(Φ 0, Φ v) ≤ 2 √P |v|` for `|v| < R`. -/
theorem subsetPathEDist_le_of_plane_chart (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : Set M)
    (Φ : R2 → M) {R P : ℝ} (hP : 0 ≤ P)
    (hΦ : ContMDiffOn 𝓘(ℝ, R2) 𝓘(ℝ, E) ∞ Φ (ball 0 R)) (hS : MapsTo Φ (ball 0 R) S)
    (hup : ∀ v ∈ ball (0 : R2) R, ∀ e : R2,
      g.inner (Φ v) (mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, E) Φ v e) (mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, E) Φ v e) ≤
        P * ‖e‖ ^ 2)
    {v : R2} (hv : v ∈ ball (0 : R2) R) :
    subsetPathEDist g S (Φ 0) (Φ v) ≤ ENNReal.ofReal (2 * Real.sqrt P * ‖v‖) := by
  set σ : ℝ → ℝ := fun s => Real.sin (Real.pi / 2 * s) with hσ
  set ℓ : ℝ → R2 := fun s => σ s • v with hℓ
  have hvR : ‖v‖ < R := by simpa using hv
  have hσle : ∀ s, |σ s| ≤ 1 := fun s => Real.abs_sin_le_one _
  have hℓmem : ∀ s, ℓ s ∈ ball (0 : R2) R := by
    intro s
    rw [mem_ball_zero_iff, hℓ, norm_smul, Real.norm_eq_abs]
    calc |σ s| * ‖v‖ ≤ 1 * ‖v‖ := by gcongr; exact hσle s
      _ < R := by simpa using hvR
  have hσd : ∀ s, HasDerivAt σ (Real.cos (Real.pi / 2 * s) * (Real.pi / 2)) s := by
    intro s
    have h := ((hasDerivAt_id s).const_mul (Real.pi / 2)).sin
    simp only [id, mul_one] at h
    exact h
  have hℓd : ∀ s, HasDerivAt ℓ ((Real.cos (Real.pi / 2 * s) * (Real.pi / 2)) • v) s :=
    fun s => (hσd s).smul_const v
  have hℓs : ContDiff ℝ ∞ ℓ := by
    simp only [hℓ, hσ]
    fun_prop
  set c : ℝ → M := fun s => Φ (ℓ s) with hc
  have hcs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 c :=
    (hΦ.of_le (by norm_cast)).comp_contMDiff
      (contMDiff_iff_contDiff.mpr (hℓs.of_le (by norm_cast))) hℓmem
  have hc0 : c 0 = Φ 0 := by simp [hc, hℓ, hσ]
  have hc1 : c 1 = Φ v := by simp [hc, hℓ, hσ]
  have hle := subsetPathEDist_le_of_curve g S c hcs (fun u _ => hS (hℓmem u))
    (s := 0) (s' := 1) (by simp) (by simp)
  rw [hc0, hc1, min_eq_left zero_le_one, max_eq_right zero_le_one] at hle
  refine hle.trans ?_
  have hpt : ∀ s : ℝ, ENNReal.ofReal (Real.sqrt (g.inner (c s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c s 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c s 1))) ≤
      ENNReal.ofReal (2 * Real.sqrt P * ‖v‖) := by
    intro s
    apply ENNReal.ofReal_le_ofReal
    have hΦd : MDifferentiableAt 𝓘(ℝ, R2) 𝓘(ℝ, E) Φ (ℓ s) :=
      (hΦ.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds (hℓmem s))
    have hℓm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R2) ℓ s :=
      (hℓd s).differentiableAt.mdifferentiableAt
    have hchain : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c s 1 =
        mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, E) Φ (ℓ s)
          ((Real.cos (Real.pi / 2 * s) * (Real.pi / 2)) • v) := by
      have h := mfderiv_comp s hΦd hℓm
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Φ ∘ ℓ) s 1 = _
      rw [h, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
      congr 1
      rw [(hℓd s).hasFDerivAt.fderiv]
      change (1 : ℝ) • ((Real.cos (Real.pi / 2 * s) * (Real.pi / 2)) • v) = _
      exact one_smul _ _
    rw [hchain]
    have hb := hup (ℓ s) (hℓmem s) ((Real.cos (Real.pi / 2 * s) * (Real.pi / 2)) • v)
    have hcoef : ‖(Real.cos (Real.pi / 2 * s) * (Real.pi / 2)) • v‖ ≤ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
      have h1 := Real.abs_cos_le_one (Real.pi / 2 * s)
      have h2 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
      have h3 : |Real.cos (Real.pi / 2 * s)| * (Real.pi / 2) ≤ 2 := by
        nlinarith [abs_nonneg (Real.cos (Real.pi / 2 * s)), Real.pi_pos]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg v)
    have hsq : P * ‖(Real.cos (Real.pi / 2 * s) * (Real.pi / 2)) • v‖ ^ 2 ≤
        (2 * Real.sqrt P * ‖v‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hP]
      have := pow_le_pow_left₀ (norm_nonneg _) hcoef 2
      nlinarith
    calc Real.sqrt _ ≤ Real.sqrt ((2 * Real.sqrt P * ‖v‖) ^ 2) :=
          Real.sqrt_le_sqrt (hb.trans hsq)
      _ = 2 * Real.sqrt P * ‖v‖ := Real.sqrt_sq (by positivity)
  unfold riemannianPathELength
  calc ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (g.inner (c s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c s 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c s 1)))
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * Real.sqrt P * ‖v‖) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * Real.sqrt P * ‖v‖) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- **A plane chart of a level set.** From a `(1 ± θ)` chart `ψ` at `z` on `B(0, R)`
(`θ ≤ 1/20`) and `F : E → W` with `ψ⁻¹(S) = F⁻¹(0)` on `B(0, R)`, `F 0 = 0` and `dF` within
`1/100` of a coisometry, `dim E = dim W + 2`: a smooth injective `Φ : ℝ² → S` on `B(0, R/10)`
with `Φ 0 = z`, `(1 - θ)‖e‖² ≤ |dΦ e|² ≤ 2‖e‖²`, capturing every point of `S` at distance
`< R/20` from `z` by a parameter of norm `< R/20`. -/
theorem fiberChart_plane_of_graph {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [T2Space M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ W + 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (S : Set M) (z : M)
    (ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) {R θ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Icc (0 : ℝ) (1 / 20)) (hψ0 : ψ 0 = z) (hsrc : ball (0 : E) R ⊆ ψ.source)
    (hψm : ∀ v ∈ ball (0 : E) R, ∀ e : E,
      (1 - θ) * ‖e‖ ^ 2 ≤ g.inner (ψ v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v e) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v e) ∧
      g.inner (ψ v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v e) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v e) ≤
        (1 + θ) * ‖e‖ ^ 2)
    {F : E → W} {Lc : E →L[ℝ] W} (hLc : ∀ u, ‖ContinuousLinearMap.adjoint Lc u‖ = ‖u‖)
    (hF : ContDiffOn ℝ ∞ F (ball 0 R)) (hF0 : F 0 = 0)
    (hderiv : ∀ v ∈ ball (0 : E) R, ‖fderiv ℝ F v - Lc‖ ≤ 1 / 100)
    (hS : ∀ v ∈ ball (0 : E) R, ψ v ∈ S ↔ F v = 0) :
    ∃ Φ : R2 → M, Φ 0 = z ∧ ContMDiffOn 𝓘(ℝ, R2) 𝓘(ℝ, E) ∞ Φ (ball 0 (R / 10)) ∧
      InjOn Φ (ball 0 (R / 10)) ∧ MapsTo Φ (ball 0 (R / 10)) S ∧
      (∀ z' ∈ S, riemannianEDistOf g z z' < ENNReal.ofReal (R / 20) →
        ∃ v ∈ ball (0 : R2) (R / 20), Φ v = z') ∧
      (∀ v ∈ ball (0 : R2) (R / 10), ∀ e : R2,
        (1 - θ) * ‖e‖ ^ 2 ≤ g.inner (Φ v)
          (mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, E) Φ v e) (mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, E) Φ v e) ∧
        g.inner (Φ v) (mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, E) Φ v e) (mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, E) Φ v e) ≤
          2 * ‖e‖ ^ 2) := by
  open RicciFlow.Analysis.Manifold.Coarea in
  obtain ⟨γ, hγ0, hγs, hγi, hγmap, hγb, hγc⟩ :=
    FiberChartGraphParamGen.exists_graph_param_gen (P := R2)
      (by rw [hdim, finrank_euclideanSpace_fin]) hLc hR ⟨by norm_num, by norm_num⟩ hF hF0 hderiv
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hψs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ : E → M) ψ.source := ψ.contMDiffOn_toFun
  have hγsm : ContMDiffOn 𝓘(ℝ, R2) 𝓘(ℝ, E) ∞ γ (ball 0 (R / 10)) :=
    contMDiffOn_iff_contDiffOn.mpr hγs
  refine ⟨fun v => ψ (γ v), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ψ (γ 0) = z
    rw [hγ0, hψ0]
  · exact hψs.comp hγsm (fun v hv => hsrc (hγmap v hv).1)
  · intro v hv v' hv' h
    exact hγi hv hv' (ψ.toPartialEquiv.injOn (hsrc (hγmap v hv).1) (hsrc (hγmap v' hv').1) h)
  · intro v hv
    exact (hS _ (hγmap v hv).1).mpr (hγmap v hv).2
  · intro z' hz' hd
    have hRc : (0 : ℝ) < 26 / 25 * (R / 20) := by positivity
    have hcl : closedBall (0 : E) (26 / 25 * (R / 20)) ⊆ ball 0 R :=
      closedBall_subset_ball (by linarith)
    obtain ⟨w, hw, hψw⟩ := FiberChartCapture.exists_preimage_of_edist_le g ψ hRc
      (by norm_num : (0 : ℝ) < 103 / 100) (r := R / 20) (by linarith)
      (hcl.trans hsrc) (fun y hy e => by
        have h := (hψm y (hcl hy) e).1
        nlinarith [norm_nonneg e, sq_nonneg ‖e‖])
      (by rw [hψ0]; exact hd.le)
    have hwR : w ∈ ball (0 : E) R := hcl (mem_closedBall_zero_iff.mpr hw)
    have hFw : F w = 0 := (hS w hwR).mp (hψw ▸ hz')
    obtain ⟨v, hv, hγv⟩ := hγc w hw hFw
    exact ⟨v, hv, by simp only [hγv, hψw]⟩
  · intro v hv e
    have hγv := hγmap v hv
    have hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ : E → M) (γ v) :=
      ψ.mdifferentiableAt (by simp) (hsrc hγv.1)
    have hγd : DifferentiableAt ℝ γ v :=
      (hγs.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hv)
    have hchain : mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, E) (fun v => ψ (γ v)) v e =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ : E → M) (γ v) (fderiv ℝ γ v e) := by
      change mfderiv 𝓘(ℝ, R2) 𝓘(ℝ, E) ((ψ : E → M) ∘ γ) v e = _
      rw [mfderiv_comp v hψd hγd.mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    rw [hchain]
    obtain ⟨h1, h2⟩ := hψm (γ v) hγv.1 (fderiv ℝ γ v e)
    obtain ⟨h3, h4⟩ := hγb v hv e
    constructor
    · nlinarith
    · nlinarith

end RicciFlow.Bamler.Structure
