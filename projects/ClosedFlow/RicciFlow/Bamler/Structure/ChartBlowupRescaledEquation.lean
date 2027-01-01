/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledJetBound
import RicciFlow.Bamler.Structure.ChartBlowupRescaledEquationLimit

/-! # The approximate Euclidean heat equation of the rescaled densities

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1. We prove the frozen child `ChartBlowupRescaledEquationStatement`
(`chartBlowupRescaledEquation`): `∂_T u_n - Δ u_n → 0` pointwise.

Proof at `(T, x)`. With `T₀ = T`, `η = T / 2`, `R = ‖x‖ + 1`, the rescaled equation
(`eventually_blowupShifted_equation`) gives
`∂_T u_n - Δ u_n = (Δ_{B_n} Y_n - ∑_a ∂_a∂_a Y_n) + c_n Y_n` at `x`, `Y_n = u_n(T, ·)`. The jets of
`Y_n` at `x` are eventually bounded (`blowupShifted_uniformlySmooth`), and

* `B_n(0, x) → 1`: `B_n(0, x)(e_a, e_b) = H((τ_n, √τ_n), 0, x, e_a, e_b)` for the fixed smooth
  `H = blowupGramParam`, and `H(0, 0, x, u, u') = ⟪u, u'⟫` (`blowupGram_centre_inner`);
* `∂_z B_n(0, x) → 0`: the derivative is `∂H((τ_n, √τ_n), …)` in the direction
  `(0, 0, e_l, 0, 0)`, which tends to the same derivative at parameter `0`, where `H` does not
  depend on `z`;
* `c_n(0, x) → 0`: `c_n = τ_n · ½ tr ∂_t g`, a continuous function of `(τ_n, √τ_n)` vanishing at
  `0`.

The coordinate Laplacian then converges to the Euclidean one
(`tendsto_jetLaplacian_sub_trace`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Topology Manifold ContDiff ENNReal

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Equation

variable {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]

/-- **The chart Gram form at the centre is the Euclidean inner product in `L`-coordinates.** -/
theorem blowupGram_centre_inner (g : ℝ → SmoothRiemannianMetric (𝓡 m) M) (p : M) (t : ℝ)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w)
    (u u' : EuclideanSpace ℝ (Fin m)) :
    blowupGram g p (t, extChartAt (𝓡 m) p p, L.symm u, L.symm u') = inner ℝ u u' := by
  rw [← pullbackMetricCoefficients_extChartAt_symm_eq_blowupGram g p t
    (mem_extChartAt_target p), pullbackMetricCoefficients_apply,
    mfderiv_extChartAt_symm_centre, extChartAt_to_inv]
  set a := L.symm u with ha
  set b := L.symm u' with hb
  have hLa : L a = u := L.apply_symm_apply u
  have hLb : L b = u' := L.apply_symm_apply u'
  set β : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := (g t).inner p
    with hβ
  have hs : β b a = β a b := (g t).symm p b a
  have e1 : β (a + b) (a + b) = β a a + 2 * β a b + β b b := by
    simp only [map_add, add_apply]
    rw [hs]
    ring
  have e2 : β (a - b) (a - b) = β a a - 2 * β a b + β b b := by
    simp only [map_sub, sub_apply]
    rw [hs]
    ring
  have n1 : ‖L (a + b)‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u u' + ‖u'‖ ^ 2 := by
    rw [map_add, hLa, hLb]
    exact norm_add_sq_real u u'
  have n2 : ‖L (a - b)‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u u' + ‖u'‖ ^ 2 := by
    rw [map_sub, hLa, hLb]
    exact norm_sub_sq_real u u'
  have h1 := hL (a + b)
  have h2 := hL (a - b)
  change ‖L (a + b)‖ ^ 2 = β (a + b) (a + b) at h1
  change ‖L (a - b)‖ ^ 2 = β (a - b) (a - b) at h2
  change β a b = inner ℝ u u'
  linarith

/-- The domain of the parametrized Gram form. -/
def blowupParamDomain (p : M) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (c d t T₀ : ℝ) :
    Set ((ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m)) :=
  (fun x => t - x.1.1 * (T₀ + x.2.1)) ⁻¹' Ioo c d ∩
    (fun x => extChartAt (𝓡 m) p p + x.1.2 • L.symm x.2.2.1) ⁻¹' (extChartAt (𝓡 m) p).target

omit [IsManifold (𝓡 m) ∞ M] in
theorem isOpen_blowupParamDomain (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (c d t T₀ : ℝ) :
    IsOpen (blowupParamDomain p L c d t T₀) :=
  (isOpen_Ioo.preimage (by fun_prop)).inter
    ((isOpen_extChartAt_target p).preimage (by fun_prop))

theorem contDiffOn_blowupGramParam {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ}
    {hcd : c ≤ d} (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (t T₀ : ℝ) :
    ContDiffOn ℝ ∞ (blowupGramParam g p L t T₀) (blowupParamDomain p L c d t T₀) :=
  (contDiffOn_blowupGram hsm p).comp (by fun_prop) fun _ hx => ⟨hx.1, hx.2, mem_univ _⟩

omit [IsManifold (𝓡 m) ∞ M] in
theorem centre_mem_blowupParamDomain (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {c d t : ℝ} (hct : c < t)
    (htd : t < d) (T₀ : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m)) :
    ((0 : ℝ × ℝ), q) ∈ blowupParamDomain p L c d t T₀ := by
  refine ⟨?_, ?_⟩
  · change t - 0 * (T₀ + q.1) ∈ Ioo c d
    rw [zero_mul, sub_zero]
    exact ⟨hct, htd⟩
  · change extChartAt (𝓡 m) p p + (0 : ℝ) • L.symm q.2.1 ∈ (extChartAt (𝓡 m) p).target
    rw [zero_smul, add_zero]
    exact mem_extChartAt_target p

/-- At parameter `0` the Gram form does not depend on the space point: its derivative in a
pure space direction vanishes. -/
theorem fderiv_blowupGramParam_space_zero {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ}
    {hcd : c ≤ d} (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {t : ℝ} (hct : c < t)
    (htd : t < d) (T₀ : ℝ) (x u u' e : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (blowupGramParam g p L t T₀) ((0 : ℝ × ℝ), (0 : ℝ), x, u, u')
      ((0 : ℝ × ℝ), (0 : ℝ), e, (0 : EuclideanSpace ℝ (Fin m)),
        (0 : EuclideanSpace ℝ (Fin m))) = 0 := by
  set H := blowupGramParam g p L t T₀ with hHdef
  have hmem := centre_mem_blowupParamDomain p L hct htd T₀ ((0 : ℝ), x, u, u')
  have hHd : DifferentiableAt ℝ H ((0 : ℝ × ℝ), (0 : ℝ), x, u, u') :=
    ((contDiffOn_blowupGramParam hsm p L t T₀).contDiffAt
      ((isOpen_blowupParamDomain p L c d t T₀).mem_nhds hmem)).differentiableAt (by simp)
  set ι : EuclideanSpace ℝ (Fin m) → (ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
    fun z => ((0 : ℝ × ℝ), (0 : ℝ), z, u, u') with hιdef
  have hι : HasFDerivAt ι ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ × ℝ).prod
      ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0))) x :=
    (hasFDerivAt_const _ x).prodMk ((hasFDerivAt_const _ x).prodMk
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x)))
  have hc := hHd.hasFDerivAt.comp x hι
  have hconst : H ∘ ι = fun _ => H (ι x) := by
    funext r
    simp only [Function.comp_apply, hιdef, hHdef, blowupGramParam]
    simp
  have h0 : HasFDerivAt (H ∘ ι) (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x := by
    rw [hconst]
    exact hasFDerivAt_const _ x
  have h := DFunLike.congr_fun (hc.unique h0) e
  exact h

omit [IsManifold (𝓡 m) ∞ M] in
/-- A bound on a multilinear map evaluated at standard basis vectors. -/
theorem abs_iteratedFDeriv_basisVec_le {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {k : ℕ} (v : Fin k → Fin m) :
    |iteratedFDeriv ℝ k f x (fun i => basisVec (v i))| ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  have h := (iteratedFDeriv ℝ k f x).le_opNorm (fun i => basisVec (v i))
  simpa [Real.norm_eq_abs] using h

/-- **The approximate Euclidean heat equation of the rescaled densities** (conjunct (E)). -/
theorem chartBlowupRescaledEquation : ChartBlowupRescaledEquationStatement.{u} := by
  intro m hm M _ _ _ _ _ g J hJc hRF t ht p v hv hv0 hmass hconc L hL τs hτs0 hτs T hT x
  obtain ⟨c, d, hcd, hct, htd, hsm⟩ := exists_smooth_window hRF ht
  set η := T / 2 with hη
  have hη0 : 0 < η := by positivity
  have hηT : η < T := by linarith
  set R := ‖x‖ + 1 with hR
  have hxR : ‖x‖ < R := by linarith
  set w := blowupShifted p L v t τs T with hw
  set B := blowupMetric g p L t τs T with hBdef
  set cp := blowupPotential g p L t τs T with hcp
  set Y : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun n z => w n (0, z) with hYdef
  set D : ℕ → CoordJet m := fun n => coordJet (B n 0) (Y n) x with hDdef
  set e := extChartAt (𝓡 m) p with he
  set H := blowupGramParam g p L t T with hHdef
  set π : ℕ → ℝ × ℝ := fun n => (τs n, Real.sqrt (τs n)) with hπ
  have hπt : Tendsto π atTop (𝓝 0) := tendsto_blowupParam hτs
  -- the equation at `(T, x)`
  have heq := eventually_blowupShifted_equation hsm hct htd ht p hv L hL hτs0 hτs hη0 hηT R
  have hkey : ∀ᶠ n in atTop, deriv (fun s => blowupRescaled p L v t τs n s x) T -
      Laplacian.laplacian (blowupRescaled p L v t τs n T) x =
      (jetLaplacian (D n) - ∑ a, (D n).2.2.2 a a) + cp n (0, x) * Y n x := by
    filter_upwards [heq] with n hn
    have h0 := hn 0 (by rw [abs_zero]; exact hη0) x hxR
    have h0' : HasDerivAt (fun σ' => w n (σ', x))
        (1 * jetLaplacian (coordJet (B n 0) (fun z' => w n (0, z')) x) + cp n (0, x) * w n (0, x))
        (T - T) := by
      rw [sub_self]
      exact h0
    have hD := h0'.comp_sub_const T T
    have hfun : (fun s => blowupRescaled p L v t τs n s x) = fun s => w n (s - T, x) := by
      funext s
      simp only [hw, blowupShifted, add_sub_cancel]
    have hY : blowupRescaled p L v t τs n T = Y n := by
      funext z
      simp only [hYdef, hw, blowupShifted, add_zero]
    rw [hfun, hD.deriv, hY, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (Y n)
      (EuclideanSpace.basisFun (Fin m) ℝ)]
    simp only [hDdef, coordJet, EuclideanSpace.basisFun_apply, one_mul]
    ring
  -- bounds for the jets of `Y n` at `x`
  have hU := blowupShifted_uniformlySmooth hRF ht p hv hv0 hmass L hL hτs0 hτs hη0 hηT R
  have hYU : EventuallyUniformlySmoothOnVec (ball (0 : EuclideanSpace ℝ (Fin m)) R)
      (fun n => w n ∘ fun z => ((0 : ℝ), z)) :=
    EventuallyUniformlySmoothOnVec.comp isOpen_ball (isOpen_Ioo.prod isOpen_ball) hU
      (EventuallyUniformlySmoothOnVec.const isOpen_ball
        (by fun_prop : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin m) => ((0 : ℝ), z)).contDiffOn)
      (Eventually.of_forall fun n z hz => ⟨⟨by linarith, hη0⟩, hz⟩)
      (fun Q hQ hQW => ⟨{(0 : ℝ)} ×ˢ Q, isCompact_singleton.prod hQ,
        fun q hq => ⟨by rw [mem_singleton_iff.mp hq.1]; exact ⟨by linarith, hη0⟩, hQW hq.2⟩,
        Eventually.of_forall fun n z hz => ⟨rfl, hz⟩⟩)
  obtain ⟨C, hC⟩ := EventuallyUniformlySmoothOnVec.bounds_le
    (hYU.2 {x} isCompact_singleton (singleton_subset_iff.mpr (mem_ball_zero_iff.mpr hxR))) 2
  have hYb : ∀ᶠ n in atTop, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (Y n) x‖ ≤ C :=
    hC.mono fun n hn k hk => hn k hk x rfl
  have hY0 : ∀ᶠ n in atTop, |Y n x| ≤ C := hYb.mono fun n hn => by
    have h := hn 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have hY1 : ∀ᶠ n in atTop, ∀ a, |(D n).2.2.1 a| ≤ C := hYb.mono fun n hn a => by
    have h := (abs_iteratedFDeriv_basisVec_le (f := Y n) (x := x) (fun _ : Fin 1 => a)).trans
      (hn 1 (by norm_num))
    rw [iteratedFDeriv_one_apply] at h
    exact h
  have hY2 : ∀ᶠ n in atTop, ∀ a b, |(D n).2.2.2 a b| ≤ C := hYb.mono fun n hn a b => by
    have h := (abs_iteratedFDeriv_basisVec_le (f := Y n) (x := x) ![a, b]).trans
      (hn 2 le_rfl)
    have hv2 : (fun i => basisVec (![a, b] i)) = ![basisVec a, basisVec b] := by
      funext i
      fin_cases i <;> rfl
    rw [hv2] at h
    exact h
  -- the metric coefficients through the parametrized Gram form
  obtain ⟨ε, hε, hwin⟩ := blowup_window_mem hct htd p L T η R
  have hσ0 : |(0 : ℝ)| < η := by rw [abs_zero]; exact hη0
  have hBeq : ∀ᶠ n in atTop, ∀ z, ‖z‖ < R → ∀ u u' : EuclideanSpace ℝ (Fin m),
      B n 0 z u u' = H (π n, (0, z, u, u')) := by
    filter_upwards [eventually_blowupParam_le hτs hε] with n hn z hz u u'
    obtain ⟨-, hy⟩ := hwin _ _ 0 z hn.1 hn.2 hσ0 hz
    simp only [hBdef, blowupMetric, smul_apply, smul_eq_mul]
    exact blowupChart_pullback_eq g p L (hτs0 n) _ hy u u'
  have hVd := isOpen_blowupParamDomain p L c d t T
  have hHs := contDiffOn_blowupGramParam hsm p L t T
  have hHc : ∀ q, ContinuousAt H ((0 : ℝ × ℝ), q) := fun q =>
    hHs.continuousOn.continuousAt (hVd.mem_nhds (centre_mem_blowupParamDomain p L hct htd T q))
  have hπq : ∀ q : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m), Tendsto (fun n => (π n, q)) atTop (𝓝 ((0 : ℝ × ℝ), q)) :=
    fun q => hπt.prodMk_nhds tendsto_const_nhds
  have h1 : Tendsto (fun n => (D n).1) atTop (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have hlim := (hHc ((0 : ℝ), x, basisVec a, basisVec b)).tendsto.comp
      (hπq ((0 : ℝ), x, basisVec a, basisVec b))
    have hval : H ((0 : ℝ × ℝ), (0 : ℝ), x, basisVec a, basisVec b) =
        (1 : Matrix (Fin m) (Fin m) ℝ) a b := by
      simp only [hHdef, blowupGramParam, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero,
        zero_smul, add_zero]
      rw [blowupGram_centre_inner g p t L hL, EuclideanSpace.inner_single_left]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hBeq] with n hn
    exact (hn x hxR _ _).symm
  -- the first derivatives of the metric coefficients
  have h2 : ∀ l a b, Tendsto (fun n => (D n).2.1 l a b) atTop (𝓝 0) := by
    intro l a b
    set q : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) := ((0 : ℝ), x, basisVec a, basisVec b) with hq
    set dir : (ℝ × ℝ) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) := ((0 : ℝ × ℝ), (0 : ℝ), basisVec l,
        (0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin m))) with hdir
    have hHc1 : ContinuousAt (fderiv ℝ H) ((0 : ℝ × ℝ), q) :=
      (hHs.continuousOn_fderiv_of_isOpen hVd (by simp)).continuousAt
        (hVd.mem_nhds (centre_mem_blowupParamDomain p L hct htd T q))
    have hlim : Tendsto (fun n => fderiv ℝ H (π n, q) dir) atTop (𝓝 0) := by
      have h := ((ContinuousLinearMap.apply ℝ ℝ dir).continuous.tendsto _).comp
        (hHc1.tendsto.comp (hπq q))
      rw [show (ContinuousLinearMap.apply ℝ ℝ dir) (fderiv ℝ H ((0 : ℝ × ℝ), q)) = 0 from
        fderiv_blowupGramParam_space_zero hsm p L hct htd T x (basisVec a) (basisVec b)
          (basisVec l)] at h
      exact h
    refine hlim.congr' ?_
    filter_upwards [hBeq, eventually_blowupParam_le hτs hε] with n hn hn'
    obtain ⟨hsI, hy⟩ := hwin _ _ 0 x hn'.1 hn'.2 hσ0 hxR
    -- differentiability of `B n 0` at `x`
    set A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
      fun z' => e p + Real.sqrt (τs n) • L.symm z' with hA
    have hAs : ContDiff ℝ ∞ A := by rw [hA]; fun_prop
    set U : Set (EuclideanSpace ℝ (Fin m)) := A ⁻¹' e.target with hUdef
    have hUo : IsOpen U := (isOpen_extChartAt_target p).preimage hAs.continuous
    have hΦU : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (blowupChart p L (τs n)) U :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 m) p).comp hAs.contMDiff.contMDiffOn
        (fun z' hz' => hz')
    have hPd : DifferentiableAt ℝ
        (pullbackMetricCoefficients (g (t - τs n * (T + 0))) (blowupChart p L (τs n))) x :=
      ((contDiffOn_pullback_metric_coefficients (g (t - τs n * (T + 0))) hUo hΦU).contDiffAt
        (hUo.mem_nhds hy)).differentiableAt (by simp)
    have hBd : DifferentiableAt ℝ (B n 0) x := hPd.const_smul (τs n)⁻¹
    have hφ := (hBd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec a) x)).clm_apply
      (hasFDerivAt_const (basisVec b) x)
    -- the parametrized form
    have hmemV : (π n, q) ∈ blowupParamDomain p L c d t T := ⟨hsI, hy⟩
    have hHd : DifferentiableAt ℝ H (π n, q) :=
      (hHs.contDiffAt (hVd.mem_nhds hmemV)).differentiableAt (by simp)
    have hι : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) =>
        (π n, ((0 : ℝ), z, basisVec a, basisVec b)))
        ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ × ℝ).prod
          ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).prod
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0))) x :=
      (hasFDerivAt_const _ x).prodMk ((hasFDerivAt_const _ x).prodMk
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x)))
    have hψ := hHd.hasFDerivAt.comp x hι
    have hEq : (fun z => B n 0 z (basisVec a) (basisVec b)) =ᶠ[𝓝 x]
        (fun z => H (π n, ((0 : ℝ), z, basisVec a, basisVec b))) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxR)] with z hz
      exact hn z (mem_ball_zero_iff.mp hz) _ _
    have huniq := hφ.unique (hψ.congr_of_eventuallyEq hEq)
    have happ := congrArg (fun F => F (basisVec l)) huniq
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, zero_apply, map_zero,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_add] at happ
    simp only [hDdef, coordJet]
    rw [happ, hdir, Prod.mk_zero_zero]
  -- the potential
  have hc0 : Tendsto (fun n => cp n (0, x)) atTop (𝓝 0) := by
    have htr := contDiffOn_traceTimeDeriv_chart hsm p
    have htrc : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin m) =>
        traceTimeDerivMetric (𝓡 m) g q.1 (e.symm q.2)) (t, e p) :=
      htr.continuousOn.continuousAt (prod_mem_nhds (Ioo_mem_nhds hct htd)
        (extChartAt_target_mem_nhds p))
    have hmap : Tendsto (fun n => (t - (π n).1 * (T + 0), e p + (π n).2 • L.symm x)) atTop
        (𝓝 (t, e p)) := by
      have hc : Continuous fun y : ℝ × ℝ => (t - y.1 * (T + 0), e p + y.2 • L.symm x) := by
        fun_prop
      have hX : (t - (0 : ℝ × ℝ).1 * (T + 0), e p + (0 : ℝ × ℝ).2 • L.symm x) = (t, e p) := by
        simp
      exact ((hc.tendsto 0).comp hπt).mono_right (le_of_eq (congrArg 𝓝 hX))
    have h := (hπt.fst_nhds).mul ((htrc.tendsto.comp hmap).const_mul (1 / 2))
    rw [Prod.fst_zero, zero_mul] at h
    exact h
  -- assembly
  have hlap := tendsto_jetLaplacian_sub_trace h1 h2 hY1 hY2
  have hpot := tendsto_zero_mul_of_bdd hc0 hY0
  have hsum := hlap.add hpot
  rw [add_zero] at hsum
  exact hsum.congr' (hkey.mono fun n hn => hn.symm)

end Equation

end RicciFlow.Bamler.Structure
