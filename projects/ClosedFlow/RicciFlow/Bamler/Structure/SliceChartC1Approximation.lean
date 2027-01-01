/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartC1ApproximationGramPoint
import RicciFlow.Bamler.Structure.SliceChartC1ApproximationOscillation
import RicciFlow.Bamler.Structure.SliceChartC1ApproximationCoisometry
import RicciFlow.Geometry.Metric.GradientPairingModelChange

/-! # Almost isometric charts with `C¹`-close coordinates: assembly

`SliceChartC1ApproximationStatement` (Bamler III, arXiv:2009.03243v2, Lemma
`Lem_almost_eucl_slice_loc` (b), chart form) from two open analytic children:

* `SliceChartGramPointStatement`: the time-`t` gradients of the transformed
  coordinates are `τ`-orthonormal near the pole;
* `SliceChartOscillationStatement`: uniform `(1 ± θ)` charts in which the
  chart derivative of the coordinates has oscillation at most `θ`;

and the proved linear algebra `exists_coisometry_near_of_gram`. At the chart
center the chart derivative is `u ↦ (g(∇ŷᵢ, dψ₀ u))ᵢ`, which is within
`25 √τ` of a coisometry; the oscillation bound transfers this to the ball.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Bamler III, Lemma `Lem_almost_eucl_slice_loc` (b), chart form without the
Gram clause, from the pointwise Gram child and the chart oscillation child. -/
theorem sliceChartC1Approximation_of_children
    (hGram : SliceChartGramPointStatement.{u, uE})
    (hOsc : SliceChartOscillationStatement.{u, uE}) :
    SliceChartC1ApproximationStatement.{u, uE} := by
  intro A θ hθ
  set τ := min (1 / 1600 : ℝ) ((θ / 50) ^ 2) with hτdef
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 / 1600 := min_le_left _ _
  have hτθ : 25 * Real.sqrt τ ≤ θ / 2 := by
    have h : Real.sqrt τ ≤ θ / 50 :=
      calc Real.sqrt τ ≤ Real.sqrt ((θ / 50) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = θ / 50 := Real.sqrt_sq (by positivity)
    linarith
  set θ₂ := min τ (θ / 2) with hθ₂def
  have hθ₂0 : 0 < θ₂ := lt_min hτ0 (by positivity)
  have hθ₂τ : θ₂ ≤ τ := min_le_left _ _
  have hθ₂θ : θ₂ ≤ θ / 2 := min_le_right _ _
  obtain ⟨η₁, hη₁, HG⟩ := hGram A τ hτ0
  obtain ⟨η₂, ρ₀, hη₂, hρ₀, HO⟩ := hOsc A θ₂ hθ₂0
  refine ⟨min η₁ η₂, ρ₀, lt_min hη₁ hη₂, hρ₀, ?_⟩
  intro E _ _ _ hE X e δ y h0 hreg hy q t η s B ht hη hs h1 h2 h3 hcr hent _hB hBs g4 yt x hx
  have hηG : η ∈ Ioc (0 : ℝ) η₁ := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have hηO : η ∈ Ioc (0 : ℝ) η₂ := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  obtain ⟨ψ, hψ0, hsrc, hiso, hosc⟩ :=
    HO E hE X e δ y h0 hreg hy q t η s B ht hηO hs h1 h2 h3 hcr hent hBs x hx
  have hgram := HG E hE X δ y h0 hreg hy q t η s B ht hηG hs h1 h2 h3 hcr hent hBs x hx
  -- the coordinates are smooth at time `t` in the native model
  have hband : t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    refine ⟨h2.trans ?_, by nlinarith [sq_nonneg s]⟩
    unfold splittingStart
    exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr hη.1.le) (sq_nonneg s))
  have hyj : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t) := fun j =>
    splitting_component_contMDiff (hy.smooth j) hband
  have hyt : ∀ i, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (yt i) x := by
    intro i
    have e1 : yt i = (fun p : ℝ × ℝ => B i 0 * (p.1 - y 0 t q) + B i 1 * (p.2 - y 1 t q)) ∘
        (fun z => (y 0 t z, y 1 t z)) := by
      funext z
      simp [yt, splittingLinearAction, poleShiftedCoordinates, Fin.sum_univ_two]
    rw [e1]
    have hc : ContDiff ℝ ∞
        (fun p : ℝ × ℝ => B i 0 * (p.1 - y 0 t q) + B i 1 * (p.2 - y 1 t q)) := by
      fun_prop
    exact (hc.comp_contMDiff ((hyj 0).prodMk_space (hyj 1))).mdifferentiableAt (by simp)
  -- transfer to the chart model
  let J := (𝓘(ℝ, E)).transContinuousLinearEquiv e
  have hytJ : ∀ i, MDifferentiableAt J 𝓘(ℝ, ℝ) (yt i) x := by
    intro i
    let Φ := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) 𝓘(ℝ, E)
      X.data.M e).symm
    have hΦ : MDifferentiableAt J 𝓘(ℝ, E) Φ x := Φ.contMDiff.mdifferentiableAt (by simp)
    change MDifferentiableAt J 𝓘(ℝ, ℝ) (yt i ∘ Φ) x
    exact (hyt i).comp x hΦ
  have hgram4 : ∀ i j, |g4.inner x (gradientFun g4 (yt i) x) (gradientFun g4 (yt j) x) -
      if i = j then 1 else 0| ≤ τ := by
    intro i j
    have e1 := RicciFlow.Geometry.Metric.inner_gradientFun_transContinuousLinearEquiv
      (X.data.S.base.metric t) e (hyt i) (hyt j)
    change |((X.data.S.base.metric t).transContinuousLinearEquiv e).inner x
      (gradientFun ((X.data.S.base.metric t).transContinuousLinearEquiv e) (yt i) x)
      (gradientFun ((X.data.S.base.metric t).transContinuousLinearEquiv e) (yt j) x) -
      if i = j then 1 else 0| ≤ τ
    rw [e1]
    exact hgram i j
  subst hψ0
  -- data at the chart center
  have h0mem : (0 : EuclideanSpace ℝ (Fin 4)) ∈ Metric.ball 0 (ρ₀ * s) :=
    Metric.mem_ball_self (mul_pos hρ₀.1 hs.1)
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ψ 0 :=
    ψ.mdifferentiableAt (by simp) (hsrc h0mem)
  let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ψ 0
  let b : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := g4.inner (ψ 0)
  let G : Fin 2 → EuclideanSpace ℝ (Fin 4) := fun i => gradientFun g4 (yt i) (ψ 0)
  let F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) :=
    fun v => WithLp.toLp 2 (fun i : Fin 2 => yt i (ψ v))
  have hoscF : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * s),
      DifferentiableAt ℝ F v ∧ ‖fderiv ℝ F v - fderiv ℝ F 0‖ ≤ θ₂ := hosc
  have hT : ∀ u, (1 - τ) * ‖u‖ ^ 2 ≤ b (T u) (T u) ∧ b (T u) (T u) ≤ (1 + τ) * ‖u‖ ^ 2 := by
    intro u
    have hl : (1 - θ₂) * ‖u‖ ^ 2 ≤ b (T u) (T u) := (hiso 0 h0mem u).1
    have hu : b (T u) (T u) ≤ (1 + θ₂) * ‖u‖ ^ 2 := (hiso 0 h0mem u).2
    have hn := sq_nonneg ‖u‖
    constructor <;> nlinarith
  obtain ⟨Lc, hLc, hnear⟩ := exists_coisometry_near_of_gram b T G hτ0.le hτ1
    (fun u w => g4.symm (ψ 0) u w) hT hgram4
  -- the chart derivative at the center, by the chain rule
  have hF0 : ∀ u, fderiv ℝ F 0 u = WithLp.toLp 2 (fun i => b (G i) (T u)) := by
    intro u
    have hdiff : DifferentiableAt ℝ F 0 := (hoscF 0 h0mem).1
    refine PiLp.ext fun i => ?_
    change (fderiv ℝ F 0 u) i = b (G i) (T u)
    have h1 := DFunLike.congr_fun (mfderiv_comp (0 : EuclideanSpace ℝ (Fin 4)) (hytJ i) hψd) u
    rw [mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ (yt i ∘ ψ) 0 = (EuclideanSpace.proj i).comp (fderiv ℝ F 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv
    have h3 : (fderiv ℝ F 0 u) i = fderiv ℝ (yt i ∘ ψ) 0 u := by
      rw [h2]
      rfl
    rw [h3]
    exact h1.trans (inner_gradientFun g4 (yt i) (ψ 0) (T u)).symm
  have hop : ‖fderiv ℝ F 0 - Lc‖ ≤ θ / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [sub_apply, hF0 u]
    exact (hnear u).trans (mul_le_mul_of_nonneg_right hτθ (norm_nonneg u))
  refine ⟨ψ, Lc, hLc, rfl, hsrc, fun v hv ev => ?_, fun v hv => ⟨(hoscF v hv).1, ?_⟩⟩
  · have hn := sq_nonneg ‖ev‖
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) hn) (hiso v hv ev).1,
      (hiso v hv ev).2.trans (mul_le_mul_of_nonneg_right (by linarith) hn)⟩
  · calc ‖fderiv ℝ F v - Lc‖
        ≤ ‖fderiv ℝ F v - fderiv ℝ F 0‖ + ‖fderiv ℝ F 0 - Lc‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ θ₂ + θ / 2 := add_le_add (hoscF v hv).2 hop
      _ ≤ θ := by linarith

end RicciFlow.Bamler.Structure
