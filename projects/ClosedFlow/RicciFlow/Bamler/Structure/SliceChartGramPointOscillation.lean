/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartGramPointChildren
import RicciFlow.Bamler.Structure.SliceChartGramPointOscillationChildren
import RicciFlow.Geometry.Operator.Gradient.InnerHessian
import RicciFlow.Geometry.Operator.GradientLipschitz
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! # Oscillation of the gradient pairing near the pole

Assembly of `SliceChartGramPointOscillationStatement` (Bamler III,
arXiv:2009.03243v2, Lemma `Lem_almost_eucl_slice_loc` (b), direct route) over the
window interior estimate `SliceChartInteriorDerivativeWindowStatement` and the
time-variation child `SliceChartGramTimeDerivativeStatement`.

* Space: at time `t`, `|∇ G_ij| ≤ |∇²ŷᵢ| |∇ŷⱼ| + |∇²ŷⱼ| |∇ŷᵢ| ≤ 2 C² / s` on the
  time-`t` ball `B_t(q, s/4)`, which contains `B_t(x, s/20)` because
  `s/5 + s/20 = s/4`. The local gradient-to-Lipschitz estimate on that ball gives
  `|G_ij(x', t) - G_ij(x, t)| ≤ 2 C² ρ`.
* Time: at the fixed point `x'`, `|Ric| ≤ 64 / s²` (curvature radius), `|∇ŷ| ≤ C` and
  `|∇³ŷ| ≤ C / s²` on `[t', t]`, so the child gives
  `|G_ij(x', t) - G_ij(x', t')| ≤ 65 K C² (t - t') / s²`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open Bamler.StdParabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE

namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- **Oscillation of a gradient pairing on a ball.** If `|∇f|, |∇h| ≤ C` and
`|∇²f|, |∇²h| ≤ D` on the ball `B(x, R)`, the pairing `g(∇f, ∇h)` changes between `x`
and any `x' ∈ B(x, R)` by at most `2 C D d(x, x')`. -/
theorem abs_gradient_inner_sub_le_of_ball (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    {x x' : M} {R C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ z, riemannianEDistOf g x z < ENNReal.ofReal R →
      g.inner z (gradientFun g f z) (gradientFun g f z) ≤ C ^ 2 ∧
      g.inner z (gradientFun g h z) (gradientFun g h z) ≤ C ^ 2 ∧
      normSq0S g z 2 (hessTensorAt g f z) ≤ D ^ 2 ∧
      normSq0S g z 2 (hessTensorAt g h z) ≤ D ^ 2)
    (hx' : riemannianEDistOf g x x' < ENNReal.ofReal R) :
    |g.inner x' (gradientFun g f x') (gradientFun g h x') -
        g.inner x (gradientFun g f x) (gradientFun g h x)| ≤
      2 * C * D * (riemannianEDistOf g x x').toReal := by
  have hF := gradient_inner_contMDiff g hf hh
  have hCD : 0 ≤ 2 * C * D := by positivity
  have hgrad : ∀ z, riemannianEDistOf g x z < ENNReal.ofReal R →
      g.inner z (gradientFun g (fun y => g.inner y (gradientFun g f y) (gradientFun g h y)) z)
        (gradientFun g (fun y => g.inner y (gradientFun g f y) (gradientFun g h y)) z) ≤
        ((⟨2 * C * D, hCD⟩ : ℝ≥0) : ℝ) ^ 2 := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hb z hz
    have hn := gradient_inner_norm_le g hf hh z
    have s1 : Real.sqrt (g.inner z (gradientFun g f z) (gradientFun g f z)) ≤ C :=
      Real.sqrt_le_iff.mpr ⟨hC, h1⟩
    have s2 : Real.sqrt (g.inner z (gradientFun g h z) (gradientFun g h z)) ≤ C :=
      Real.sqrt_le_iff.mpr ⟨hC, h2⟩
    have s3 : Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) ≤ D :=
      Real.sqrt_le_iff.mpr ⟨hD, h3⟩
    have s4 : Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) ≤ D :=
      Real.sqrt_le_iff.mpr ⟨hD, h4⟩
    have hle : Real.sqrt (g.inner z
        (gradientFun g (fun y => g.inner y (gradientFun g f y) (gradientFun g h y)) z)
        (gradientFun g (fun y => g.inner y (gradientFun g f y) (gradientFun g h y)) z)) ≤
        2 * C * D := by
      refine hn.trans ?_
      calc _ ≤ D * C + D * C := add_le_add
              (mul_le_mul s3 s2 (Real.sqrt_nonneg _) hD)
              (mul_le_mul s4 s1 (Real.sqrt_nonneg _) hD)
        _ = 2 * C * D := by ring
    exact RicciFlow.Bamler.Structure.le_sq_of_sqrt_le hle le_rfl
  have hr : (riemannianEDistOf g x x').toReal < R := ENNReal.toReal_lt_of_lt_ofReal hx'
  have hle : riemannianEDistOf g x x' ≤ ENNReal.ofReal (riemannianEDistOf g x x').toReal := by
    rw [ENNReal.ofReal_toReal (hx'.trans_le le_top).ne]
  have h := norm_sub_le_mul_of_mfderiv_bound_on_ball g x (hF.of_le (by simp)).contMDiffOn hCD
    (fun z hz v => norm_mfderiv_le_of_gradient_sq_le g _ z (hgrad z hz) v)
    ENNReal.toReal_nonneg hr hle
  simpa only [Real.norm_eq_abs] using h

end DifferentialGeometry.Geometry.Operator

namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The transformed coordinates are jointly smooth caloric functions on the original
splitting band. -/
theorem sliceChart_transformed_smooth_heat {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} {y : Fin 2 → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (q : X.data.M) (t : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (splittingLinearAction B (poleShiftedCoordinates y t q) i))
      (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ×ˢ univ)) ∧
    (∀ i σ, σ ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) → ∀ x,
      HasDerivWithinAt (fun σ' => splittingLinearAction B (poleShiftedCoordinates y t q) i σ' x)
        (sliceLaplacian X.data.S.base.metric σ
          (splittingLinearAction B (poleShiftedCoordinates y t q) i σ) x)
        (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)) σ) := by
  set g := X.data.S.base.metric with hg
  set a := splittingStart 0 δ 1 with ha
  set b := splittingEnd 0 δ 1 with hb
  have hshift_smooth : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (poleShiftedCoordinates y t q j)) (Icc a b ×ˢ univ) := by
    intro j
    change ContMDiffOn _ _ ∞ (fun p : ℝ × X.data.M => Function.uncurry (y j) p - y j t q) _
    exact (hy.smooth j).sub contMDiffOn_const
  have hshift_heat : ∀ j σ, σ ∈ Icc a b → ∀ x,
      HasDerivWithinAt (fun σ' => poleShiftedCoordinates y t q j σ' x)
        (sliceLaplacian g σ (poleShiftedCoordinates y t q j σ) x) (Icc a b) σ := by
    intro j σ hσ x
    have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j σ) :=
      splitting_component_contMDiff (hy.smooth j) hσ
    have hl : sliceLaplacian g σ (poleShiftedCoordinates y t q j σ) x =
        sliceLaplacian g σ (y j σ) x :=
      DifferentialGeometry.Geometry.Operator.laplacian_sub_const (LeviCivita (g σ)) (g σ)
        (y j t q) (fun w => hsm.mdifferentiableAt (by simp)) x
    rw [hl]
    exact (hy.heat j σ hσ x).sub_const (y j t q)
  exact splittingLinearAction_smooth_heatWithin g (Icc a b) 2
    (poleShiftedCoordinates y t q) B hshift_smooth hshift_heat

/-- **The pointwise Gram oscillation, over the window interior estimate and the
time-variation child.** -/
theorem sliceChartGramPointOscillation_of_window
    (hW : SliceChartInteriorDerivativeWindowStatement.{u, uE})
    (hT : SliceChartGramTimeDerivativeStatement.{u, uE}) :
    SliceChartGramPointOscillationStatement.{u, uE} := by
  intro A
  obtain ⟨C, η₁, h₁, hC, hη₁, hh₁, hw⟩ := hW A
  obtain ⟨K, hK, hT'⟩ := hT
  refine ⟨2 * C ^ 2 + 65 * K * C ^ 2, min h₁ (1 / 4), min η₁ 1, by positivity,
    lt_min hh₁.1 (by norm_num), lt_min hη₁ one_pos, ?_⟩
  intro E _ _ _ hdim X δ y htime hJ hy q t η s B ht hη hs hkst hst0 hend hrad hent hv g yh
    x hx ρ hρ x' hxx' t' ht' i j
  have hs0 : 0 < s := hs.1
  have hs2 : 0 < s ^ 2 := by positivity
  have hη' : η ∈ Ioc (0 : ℝ) η₁ := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have hη1 : η ≤ 1 := hη.2.trans (min_le_right _ _)
  have hwin := hw E hdim X δ y htime hJ hy q t η s B ht hη' hs hkst hst0 hend hrad hent hv
  have hhmin : min h₁ (1 / 4) ≤ h₁ := min_le_left _ _
  have hh14 : min h₁ (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hhpos : 0 < min h₁ (1 / 4) := lt_min hh₁.1 (by norm_num)
  -- the window bounds
  have hb : ∀ (k : Fin 2) (σ : ℝ) (z : X.data.M), σ ∈ Icc (t - h₁ * s ^ 2) t →
      riemannianEDistOf (g t) q z < ENNReal.ofReal (s / 4) →
      (g σ).inner z (gradientFun (g σ) (yh k σ) z) (gradientFun (g σ) (yh k σ) z) ≤ C ^ 2 ∧
      normSq0S (g σ) z 2 (hessTensorAt (g σ) (yh k σ) z) ≤ (C / s) ^ 2 ∧
      funDerivNorm (g σ) 3 (yh k σ) z ≤ C / s ^ 2 :=
    fun k σ z hσ hz => hwin k σ z hσ hz
  -- the distances
  have hρs : ρ * s ≤ s / 20 := by nlinarith only [hρ.2, hs0]
  have hball : ∀ z, riemannianEDistOf (g t) x z < ENNReal.ofReal (s / 20) →
      riemannianEDistOf (g t) q z < ENNReal.ofReal (s / 4) := by
    intro z hz
    calc riemannianEDistOf (g t) q z
        ≤ riemannianEDistOf (g t) q x + riemannianEDistOf (g t) x z :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (s / 5) + ENNReal.ofReal (s / 20) := ENNReal.add_lt_add hx hz
      _ = ENNReal.ofReal (s / 5 + s / 20) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal (s / 4) := by ring_nf
  have hxx'' : riemannianEDistOf (g t) x x' < ENNReal.ofReal (s / 20) :=
    hxx'.trans_le (ENNReal.ofReal_le_ofReal hρs)
  have hqx' := hball x' hxx''
  -- the band
  obtain ⟨hus, huh⟩ := sliceChart_transformed_smooth_heat X hy q t B
  have hss : splittingStart t η s = t - η⁻¹ * s ^ 2 := rfl
  have hηinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη.1).mpr hη1
  have hhη : h₁ * s ^ 2 ≤ η⁻¹ * s ^ 2 :=
    mul_le_mul_of_nonneg_right (hh₁.2.trans hηinv) hs2.le
  have hband : Icc (t - h₁ * s ^ 2) t ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro σ hσ
    exact ⟨by linarith only [hst0, hss, hhη, hσ.1], by linarith only [hend, hs2, hσ.2]⟩
  have htt : t ∈ Icc (t - h₁ * s ^ 2) t :=
    ⟨by linarith only [mul_pos hh₁.1 hs2], le_rfl⟩
  have hsm : ∀ k : Fin 2, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (yh k t) :=
    fun k => splitting_component_contMDiff (hus k) (hband htt)
  -- space
  have hspace := abs_gradient_inner_sub_le_of_ball (g t) (hsm i) (hsm j) hC.le
    (div_pos hC hs0).le (R := s / 20)
    (fun z hz => ⟨(hb i t z htt (hball z hz)).1, (hb j t z htt (hball z hz)).1,
      (hb i t z htt (hball z hz)).2.1, (hb j t z htt (hball z hz)).2.1⟩) hxx''
  have hd : (riemannianEDistOf (g t) x x').toReal ≤ ρ * s :=
    (ENNReal.toReal_lt_of_lt_ofReal hxx').le
  have hspace' : |(g t).inner x' (gradientFun (g t) (yh i t) x') (gradientFun (g t) (yh j t) x') -
      (g t).inner x (gradientFun (g t) (yh i t) x) (gradientFun (g t) (yh j t) x)| ≤
      2 * C ^ 2 * ρ := by
    refine hspace.trans ?_
    calc 2 * C * (C / s) * (riemannianEDistOf (g t) x x').toReal
        ≤ 2 * C * (C / s) * (ρ * s) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 2 * C ^ 2 * ρ := by field_simp
  -- time
  have ht'w : Icc t' t ⊆ Icc (t - h₁ * s ^ 2) t := by
    intro σ hσ
    exact ⟨by nlinarith only [ht'.1, hσ.1, hhmin, hs2], hσ.2⟩
  have hreg : Icc t' t ⊆ X.domain.regular := by
    intro σ hσ
    refine hJ ⟨?_, by linarith only [hσ.2, ht.2]⟩
    linarith only [hkst, hss, hhη, (ht'w hσ).1]
  have hsub : Icc t' t ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := ht'w.trans hband
  have hrad' : IsCurvatureRadius X.data.S q t (s / 2) :=
    isCurvatureRadius_of_lt X.data.S (by linarith only [hs0])
      (((ENNReal.ofReal_lt_ofReal_iff hs0).mpr (by linarith only [hs0])).trans_le hrad)
  have hqx'2 : riemannianEDistOf (g t) q x' < ENNReal.ofReal (s / 2) :=
    hqx'.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hs0]))
  have htime := hT' E hdim X t' t ht'.2 hreg yh
    (fun k => (hus k).mono (prod_mono hsub subset_rfl))
    (fun k σ hσ z => (huh k σ (hsub hσ) z).mono hsub) x' (64 / s ^ 2) C (C / s ^ 2) hC.le
    (fun σ hσ => ⟨sqrt_normSq0S_ricciAt_le_of_isCurvatureRadius hdim X.data.S hrad'
        (X.domain.regular_subset (hreg hσ))
        (by
          rw [abs_le]
          constructor <;> nlinarith only [hσ.1, hσ.2, ht'.1, hh14, hs2])
        hqx'2,
      fun k => ⟨(hb k σ x' (ht'w hσ) hqx').1, (hb k σ x' (ht'w hσ) hqx').2.2⟩⟩) i j
  have hK' : K * (64 / s ^ 2 * C ^ 2 + C * (C / s ^ 2)) * (t - t') =
      65 * K * C ^ 2 * ((t - t') / s ^ 2) := by
    field_simp
    ring
  rw [hK'] at htime
  have hu : 0 ≤ (t - t') / s ^ 2 := div_nonneg (by linarith only [ht'.2]) hs2.le
  have hρ0 : 0 ≤ ρ := hρ.1.le
  have hKC : 0 ≤ 65 * K * C ^ 2 := by positivity
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  calc _ ≤ |(g t').inner x' (gradientFun (g t') (yh i t') x') (gradientFun (g t') (yh j t') x') -
          (g t).inner x' (gradientFun (g t) (yh i t) x') (gradientFun (g t) (yh j t) x')| +
        |(g t).inner x' (gradientFun (g t) (yh i t) x') (gradientFun (g t) (yh j t) x') -
          (g t).inner x (gradientFun (g t) (yh i t) x) (gradientFun (g t) (yh j t) x)| :=
        abs_sub_le _ _ _
    _ ≤ 65 * K * C ^ 2 * ((t - t') / s ^ 2) + 2 * C ^ 2 * ρ := by
        rw [abs_sub_comm]
        exact add_le_add htime hspace'
    _ ≤ (2 * C ^ 2 + 65 * K * C ^ 2) * (ρ + (t - t') / s ^ 2) := by
        nlinarith only [mul_nonneg hKC hρ0, mul_nonneg hC2 hu]

end RicciFlow.Bamler.Structure
