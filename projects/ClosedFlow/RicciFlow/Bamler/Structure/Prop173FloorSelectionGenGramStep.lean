/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramStepCore

/-! # The prefix Gram step for `k = n - 2` coordinates over three children

Bamler III, arXiv:2009.03243v2, `Lem_transformation_estimates`, induction step `l → l + 1`
of `Prop_Transformation_Theorem`. This file proves `SplitPrefixGramStepStatementGen E n l`
(`splitPrefixGramStepGen_of_children`) over the children of
`Prop173FloorSelectionGenGramStepChildren`, porting the dimension-four
`originalPairGramImprovementOfStrongFirst_of_jacobianMass` from `Fin 2` to `Fin (l + 1)`.

At a passing radius `r` the `η`-normalized shifted prefix `B z` is rescaled by `c = r⁻²`. Its
first `l` rows are `(B' Cm⁻¹)` times the `κ`-normalized shifted prefix of length `l` (`B` is
lower triangular, `B'` its upper-left block). The old-slice energy of the last row and the
Jacobian mass come from the branch child; the heat discrepancy of
`|ω_{l+1}(B z)| = det B · |ω_{l+1}(y)|` comes from the band heat error child at the outer
radius `R = sqrt(Tlarge) r`, where the stopping defect is `≤ 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Operator DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure

section Helpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem gramStep_slice_mdifferentiable {J : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    {τ : ℝ} (hτ : τ ∈ J) : MDifferentiable I 𝓘(ℝ, ℝ) (u τ) := by
  have h : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u τ) := by
    apply contMDiffOn_univ.mp
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ ↦ ⟨hτ, mem_univ _⟩)
  exact h.mdifferentiable (by simp)

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The first `l` rows of a lower triangular action on `l + 1` coordinates, after rescaling,
are a matrix image of the rescaled action of `Cm` on the first `l` coordinates. -/
theorem gramStep_rescaled_prefix_relation {l : ℕ} (c t : ℝ)
    (B : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) (hB : B.IsLowerTriangular)
    (Cm : Matrix (Fin l) (Fin l) ℝ) [Invertible Cm]
    (z : Fin (l + 1) → ℝ → M → ℝ) (z' : Fin l → ℝ → M → ℝ)
    (hz : ∀ j, z j.castSucc = z' j) (i : Fin l) (s : ℝ) :
    rescaledSplittingCoordinates c t (splittingLinearAction B z) i.castSucc s =
      ∑ a, (Matrix.of (fun i j : Fin l => B i.castSucc j.castSucc) * Cm⁻¹) i a •
        rescaledSplittingCoordinates c t (splittingLinearAction Cm z') a s := by
  classical
  funext x
  have hBl : B i.castSucc (Fin.last l) = 0 := hB (Fin.castSucc_lt_last i)
  have key := congrFun (congrFun (congrFun (splittingLinearAction_mul
    (Matrix.of (fun i j : Fin l => B i.castSucc j.castSucc) * Cm⁻¹) Cm z') i) (t + s / c)) x
  rw [Matrix.inv_mul_cancel_right_of_invertible] at key
  simp only [splittingLinearAction, Matrix.of_apply] at key
  simp only [rescaledSplittingCoordinates, splittingLinearAction, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, hBl, zero_mul, add_zero, hz]
  rw [key, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The square root of the gradient Gram determinant of a matrix action on shifted functions
is `det B` times that of the functions. -/
theorem gramStep_sqrt_det_linearAction (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Matrix (Fin k) (Fin k) ℝ) (hB : 0 < B.det) (f : Fin k → M → ℝ) (a : Fin k → ℝ)
    (x : M) (hf : ∀ j, MDifferentiableAt I 𝓘(ℝ) (f j) x) :
    Real.sqrt (Matrix.det (fun i j : Fin k =>
      g.inner x (gradientFun g (fun x' => ∑ m, B i m * (f m x' - a m)) x)
        (gradientFun g (fun x' => ∑ m, B j m * (f m x' - a m)) x))) =
      B.det * Real.sqrt (Matrix.of (fun i j : Fin k =>
        g.inner x (gradientFun g (f i) x) (gradientFun g (f j) x))).det := by
  classical
  have hfun (i : Fin k) : (fun x' => ∑ m, B i m * (f m x' - a m)) =
      ∑ m, B i m • (fun x' => f m x' - a m) := by
    funext x'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hd (m : Fin k) : MDifferentiableAt I 𝓘(ℝ) (fun x' => f m x' - a m) x :=
    (hf m).sub mdifferentiableAt_const
  have hgrad (m : Fin k) : gradientFun g (fun x' => f m x' - a m) x = gradientFun g (f m) x := by
    rw [gradientFun_sub g (hf m) mdifferentiableAt_const, gradientFun_const, sub_zero]
  have hmat : (fun i j : Fin k =>
      g.inner x (gradientFun g (fun x' => ∑ m, B i m * (f m x' - a m)) x)
        (gradientFun g (fun x' => ∑ m, B j m * (f m x' - a m)) x)) =
      B * Matrix.of (fun i j : Fin k =>
        g.inner x (gradientFun g (f i) x) (gradientFun g (f j) x)) * B.transpose := by
    funext i j
    rw [hfun i, hfun j, gradient_pairing_sum_smul g hd hd]
    simp only [hgrad, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro m' _
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show B.det * Matrix.det (Matrix.of (fun i j : Fin k =>
        g.inner x (gradientFun g (f i) x) (gradientFun g (f j) x))) * B.det =
      B.det ^ 2 * Matrix.det (Matrix.of (fun i j : Fin k =>
        g.inner x (gradientFun g (f i) x) (gradientFun g (f j) x))) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB.le]

end Helpers

section Unit
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The unit-scale slice energy of rescaled coordinates is the physical one. -/
theorem gramStep_unit_slice_normGradSq (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {c : ℝ} (hc : 0 < c) (t : ℝ) (q : M) {ι : Type*}
    (w : ι → ℝ → M → ℝ) (i : ι) (s : ℝ)
    (hw : ∀ x, MDifferentiableAt I 𝓘(ℝ) (w i (t + s / c)) x) :
    (∫ x, normGradSqFun (rescaledMetricFamily g c hc t s)
        (rescaledSplittingCoordinates c t w i s) x
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) K c t) 0 q s) =
      ∫ x, normGradSqFun (g (t + s / c)) (w i (t + s / c)) x
        ∂conjugateKernelMeasure g K t q (t + s / c) := by
  have hμ := conjugateKernelMeasure_rescaled g K hc t t (t + s / c) q
  have hback : c * (t + s / c - t) = s := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  rw [hback, sub_self, mul_zero] at hμ
  rw [hμ]
  apply integral_congr_ae
  filter_upwards with x
  exact rescaled_gradient_pairing g hc t w s x i i (hw x) (hw x)

end Unit

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The unit heat discrepancy of the rescaled normalized prefix Jacobian, from the physical
band heat error at the outer radius and the Jacobian mass. -/
theorem gramStep_heat_band (X : ClosedUnitRicciSource.{u} E) {n l : ℕ}
    (hl : l + 1 ≤ n - 2) (y : Fin (n - 2) → ℝ → X.data.M → ℝ)
    (hys : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i)) (Icc (-3 : ℝ) (-1) ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M) {η Tlarge σ r c Cmass : ℝ}
    (hη0 : 0 < η) (hη20 : η ≤ 1 / 20) (hT0 : 0 < Tlarge) (hηT : η⁻¹ ≤ Tlarge)
    (hσ0 : 0 < σ) (hr0 : 0 < r) (hTr2 : Tlarge * r ^ 2 ≤ 1 / 100) (hc : 0 < c)
    (hcdef : c = (r ^ 2)⁻¹)
    (B : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) (hdetB : 0 < B.det)
    (hband : (∫ v in (t - η⁻¹ * r ^ 2)..(t - η * r ^ 2), ∫ x,
      |splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x -
        kernelEvolution X.data.S.base.metric X.kernel (t - Tlarge * r ^ 2)
          (splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ (t - Tlarge * r ^ 2)) v x|
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) ≤
      (η⁻¹ - η) * r ^ 2 * ((σ / (Tlarge * r ^ 2)) *
        ∫ v in (t - Tlarge * r ^ 2)..(t - Tlarge * r ^ 2 / 2), ∫ x,
          splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v))
    (hmass : B.det * (∫ v in (t - Tlarge * r ^ 2)..(t - Tlarge * r ^ 2 / 2), ∫ x,
          splitPrefixJacobianGen X y ⟨l + 1, by omega⟩ v x
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q v) ≤
      Cmass * Tlarge * (Tlarge * r ^ 2)) :
    let g := X.data.S.base.metric
    let z := poleShiftedCoordinates (gramPrefixGen hl y) t q
    let Y := rescaledSplittingCoordinates c t (splittingLinearAction B z)
    (∫ s in (-(η⁻¹))..(-η), ∫ x,
      |Real.sqrt (Matrix.det (fun k l : Fin (l + 1) =>
          (rescaledMetricFamily g c hc t s).inner x
            (gradientFun (rescaledMetricFamily g c hc t s) (Y k s) x)
            (gradientFun (rescaledMetricFamily g c hc t s) (Y l s) x))) -
        kernelEvolution (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) (-Tlarge)
          (fun x => Real.sqrt (Matrix.det (fun k l : Fin (l + 1) =>
            (rescaledMetricFamily g c hc t (-Tlarge)).inner x
              (gradientFun (rescaledMetricFamily g c hc t (-Tlarge)) (Y k (-Tlarge)) x)
              (gradientFun (rescaledMetricFamily g c hc t (-Tlarge)) (Y l (-Tlarge)) x))))
          s x|
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) ≤
      σ * ((η⁻¹ - η) * Cmass * Tlarge) := by
  intro g z Y
  let Jl : ℝ → X.data.M → ℝ := splitPrefixJacobianGen X y ⟨l + 1, by omega⟩
  have hr2 : 0 < r ^ 2 := by positivity
  have hcinv : c⁻¹ = r ^ 2 := by rw [hcdef, inv_inv]
  have hηinv : 20 ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hη0]; linarith only [hη20]
  have hηr : η⁻¹ * r ^ 2 ≤ 1 / 100 := by nlinarith only [hηT, hTr2, hr2]
  have hjac (s : ℝ) (hs : t + s / c ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      Real.sqrt (Matrix.det (fun k l : Fin (l + 1) =>
        (rescaledMetricFamily g c hc t s).inner x
          (gradientFun (rescaledMetricFamily g c hc t s) (Y k s) x)
          (gradientFun (rescaledMetricFamily g c hc t s) (Y l s) x))) =
        B.det * Jl (t + s / c) x := by
    have hzs (i : Fin (l + 1)) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (z i)) (Icc (-3 : ℝ) (-1) ×ˢ univ) :=
      (hys _).sub contMDiffOn_const
    have hd (k : Fin (l + 1)) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
        (splittingLinearAction B z k (t + s / c)) x :=
      gramStep_slice_mdifferentiable (splittingLinearAction_contMDiffOn z B hzs k) hs x
    have hpair (k k' : Fin (l + 1)) := rescaled_gradient_pairing g hc t
      (splittingLinearAction B z) s x k k' (hd k) (hd k')
    simp only [Y, hpair]
    exact gramStep_sqrt_det_linearAction (g (t + s / c)) B hdetB
      (fun j => gramPrefixGen hl y j (t + s / c)) (fun j => gramPrefixGen hl y j t q) x
      (fun j => gramStep_slice_mdifferentiable (hys _) hs x)
  have hTwin : t + -Tlarge / c ∈ Icc (-3 : ℝ) (-1) := by
    rw [div_eq_mul_inv, hcinv]
    constructor <;> nlinarith only [hTr2, ht.1, ht.2, hT0, hr2]
  have hWT : (fun x => Real.sqrt (Matrix.det (fun k l : Fin (l + 1) =>
            (rescaledMetricFamily g c hc t (-Tlarge)).inner x
              (gradientFun (rescaledMetricFamily g c hc t (-Tlarge)) (Y k (-Tlarge)) x)
              (gradientFun (rescaledMetricFamily g c hc t (-Tlarge)) (Y l (-Tlarge)) x)))) =
        fun x => B.det * Jl (t + -Tlarge / c) x :=
    funext (hjac (-Tlarge) hTwin)
  have hdev := conjugate_deviation_band_rescaled g X.kernel hc t t (t - Tlarge * r ^ 2)
    (t - η⁻¹ * r ^ 2) (t - η * r ^ 2) q (fun v x => B.det * Jl v x)
  dsimp only at hdev
  have e1 : c * (t - η⁻¹ * r ^ 2 - t) = -(η⁻¹) := by
    rw [hcdef]; field_simp; ring
  have e2 : c * (t - η * r ^ 2 - t) = -η := by rw [hcdef]; field_simp; ring
  have e3 : c * (t - Tlarge * r ^ 2 - t) = -Tlarge := by rw [hcdef]; field_simp; ring
  have e4 : c * (t - t) = 0 := by ring
  rw [e1, e2, e3, e4] at hdev
  have hTr2' : 0 < Tlarge * r ^ 2 := by positivity
  calc _ = c * ∫ v in (t - η⁻¹ * r ^ 2)..(t - η * r ^ 2), ∫ x,
          |B.det * Jl v x - kernelEvolution g X.kernel (t - Tlarge * r ^ 2)
              (fun x => B.det * Jl (t - Tlarge * r ^ 2) x) v x|
            ∂conjugateKernelMeasure g X.kernel t q v := by
        rw [← hdev, hWT]
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by linarith only [hηinv, hη20])] at hs
        have hswin : t + s / c ∈ Icc (-3 : ℝ) (-1) := by
          rw [div_eq_mul_inv, hcinv]
          constructor <;> nlinarith only [hηr, hs.1, hs.2, ht.1, ht.2, hr2, hη0]
        apply integral_congr_ae
        filter_upwards with x
        rw [hjac s hswin x]
    _ = c * (B.det * ∫ v in (t - η⁻¹ * r ^ 2)..(t - η * r ^ 2), ∫ x,
          |Jl v x - kernelEvolution g X.kernel (t - Tlarge * r ^ 2)
              (Jl (t - Tlarge * r ^ 2)) v x|
          ∂conjugateKernelMeasure g X.kernel t q v) := by
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro v _
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        rw [kernelEvolution_const_mul, ← mul_sub, abs_mul, abs_of_pos hdetB]
    _ ≤ c * (B.det * ((η⁻¹ - η) * r ^ 2 * ((σ / (Tlarge * r ^ 2)) *
          ∫ v in (t - Tlarge * r ^ 2)..(t - Tlarge * r ^ 2 / 2), ∫ x, Jl v x
            ∂conjugateKernelMeasure g X.kernel t q v))) := by
        gcongr
    _ = ((η⁻¹ - η) * σ / (Tlarge * r ^ 2)) * (B.det *
          ∫ v in (t - Tlarge * r ^ 2)..(t - Tlarge * r ^ 2 / 2), ∫ x, Jl v x
            ∂conjugateKernelMeasure g X.kernel t q v) := by
        rw [hcdef]; field_simp
    _ ≤ ((η⁻¹ - η) * σ / (Tlarge * r ^ 2)) * (Cmass * Tlarge * (Tlarge * r ^ 2)) := by
        have hL : 0 < η⁻¹ - η := by linarith only [hηinv, hη20]
        have : 0 ≤ (η⁻¹ - η) * σ / (Tlarge * r ^ 2) := by positivity
        exact mul_le_mul_of_nonneg_left hmass this
    _ = σ * ((η⁻¹ - η) * Cmass * Tlarge) := by field_simp

/-- **The prefix Gram step over its three children.** -/
theorem splitPrefixGramStepGen_of_children {n l : ℕ}
    (hheat : SplitPrefixBandHeatErrorStatementGen.{u} E n)
    (hbb : SplitPrefixBranchBoundsStatementGen.{u} E n l)
    (hcal : SplitPrefixCalibrationStatementGen.{u, uE}) :
    SplitPrefixGramStepStatementGen.{u} E n l := by
  intro hdim hn hl A F
  have hln : l ≤ n := by omega
  obtain ⟨η₁, hη₁, Cmass, hCmass, hbranch⟩ := hbb hdim hn hl
  refine ⟨min (1 / 20) η₁, lt_min (by norm_num) hη₁, ?_⟩
  intro η hη
  have hη0 : 0 < η := hη.1
  have hη20 : η ≤ 1 / 20 := hη.2.trans (min_le_left _ _)
  have hη1' : η ≤ η₁ := hη.2.trans (min_le_right _ _)
  have hη1 : η < 1 := by linarith only [hη20]
  obtain ⟨Tlarge, hTη, e₀, he₀, b, hb, hbη2, hbT, κ₀, hκ₀, hκ₀b, hcore⟩ :=
    prefixUnitCoreGen.{u, uE} hcal hln η ⟨hη0, by linarith only [hη20]⟩
  have hηinv : 20 ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hη0]; linarith only [hη20]
  have hTge1 : 1 ≤ Tlarge := by linarith only [hTη, hηinv]
  have hT0 : 0 < Tlarge := by linarith only [hTge1]
  have hb1 : b < 1 := by linarith only [hbη2, hη20]
  have hL : 0 < η⁻¹ - η := by linarith only [hηinv, hη20]
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ
  have hκ0 : 0 < κ := hκ.1
  have hκb : κ ≤ b := hκ.2.trans hκ₀b
  have hκ1 : κ < 1 := hκb.trans_lt hb1
  refine ⟨min (1 / 2) (min (η / Tlarge) (e₀ / ((η⁻¹ - η) * Cmass * Tlarge))),
    lt_min (by norm_num) (lt_min (by positivity) (by positivity)), ?_⟩
  intro σ hσ
  have hσ0 : 0 < σ := hσ.1
  have hσT : σ * Tlarge ≤ η := by
    have h := hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hT0] at h
  have hσe : σ * ((η⁻¹ - η) * Cmass * Tlarge) ≤ e₀ := by
    have h := hσ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity)] at h
  have hsqT : 1 ≤ Real.sqrt Tlarge := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hTge1
  refine ⟨min (1 / 10) (min ((10 * Real.sqrt Tlarge)⁻¹) (κ * b / 8)),
    ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _⟩,
    1 / 512, by norm_num, ?_⟩
  intro X htime δ hδ ha hJ hN hstatic y hy t ht q hq r hr hpass hbr hκbr
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hl' : l ≤ n - 2 := Nat.le_of_succ_le hl
  let g := X.data.S.base.metric
  let z := poleShiftedCoordinates (gramPrefixGen hl y) t q
  let z' := poleShiftedCoordinates (gramPrefixGen hl' y) t q
  let Jl : ℝ → X.data.M → ℝ := splitPrefixJacobianGen X y ⟨l + 1, by omega⟩
  have hr0 : 0 < r := hr.1
  have hr10 : r ≤ 1 / 10 := hr.2.trans (min_le_left _ _)
  have hrT : r ≤ (10 * Real.sqrt Tlarge)⁻¹ :=
    hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrb : r ≤ κ * b / 8 := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr2 : 0 < r ^ 2 := by positivity
  have hr2b' : r ^ 2 ≤ κ * b / 80 := by
    have h := mul_le_mul hr10 hrb hr0.le (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith only [h]
  have hr2b : r ^ 2 / b ≤ κ / 80 := by
    rw [div_le_iff₀ hb]; linarith only [hr2b']
  have hr2κ : r ^ 2 / κ ≤ 1 / 80 := by
    rw [div_le_iff₀ hκ0]; nlinarith only [hr2b', hb1, hκ0]
  have hκr : κ⁻¹ * r ^ 2 ≤ 1 / 80 := by rw [inv_mul_eq_div]; exact hr2κ
  have hbinv : b⁻¹ * r ^ 2 ≤ 1 / 80 := by
    rw [inv_mul_eq_div]; linarith only [hr2b, hκ1]
  have hηκ : η⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ0 (hκb.trans (by linarith only [hbη2, hη0]))
  have hηr : η⁻¹ * r ^ 2 ≤ 1 / 80 := by nlinarith only [hηκ, hκr, hr2]
  have h4ηb : (η / 4)⁻¹ * (r ^ 2 / b) ≤ 1 / 20 := by
    have h1 : (η / 4)⁻¹ ≤ 4 * κ⁻¹ := by
      rw [inv_div, div_eq_mul_inv]; linarith only [hηκ]
    calc (η / 4)⁻¹ * (r ^ 2 / b) ≤ (4 * κ⁻¹) * (κ / 80) := by gcongr
      _ = 1 / 20 := by field_simp; norm_num
  -- the outer radius `R = sqrt(Tlarge) r`
  have hR2 : (Real.sqrt Tlarge * r) ^ 2 = Tlarge * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hT0.le]
  have hRr : r ≤ Real.sqrt Tlarge * r := le_mul_of_one_le_left hr0.le hsqT
  have hR10 : Real.sqrt Tlarge * r ≤ 1 / 10 := by
    calc Real.sqrt Tlarge * r ≤ Real.sqrt Tlarge * (10 * Real.sqrt Tlarge)⁻¹ := by gcongr
      _ = 1 / 10 := by field_simp
  have hTr2 : Tlarge * r ^ 2 ≤ 1 / 100 := by
    rw [← hR2]; nlinarith only [hR10, hRr, hr0]
  -- the energy radius `Rb = r / sqrt b`
  obtain ⟨Rb, hRbdef⟩ : ∃ Rb : ℝ, Rb = Real.sqrt (r ^ 2 / b) := ⟨_, rfl⟩
  have hRb2 : Rb ^ 2 = r ^ 2 / b := by rw [hRbdef, Real.sq_sqrt (by positivity)]
  have hrRb : r ≤ Rb := by
    rw [hRbdef]; exact Real.le_sqrt_of_sq_le (le_div_self hr2.le hb hb1.le)
  have hRb1 : Rb ≤ 1 := by
    rw [hRbdef, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith only [hr2b, hκ1])
  -- the original row
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hgX : MetricFamilyLocallySmoothOn g X.kernelStart X.time := by
    rw [htime]; exact hg
  have hδ512 : δ ≤ 1 / 512 := hδ.2
  have hδ' : δ ∈ Ioc (0 : ℝ) (1 / 512) := ⟨hδ.1, hδ512⟩
  have hδinv : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]; linarith only [hδ512]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have ha3 : X.kernelStart ≤ -3 := by linarith only [haδ, hδinv]
  have hDsplit : Icc (-3 : ℝ) (-1) ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hδinv, hδ512]
  have hys (i : Fin (n - 2)) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i)) (Icc (-3 : ℝ) (-1) ×ˢ univ) :=
    (hy.smooth i).mono (prod_mono hDsplit Subset.rfl)
  have hzs (i : Fin (l + 1)) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z i)) (Icc (-3 : ℝ) (-1) ×ˢ univ) :=
    (hys _).sub contMDiffOn_const
  have hzh (i : Fin (l + 1)) (v : ℝ) (hv : v ∈ Icc (-3 : ℝ) (-1)) (x : X.data.M) :
      HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x)
        (Icc (-3 : ℝ) (-1)) v := by
    have h := ((hy.heat (Fin.castLE hl i) v (hDsplit hv) x).mono hDsplit).sub_const
      (y (Fin.castLE hl i) t q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g v)
      (y (Fin.castLE hl i) t q)
      (fun _ => (gramStep_slice_mdifferentiable (hys _) hv) _) x).symm
  have hzJ (J : Set ℝ) (hJ3 : J ⊆ Icc (-3 : ℝ) (-1)) :
      (∀ i : Fin (l + 1), ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (z i)) (J ×ˢ univ)) ∧
      (∀ (i : Fin (l + 1)) (v : ℝ), v ∈ J → ∀ x,
        HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x) J v) :=
    ⟨fun i => (hzs i).mono (prod_mono hJ3 Subset.rfl),
      fun i v hv x => (hzh i v (hJ3 hv) x).mono hJ3⟩
  -- time windows inside `[-3, -1]`
  have hwin (ε : ℝ) (hε : 0 < ε) (hεr : ε⁻¹ * r ^ 2 ≤ 1 / 80) :
      Icc (splittingStart t ε r) (splittingEnd t ε r) ⊆ Icc (-3 : ℝ) (-1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, mem_Icc] at hv ⊢
    constructor <;> nlinarith only [hv.1, hv.2, hεr, ht.1, ht.2, hε, hr2]
  have hsplitη := hwin η hη0 hηr
  have hsplitb := hwin b hb hbinv
  have hEwin : Icc (splittingStart t (η / 4) Rb) t ⊆ Icc (-3 : ℝ) (-1) := by
    intro v hv
    simp only [splittingStart, mem_Icc, hRb2] at hv ⊢
    constructor <;> linarith only [hv.1, hv.2, h4ηb, ht.1, ht.2]
  have hsE : X.kernelStart ≤ splittingStart t (η / 4) Rb := by
    have h := hEwin ⟨le_rfl, by
      have : 0 ≤ (η / 4)⁻¹ * Rb ^ 2 := by positivity
      simp only [splittingStart]; linarith only [this]⟩
    linarith only [h.1, ha3]
  have hsη : X.kernelStart ≤ splittingStart t η r := by
    have h := hsplitη ⟨le_rfl, (splitting_time_order (T := t) hη0 hη1 hr0).1.le⟩
    linarith only [h.1, ha3]
  -- the normalizers at `r`
  obtain ⟨B, hBn, -, -, hBdiag, hBnorm⟩ := hbr r ⟨le_rfl, by linarith only [hr10]⟩
  obtain ⟨Cm, hCn, hCs, -, -, -⟩ := hκbr r ⟨le_rfl, by linarith only [hr10]⟩
  refine ⟨B, hBn, ?_, hBdiag, hBnorm⟩
  intro i j
  -- unit scale
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (r ^ 2)⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hcr : c * r ^ 2 = 1 := by rw [hcdef]; exact inv_mul_cancel₀ hr2.ne'
  have hcinv : c⁻¹ = r ^ 2 := by rw [hcdef, inv_inv]
  have htcar : t ∈ X.domain.carrier :=
    X.domain.regular_subset (hJ ⟨by linarith only [ha3, ht.1], ht0⟩)
  have hκwin : t - r ^ 2 / κ ≥ -3 := by linarith only [hr2κ, ht.1]
  have hstartκ : X.kernelStart ≤ t - r ^ 2 / κ := by linarith only [hκwin, ha3]
  have hregκ : Icc (t - r ^ 2 / κ) t ⊆ X.domain.regular := fun v hv =>
    hJ ⟨hstartκ.trans hv.1, hv.2.trans ht0⟩
  obtain ⟨hS', hK', hg', hflow', hcar'⟩ := X.unitRescaling_contract hκ0 hr0 hc hcr htcar
    hstartκ (by rw [htime]; exact ht0) hregκ hgX
  rw [transformedSplittingGramError_eq_unit g X.kernel hc hcr ⟨hη0, hη1⟩ q z B
    (hzJ _ hsplitη).1 i j]
  -- the unit coordinates
  obtain ⟨hYs, hYh⟩ := unitRescaled_linearAction_smooth_heat g hc hcr ⟨hb, hb1⟩ hr0 z B
    (hzJ _ hsplitb).1 (hzJ _ hsplitb).2
  have hwκ := hCs.unitRescaled hc hr0 hcr ⟨hκ0, hκ1⟩ hr0
  rw [div_self hr0.ne'] at hwκ
  let : Invertible Cm := invertibleOfRightInverse Cm
    (averagedSplittingGram g X.kernel t κ r q z' * Cm.transpose)
    (by simpa only [Matrix.mul_assoc] using hCn.2.2)
  have hyw (i : Fin l) (s : ℝ) := gramStep_rescaled_prefix_relation c t B hBn.1 Cm z z'
    (fun j => rfl) i s
  -- old-slice energy of the last row
  obtain ⟨hen, -⟩ := hbranch η ⟨hη0, hη1'⟩ X htime δ hδ' ha hJ y hy t ht q r Rb hr0 hrRb hRb1
    hsE (fun r' hr' => hbr r' ⟨hr'.1, hr'.2.trans hRb1⟩) B hBn
  have henergy : ∀ s ∈ Icc (-(b⁻¹)) (-1),
      (∫ x, normGradSqFun ((parabolicSolution X.data.S t c hc htcar).base.metric s)
        (rescaledSplittingCoordinates c t (splittingLinearAction B z) (Fin.last l) s) x
        ∂conjugateKernelMeasure (parabolicSolution X.data.S t c hc htcar).base.metric
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) ≤ 10 * |s| ^ η := by
    intro s hs
    have hτ : t + s / c = t - (-s) * r ^ 2 := by rw [div_eq_mul_inv, hcinv]; ring
    have hs1 : t - Rb ^ 2 ≤ t + s / c := by
      rw [hτ, hRb2]
      have : -s ≤ b⁻¹ := by linarith only [hs.1]
      have h := mul_le_mul_of_nonneg_right this hr2.le
      rw [inv_mul_eq_div] at h
      linarith only [h]
    have hs2 : t + s / c ≤ t - r ^ 2 := by
      rw [hτ]; nlinarith only [hs.2, hr2]
    have hτwin : t + s / c ∈ Icc (-3 : ℝ) (-1) := hEwin ⟨by
      have : 0 ≤ (η / 4)⁻¹ * Rb ^ 2 - Rb ^ 2 := by
        have h4 : 1 ≤ (η / 4)⁻¹ := by
          rw [inv_div]; rw [le_div_iff₀ hη0]; linarith only [hη20]
        nlinarith only [h4, sq_nonneg Rb]
      simp only [splittingStart]; linarith only [this, hs1], by linarith only [hs2, hr2]⟩
    have hd : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
        (splittingLinearAction B z (Fin.last l) (t + s / c)) x := fun x =>
      gramStep_slice_mdifferentiable
        (splittingLinearAction_contMDiffOn z B (hzJ _ subset_rfl).1 (Fin.last l)) hτwin x
    have heq := gramStep_unit_slice_normGradSq g X.kernel hc t q (splittingLinearAction B z)
      (Fin.last l) s hd
    have hlt := hen (t + s / c) hs1 hs2 (Fin.last l)
    have hval : (t - (t + s / c)) / r ^ 2 = |s| := by
      rw [hτ, abs_of_nonpos (by linarith only [hs.2])]
      field_simp
      ring
    rw [hval] at hlt
    exact (heq.trans_lt hlt).le
  -- the normalized unit Gram
  have hnorm := unit_normalized_gram_of_normalizer hK hg hc hcr hr0 ⟨hη0, hη1⟩ hsη ht0 q z
    (hzJ _ hsplitη).1 B hBn
  have hdetB : 0 < B.det := by
    rw [Matrix.det_of_isLowerTriangular B hBn.1]
    exact Finset.prod_pos (fun i _ => hBn.2.1 i)
  have hηT : η⁻¹ ≤ Tlarge := by linarith only [hTη, hηinv]
  -- the band heat error at the outer radius
  have hpassR := hpass _ ⟨hRr, hR10⟩
  rw [splitStoppingDefectGen, hR2] at hpassR
  have hTr2' : 0 < Tlarge * r ^ 2 := by positivity
  have hinf := ciInf_le (Set.finite_range (fun l' : Fin (n - 2 + 1) =>
    ∫ v in (t - Tlarge * r ^ 2)..(t - Tlarge * r ^ 2 / 2), ∫ x,
      splitPrefixJacobianGen X y l' v x ∂conjugateKernelMeasure g X.kernel t q v)).bddBelow
    (⟨l + 1, by omega⟩ : Fin (n - 2 + 1))
  have hcost : splitStoppingCostGen X y t q (t - Tlarge * r ^ 2) (t - σ * (Tlarge * r ^ 2)) ≤
      σ / (Tlarge * r ^ 2) * ∫ v in (t - Tlarge * r ^ 2)..(t - Tlarge * r ^ 2 / 2), ∫ x,
        Jl v x ∂conjugateKernelMeasure g X.kernel t q v := by
    have h := mul_le_mul_of_nonneg_left hinf (by positivity : 0 ≤ σ / (Tlarge * r ^ 2))
    linarith only [h, hpassR]
  have h1 := hheat hdim hn X htime δ hδ' ha hJ y hy t ht q (t - Tlarge * r ^ 2)
    (t - η⁻¹ * r ^ 2) (t - η * r ^ 2) (t - σ * (Tlarge * r ^ 2))
    (by linarith only [hTr2, ht.1]) (by nlinarith only [hηT, hr2])
    (by nlinarith only [hηinv, hη20, hr2]) (by nlinarith only [hσT, hr2])
    (by linarith only [mul_pos hσ0 hTr2']) ⟨l + 1, by omega⟩
  have hdc : (t - η * r ^ 2) - (t - η⁻¹ * r ^ 2) = (η⁻¹ - η) * r ^ 2 := by ring
  rw [hdc] at h1
  have hband := h1.trans (mul_le_mul_of_nonneg_left hcost (by positivity))
  -- the Jacobian mass at the outer radius
  have hTrκ : 4 * η⁻¹ * (Tlarge * r ^ 2) ≤ 1 := by
    have h1 : Tlarge * r ^ 2 ≤ κ / 160 := by
      have h2 : 2 * Tlarge ≤ b⁻¹ := by
        have h := inv_anti₀ hb hbT; rwa [inv_inv] at h
      have h3 : Tlarge * b ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right h2 hb.le
        rw [inv_mul_cancel₀ hb.ne'] at this; linarith only [this]
      nlinarith only [h3, hr2b', hr2, hb, hT0]
    have h5 : η⁻¹ * (Tlarge * r ^ 2) ≤ κ⁻¹ * (κ / 160) :=
      mul_le_mul hηκ h1 (by positivity) (by positivity)
    rw [show κ⁻¹ * (κ / 160) = 1 / 160 by field_simp] at h5
    linarith only [h5]
  have hMwin : Icc (splittingStart t (η / 4) (Real.sqrt Tlarge * r)) t ⊆
      Icc (-3 : ℝ) (-1) := by
    intro v hv
    simp only [splittingStart, mem_Icc, hR2, inv_div] at hv ⊢
    have : 4 / η * (Tlarge * r ^ 2) ≤ 1 := by rw [div_eq_mul_inv]; exact hTrκ
    constructor <;> linarith only [hv.1, hv.2, this, ht.1, ht.2]
  have hsM : X.kernelStart ≤ splittingStart t (η / 4) (Real.sqrt Tlarge * r) := by
    have h := hMwin ⟨le_rfl, by
      have : 0 ≤ (η / 4)⁻¹ * (Real.sqrt Tlarge * r) ^ 2 := by positivity
      simp only [splittingStart]; linarith only [this]⟩
    linarith only [h.1, ha3]
  obtain ⟨-, hmass⟩ := hbranch η ⟨hη0, hη1'⟩ X htime δ hδ' ha hJ y hy t ht q r
    (Real.sqrt Tlarge * r) hr0 hRr (hR10.trans (by norm_num)) hsM
    (fun r' hr' => hbr r' ⟨hr'.1, hr'.2.trans (by linarith only [hR10])⟩) B hBn
  have hRr2 : (Real.sqrt Tlarge * r / r) ^ 2 = Tlarge := by
    rw [mul_div_assoc, div_self hr0.ne', mul_one, Real.sq_sqrt hT0.le]
  rw [hRr2, hR2] at hmass
  have hEband := (gramStep_heat_band X hl y hys ht q hη0 hη20 hT0 hηT hσ0 hr0 hTr2 hc hcdef
    B hdetB hband (by linarith only [hmass])).trans hσe
  exact hcore κ hκ0 hκ.2 η ⟨hη0, by linarith only [hη20]⟩ E E X.data.M 𝓘(ℝ, E) hdim
    (parabolicSolution X.data.S t c hc htcar) hS'
    (rescaledKernel (Module.finrank ℝ E) X.kernel c t) hK' hg' hflow' hcar' q
    (rescaledSplittingCoordinates c t (splittingLinearAction B z)) hYs hYh
    (rescaledSplittingCoordinates c t (splittingLinearAction Cm z'))
    (Matrix.of (fun i j : Fin l => B i.castSucc j.castSucc) * Cm⁻¹) hyw hwκ henergy hnorm
    hEband i j

/-- **The strict Gram improvement for `k = n - 2` coordinates over the step children.** -/
theorem splitStoppingGramImprovementGen_of_gramStepChildren {n : ℕ}
    (hheat : SplitPrefixBandHeatErrorStatementGen.{u} E n)
    (hbb : ∀ l, SplitPrefixBranchBoundsStatementGen.{u} E n l)
    (hcal : SplitPrefixCalibrationStatementGen.{u, uE}) :
    SplitStoppingGramImprovementStatementGen.{u} E n :=
  splitStoppingGramImprovementGen_of_step
    (fun l => splitPrefixGramStepGen_of_children hheat (hbb l) hcal)

end RicciFlow.Bamler.Structure
