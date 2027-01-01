/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowInitialGeometrySplit
import RicciFlow.Bamler.Structure.HLimGenControlledChart
import RicciFlow.Bamler.Structure.WeakBckwdsDevSectorOpenProof
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Frame

/-! # Child IG1a: controlled charts at the convergence slice, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294 (pseudolocality near the final time).

`weakBckwdsDevFinalWindowSliceChart` proves the frozen
`WeakBckwdsDevFinalWindowSliceChartStatement`
(`WeakBckwdsDevFinalWindowInitialGeometrySplit.lean`) with no children. The flatness of the
cone is not used: only the smooth static limit metric, `metric_converges` at order `0` and at
the slice `tᵢ` itself (`σ = 0`), `exhausts`, `chart_smooth` and `chart_embedding`.

* `SplitStaticLimitGen.exists_nhds_sliceControlledChart` (local step). About `z₀` take the
  limit chart `c`, and `A = dc_{z₀} ∘ F`, `F` an orthonormal frame of `g∞` at `z₀`
  (`normalFrame`), so the limit coefficients of `c⁻¹` at `c z₀` read through `A` are `δ_ab`.
  On a small ball `B̄(c z₀, s)` they stay within `κ` (continuity), the row coefficients are
  within `κ` of them (`metric_converges`, order `0`, unit vectors and homogeneity), and
  `φ_w(x) = chartᵢ(c⁻¹(c w + A x))` is injective (`chart_embedding`). Then
  `exists_controlledChart_of_coeffGen` gives the chart, with `κ = η / (2 n λ²)`, `λ = ‖A‖ + 1`.
* The parent: the sector is open (`weakBckwdsDevSectorOpen`), so an open `W ⊇ closure V` has
  compact closure in it; `V'` is the component of `x₀` in `W` (open, preconnected,
  `closure V ⊆ V'`); finitely many local neighbourhoods cover `closure V`.
* `weakBckwdsDevFinalWindowControlledChart_of_drift`: child IG1 over IG1b alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bilinear comparison through a scaled pair of unit vectors: if `β₁` is `κ`-close to `β₂` on
`(u, v)` and `‖β₂ - β₃‖ ≤ κ`, then on `(λ u, λ v)` `β₁` is `2 λ² κ`-close to `β₃`. -/
theorem weakBckwdsDevSliceChart_bilin_smul_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {β₁ β₂ β₃ : V →L[ℝ] V →L[ℝ] ℝ} {u v : V} (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) {κ lam : ℝ} (h12 : |β₁ u v - β₂ u v| ≤ κ) (h23 : ‖β₂ - β₃‖ ≤ κ) :
    |β₁ (lam • u) (lam • v) - β₃ (lam • u) (lam • v)| ≤ lam ^ 2 * (2 * κ) := by
  have e : ∀ β : V →L[ℝ] V →L[ℝ] ℝ, β (lam • u) (lam • v) = lam ^ 2 * β u v := by
    intro β
    have h1 : β (lam • u) (lam • v) = lam • (β u (lam • v)) :=
      (congrArg (fun f : V →L[ℝ] ℝ => f (lam • v)) (map_smul β lam u)).trans rfl
    rw [h1, map_smul (β u) lam v, smul_eq_mul, smul_eq_mul]
    ring
  have h3 : |β₂ u v - β₃ u v| ≤ κ := by
    have h := (β₂ - β₃).le_opNorm₂ u v
    have e2 : (β₂ - β₃) u v = β₂ u v - β₃ u v := rfl
    rw [e2, Real.norm_eq_abs] at h
    have huv : ‖u‖ * ‖v‖ ≤ 1 := by nlinarith [norm_nonneg u, norm_nonneg v]
    have hN := norm_nonneg (β₂ - β₃)
    nlinarith [mul_nonneg hN (sub_nonneg.2 huv)]
  rw [e, e, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg lam)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg lam)
  calc |β₁ u v - β₃ u v| ≤ |β₁ u v - β₂ u v| + |β₂ u v - β₃ u v| := abs_sub_le _ _ _
    _ ≤ 2 * κ := by linarith

/-- **Controlled charts at the slice about one limit point.** For a static split limit `L`,
an open `W ∋ z₀` and `0 < η < 1`, there are a neighbourhood `O` of `z₀` and `ρ > 0` such that
eventually, for every `w ∈ O` and `r ∈ (0, ρ]`, `chartᵢ w` is `Φ 0` for an `η`-controlled chart
`Φ` of `B(0, 3r)` for the slice metric `gᵢ(tᵢ)`, with image in `chartᵢ(W)`. -/
theorem SplitStaticLimitGen.exists_nhds_sliceControlledChart {n k : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 0 < n)
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t) {W : Set L.Limit} (hW : IsOpen W)
    {z₀ : L.Limit} (hz₀ : z₀ ∈ W) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ O : Set L.Limit, IsOpen O ∧ z₀ ∈ O ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ w ∈ O,
      ∀ r ∈ Ioc (0 : ℝ) ρ,
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence i)).data.M) ∞,
        Φ.source = Metric.ball 0 (3 * r) ∧
        Φ 0 = (L.chart i w : ModelChanged E (X (L.subsequence i)).data.M) ∧
        (∀ z ∈ Φ.source, ∃ w' ∈ W,
          Φ z = (L.chart i w' : ModelChanged E (X (L.subsequence i)).data.M)) ∧
        ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
            (modelChangedMetric ((X (L.subsequence i)).data.S.base.metric
              (t (L.subsequence i)))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
          (modelChangedMetric ((X (L.subsequence i)).data.S.base.metric
              (t (L.subsequence i)))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2 := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) z₀ with hcdef
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := chart_mem_atlas _ z₀
  have hzs : z₀ ∈ c.source := mem_chart_source _ z₀
  have hzt : c z₀ ∈ c.target := c.map_source hzs
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  -- the normalising map `A = dc ∘ (orthonormal frame at z₀)`
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v, mfderiv (𝓡 n) (𝓡 n) c.symm (c z₀) (A v) =
        DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.normalFrame L.metric
          (c.symm (c z₀)) v := by
    refine ⟨(mfderiv (𝓡 n) (𝓡 n) c z₀).comp
      (DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.normalFrame L.metric
        (c.symm (c z₀))).toContinuousLinearMap, fun v => ?_⟩
    have h := congrArg (fun T => T
      (DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.normalFrame L.metric
        (c.symm (c z₀)) v)) (hmd.symm_comp_deriv hzs)
    exact h
  have hAin : ∀ u v, pullbackMetricCoefficients L.metric c.symm (c z₀) (A u) (A v) =
      inner ℝ u v := by
    intro u v
    change L.metric.inner (c.symm (c z₀)) (mfderiv (𝓡 n) (𝓡 n) c.symm (c z₀) (A u))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c z₀) (A v)) = _
    rw [hA, hA]
    exact DifferentialGeometry.Geometry.Riemannian.NormalCoordinates.normalFrame_inner
      L.metric (c.symm (c z₀)) u v
  have hAinj : Function.Injective A := by
    intro x x' hxx
    have h0 : A (x - x') = 0 := by rw [map_sub, hxx, sub_self]
    have h1 := hAin (x - x') (x - x')
    rw [h0] at h1
    simp only [map_zero] at h1
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h1.symm)
  have hP : ContinuousAt (pullbackMetricCoefficients L.metric c.symm) (c z₀) :=
    (contDiffOn_pullback_metric_coefficients _ c.open_target hcs).continuousOn.continuousAt
      (c.open_target.mem_nhds hzt)
  -- the constants
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = ‖A‖ + 1 := ⟨_, rfl⟩
  have hAlam : ‖A‖ ≤ lam := by rw [hlamdef]; linarith
  have hlam : 0 < lam := by rw [hlamdef]; positivity
  have hlam2 : 0 < 2 * lam ^ 2 := mul_pos two_pos (pow_pos hlam 2)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = η / n / (2 * lam ^ 2) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact div_pos (div_pos hη hn') hlam2
  have hκlam : lam ^ 2 * (2 * κ) = η / n := by
    rw [show lam ^ 2 * (2 * κ) = 2 * lam ^ 2 * κ by ring, hκdef]
    exact mul_div_cancel₀ (η / n) hlam2.ne'
  -- the radii
  obtain ⟨δ₁, hδ₁, hδ₁P⟩ := Metric.continuousAt_iff.mp hP κ hκ
  obtain ⟨δ₀, hδ₀, hδ₀T⟩ := Metric.isOpen_iff.mp c.open_target _ hzt
  have hWn : c.symm ⁻¹' W ∈ 𝓝 (c z₀) :=
    (c.continuousAt_symm hzt).preimage_mem_nhds (by rw [c.left_inv hzs]; exact hW.mem_nhds hz₀)
  obtain ⟨δ₂, hδ₂, hδ₂W⟩ := Metric.mem_nhds_iff.mp hWn
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min δ₀ (min δ₁ δ₂) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < min δ₀ (min δ₁ δ₂) := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hm1 : min δ₀ (min δ₁ δ₂) ≤ δ₀ := min_le_left _ _
  have hm2 : min δ₀ (min δ₁ δ₂) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min δ₀ (min δ₁ δ₂) ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hs : 0 < s := by rw [hsdef]; linarith
  have hs0 : s < δ₀ := by rw [hsdef]; linarith
  have hs1 : s < δ₁ := by rw [hsdef]; linarith
  have hs2 : s < δ₂ := by rw [hsdef]; linarith
  have hKT : Metric.closedBall (c z₀) s ⊆ c.target := fun y hy =>
    hδ₀T (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) hs0))
  -- the convergence of the slice metrics on `B̄(c z₀, s)`
  obtain ⟨ηc, hηc, hconv⟩ := L.metric_converges c hc _ hKT (isCompact_closedBall _ _)
  obtain ⟨k0, hk0⟩ := hconv 0 κ hκ
  have hK2 : IsCompact (c.symm '' Metric.closedBall (c z₀) s) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hcs.continuousOn.mono hKT)
  -- unit vectors along `A`
  have hδ : ∀ a b : Fin n, inner ℝ (EuclideanSpace.single a (1 : ℝ))
      (EuclideanSpace.single b (1 : ℝ)) = if a = b then (1 : ℝ) else 0 := by
    intro a b
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases hab : a = b <;> simp [hab]
  have hunit : ∀ a : Fin n, ‖lam⁻¹ • A (EuclideanSpace.single a (1 : ℝ))‖ ≤ 1 := by
    intro a
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_le_iff₀ hlam, mul_one]
    calc ‖A (EuclideanSpace.single a (1 : ℝ))‖
        ≤ ‖A‖ * ‖EuclideanSpace.single a (1 : ℝ)‖ := A.le_opNorm _
      _ = ‖A‖ := by simp
      _ ≤ lam := hAlam
  have hsm : ∀ a : Fin n, lam • (lam⁻¹ • A (EuclideanSpace.single a (1 : ℝ))) =
      A (EuclideanSpace.single a (1 : ℝ)) := fun a => by
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c z₀) (s / 2),
    c.isOpen_inter_preimage Metric.isOpen_ball, ⟨hzs, Metric.mem_ball_self (half_pos hs)⟩,
    s / (6 * lam), div_pos hs (mul_pos (by norm_num) hlam), ?_⟩
  filter_upwards [L.exhausts _ hK2, eventually_ge_atTop k0] with i hiD hik w hw r hr
  let _ : MeasurableSpace L.Limit := borel L.Limit
  let _ : MeasurableSpace (X (L.subsequence i)).data.M := borel _
  have hchinj : InjOn (L.chart i) (L.domain i) := fun a ha b hb hab =>
    congrArg Subtype.val ((L.chart_embedding i).injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  have hr3 : 3 * r * lam ≤ s / 2 := by
    have := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) hlam)).mp hr.2
    linarith
  have hcw : dist (c w) (c z₀) < s / 2 := hw.2
  have hyb : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r),
      dist (c w + A x) (c z₀) < s := by
    intro x hx
    have hx' : ‖x‖ ≤ 3 * r := mem_closedBall_zero_iff.mp hx
    have h1 : ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
    have h2 : ‖A‖ * ‖x‖ ≤ lam * (3 * r) := mul_le_mul hAlam hx' (norm_nonneg _) hlam.le
    have h3 : dist (c w + A x) (c z₀) ≤ dist (c w + A x) (c w) + dist (c w) (c z₀) :=
      dist_triangle _ _ _
    have h4 : dist (c w + A x) (c w) = ‖A x‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  have hFs : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart i ∘ c.symm) (Metric.ball (c z₀) s) :=
    (L.chart_smooth i).comp (hcs.mono (Metric.ball_subset_closedBall.trans hKT))
      fun y hy => hiD ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
  have hVo : IsOpen ((fun x : EuclideanSpace ℝ (Fin n) => c w + A x) ⁻¹'
      Metric.ball (c z₀) s) :=
    Metric.isOpen_ball.preimage (continuous_const.add A.continuous)
  have hφs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞
      ((L.chart i ∘ c.symm) ∘ fun x => c w + A x)
      ((fun x : EuclideanSpace ℝ (Fin n) => c w + A x) ⁻¹' Metric.ball (c z₀) s) :=
    hFs.comp (contDiff_const.add A.contDiff).contMDiff.contMDiffOn fun x hx => hx
  have hinj : InjOn ((L.chart i ∘ c.symm) ∘ fun x => c w + A x)
      ((fun x : EuclideanSpace ℝ (Fin n) => c w + A x) ⁻¹' Metric.ball (c z₀) s) := by
    intro x hx x' hx' hxx
    have hxb : c w + A x ∈ Metric.ball (c z₀) s := hx
    have hxb' : c w + A x' ∈ Metric.ball (c z₀) s := hx'
    have hxT : c w + A x ∈ c.target := hKT (Metric.ball_subset_closedBall hxb)
    have hxT' : c w + A x' ∈ c.target := hKT (Metric.ball_subset_closedBall hxb')
    have h1 : c.symm (c w + A x) = c.symm (c w + A x') :=
      hchinj (hiD ⟨_, Metric.ball_subset_closedBall hxb, rfl⟩)
        (hiD ⟨_, Metric.ball_subset_closedBall hxb', rfl⟩) hxx
    have h2 := congrArg c h1
    rw [c.right_inv hxT, c.right_inv hxT'] at h2
    exact hAinj (add_left_cancel h2)
  have hxV : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r) ⊆
      (fun x : EuclideanSpace ℝ (Fin n) => c w + A x) ⁻¹' Metric.ball (c z₀) s :=
    fun x hx => show c w + A x ∈ Metric.ball (c z₀) s from Metric.mem_ball.mpr (hyb x hx)
  let ι := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)
  obtain ⟨Φ, hsrc, h0, himg, hmet⟩ := exists_controlledChart_of_coeffGen hn
    ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i)))
    ((L.chart i ∘ c.symm) ∘ fun x => c w + A x) hVo hφs hinj
    ι.toLinearIsometry.toContinuousLinearMap (fun v => ι.norm_map v) hη hη1 0 hxV (by
      intro x hx a b
      have hy := hyb x hx
      have hyK : c w + A x ∈ Metric.closedBall (c z₀) s := Metric.mem_closedBall.2 hy.le
      have hFd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c w + A x) :=
        (hFs.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hy))).mdifferentiableAt
          (by simp)
      have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E)
          ((L.chart i ∘ c.symm) ∘ fun x => c w + A x) x =
          (mfderiv (𝓡 n) 𝓘(ℝ, E) (L.chart i ∘ c.symm) (c w + A x)).comp A :=
        (hFd.hasMFDerivAt.comp x (A.hasFDerivAt.const_add (c w)).hasMFDerivAt).mfderiv
      rw [hmf]
      have hmem : ((0, c w + A x, lam⁻¹ • A (EuclideanSpace.single a (1 : ℝ)),
          lam⁻¹ • A (EuclideanSpace.single b (1 : ℝ))) : ℝ × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
          Icc (-ηc) ηc ×ˢ (Metric.closedBall (c z₀) s ×ˢ
            (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
        ⟨⟨by linarith, hηc.le⟩, hyK, mem_closedBall_zero_iff.2 (hunit a),
          mem_closedBall_zero_iff.2 (hunit b)⟩
      have h12 := hk0 i hik 0 le_rfl _ hmem
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h12
      have hRw : rowMetricCoord (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
          (L.chart i) c (0, c w + A x, lam⁻¹ • A (EuclideanSpace.single a (1 : ℝ)),
            lam⁻¹ • A (EuclideanSpace.single b (1 : ℝ))) =
          pullbackMetricCoefficients
            ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i) + 0))
            (L.chart i ∘ c.symm) (c w + A x) (lam⁻¹ • A (EuclideanSpace.single a (1 : ℝ)))
            (lam⁻¹ • A (EuclideanSpace.single b (1 : ℝ))) := rfl
      have hLw : limitMetricCoord L.metric c (0, c w + A x,
          lam⁻¹ • A (EuclideanSpace.single a (1 : ℝ)),
            lam⁻¹ • A (EuclideanSpace.single b (1 : ℝ))) =
          pullbackMetricCoefficients L.metric c.symm (c w + A x)
            (lam⁻¹ • A (EuclideanSpace.single a (1 : ℝ)))
            (lam⁻¹ • A (EuclideanSpace.single b (1 : ℝ))) := rfl
      rw [hRw, hLw, add_zero] at h12
      have h23 : ‖pullbackMetricCoefficients L.metric c.symm (c w + A x) -
          pullbackMetricCoefficients L.metric c.symm (c z₀)‖ ≤ κ := by
        rw [← dist_eq_norm]
        exact (hδ₁P (lt_trans hy hs1)).le
      have hfin := weakBckwdsDevSliceChart_bilin_smul_le (lam := lam) (hunit a) (hunit b) h12 h23
      rw [hsm a, hsm b, hAin, hδ a b, hκlam] at hfin
      exact hfin)
  refine ⟨Φ, hsrc, ?_, fun z hz => ?_, hmet⟩
  · rw [h0]
    change (L.chart i (c.symm (c w + A 0)) : ModelChanged E (X (L.subsequence i)).data.M) = _
    rw [map_zero, add_zero, c.left_inv hw.1]
  · obtain ⟨w0, hw0, hΦ⟩ := himg z hz
    exact ⟨c.symm (c w + A w0), hδ₂W (Metric.mem_ball.2 (lt_trans (hyb w0 hw0) hs2)), hΦ⟩

/-- **Child IG1a, proved** (`WeakBckwdsDevFinalWindowSliceChartStatement`; see the module
docstring). -/
theorem weakBckwdsDevFinalWindowSliceChart :
    WeakBckwdsDevFinalWindowSliceChartStatement.{u} E := by
  intro n hdim h2n _ X _ _ y _ _ _ t _ L _ _ _ ξ hξ θ₀ x₀ _ _ _ _ _ V _ hVc hx₀ hcl hsub
    η hη hη1
  have hn : 0 < n := by omega
  have : LocallyCompactSpace L.Limit :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) L.Limit
  have : LocallyConnectedSpace L.Limit :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) L.Limit
  obtain ⟨W, hWo, hVW, hWS, hWc⟩ := exists_open_between_and_isCompact_closure hcl
    (weakBckwdsDevSectorOpen n h2n X y t L θ₀) hsub
  have hx₀W : x₀ ∈ W := hVW (subset_closure hx₀)
  have hV'o : IsOpen (connectedComponentIn W x₀) := hWo.connectedComponentIn
  have hV'W : closure (connectedComponentIn W x₀) ⊆ closure W :=
    closure_mono (connectedComponentIn_subset W x₀)
  have hclV : closure V ⊆ connectedComponentIn W x₀ :=
    hVc.closure.subset_connectedComponentIn (subset_closure hx₀) hVW
  choose O hOo hwO ρ hρ hρev using fun w : closure V =>
    L.toSplitStaticLimitGen.exists_nhds_sliceControlledChart hdim hn hV'o (hclV w.2) hη hη1
  obtain ⟨T, hT⟩ := hcl.elim_finite_subcover (fun w : closure V => O w) (fun w => hOo w)
    (fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, hwO ⟨w, hw⟩⟩)
  set ρ₀ : ℝ := (1 + ∑ i ∈ T, (ρ i)⁻¹)⁻¹ with hρ₀
  have hsum0 : 0 ≤ ∑ i ∈ T, (ρ i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hρ i)).le
  have hρ₀pos : 0 < ρ₀ := inv_pos.2 (by linarith)
  have hρ₀le : ∀ i ∈ T, ρ₀ ≤ ρ i := by
    intro i hi
    rw [hρ₀]
    refine (inv_le_comm₀ (by linarith) (hρ i)).2 ?_
    have := Finset.single_le_sum (f := fun j : closure V => (ρ j)⁻¹)
      (fun j _ => (inv_pos.2 (hρ j)).le) hi
    linarith
  refine ⟨ρ₀, hρ₀pos, connectedComponentIn W x₀, hV'o, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn hx₀W, hWc.of_isClosed_subset isClosed_closure hV'W,
    hV'W.trans hWS, fun r hr => ?_⟩
  have hall := (eventually_all_finset T).2 fun k (_ : k ∈ T) => hρev k
  filter_upwards [hξ.tendsto_atTop.eventually hall] with j hj w hw
  obtain ⟨k, hkT, hwk⟩ := mem_iUnion₂.1 (hT hw)
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hj k hkT w hwk r ⟨hr.1, hr.2.trans (hρ₀le k hkT)⟩
  refine ⟨Φ, h1, h2, fun z hz => ?_, h4⟩
  obtain ⟨w', hw', e⟩ := h3 z hz
  exact ⟨w', subset_closure hw', e⟩

/-- **Child IG1 over IG1b alone** (IG1a is proved). -/
theorem weakBckwdsDevFinalWindowControlledChart_of_drift
    (hB : RicciFlowPointwiseMetricDriftStatement.{u} E) :
    WeakBckwdsDevFinalWindowControlledChartStatement.{u} E :=
  weakBckwdsDevFinalWindowControlledChart_of_children weakBckwdsDevFinalWindowSliceChart hB

end RicciFlow.Bamler.Structure
