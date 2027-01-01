/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenWindowShiStep
import RicciFlow.Bamler.Structure.ForwardWindowHamiltonProof

/-! # hLim general-`n` port, row 3: Hamilton's lemma on the closed forward window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147. Plan
`the project notes`, §2 rows 3 and 5. Add-only dimension-`n` sibling of
`ForwardWindowHamiltonProof.lean` (the n=4 file is unchanged).

* `forwardWindowHamiltonGen`: `ForwardWindowHamiltonStatementGen E n`, proved for every `n` from
  the generic `hamiltonChartMetric_closedWindow` (Hamilton, Amer. J. Math. 117 (1995),
  Lemma 2.4), with the same data as the n=4 proof and `ℝ⁴` replaced by `ℝⁿ`.
* `forwardWindowShiGen_of_initialGeometry`: row 3 over the initial-geometry binder
  `ChartsInitialGeometryStatementGen E n` (the seed of pseudolocality).
* `forwardWindowShiGen_four`: row 3 at `n = 4` with no binder (`forwardWindowShi`).
* `forwardFlatChartsGen_of_initialGeometry`: row 5 over the initial-geometry binder only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.HamiltonChart
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hamilton's coordinate lemma on the closed forward window, in dimension `n`, proved.**
See the module docstring. -/
theorem forwardWindowHamiltonGen (n : ℕ) : ForwardWindowHamiltonStatementGen.{u} E n := by
  intro hdim _ X T p U χ hreg hch hpast hcd K hK q
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set K' : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R0 with hK'def
  set V : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (R0 + 1) with hVdef
  set L : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (R0 + 1) with hLdef
  have hK'c : IsCompact K' := isCompact_closedBall _ _
  have hLc : IsCompact L := isCompact_closedBall _ _
  have hVo : IsOpen V := Metric.isOpen_ball
  have hK'V : K' ⊆ V := Metric.closedBall_subset_ball (by linarith)
  have hVL : V ⊆ L := Metric.ball_subset_closedBall
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  -- the flow on the open window
  have hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn ((X i).data.S.base.metric)
      (Ioo (T i + -1 / 8) (T i + 1 / 4)) := fun i =>
    isRicciFlowOn_of_isOpen_subset_regular (X i).data.isSolution isOpen_Ioo
      (Ioo_subset_Icc_self.trans ((Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)))
  -- smoothness of the charts
  have hsm : ∀ᶠ i in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞
      (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) V := by
    filter_upwards [hch.2.1 L hLc] with i hi
    have h : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞
        (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) (U i) :=
      (hch.2.2 i).1
    exact h.mono (hVL.trans hi)
  -- ellipticity at the initial time
  obtain ⟨k0, hk0⟩ := hpast L hLc 0 (1 / 2) (by norm_num)
  have hlowL : ∀ᶠ i in atTop, ∀ z ∈ L, ∀ v : EuclideanSpace ℝ (Fin n),
      1 / 2 * ‖v‖ ^ 2 ≤ chartMetricTensorFamily ((X i).data.S.base.metric) (T i)
        (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm)
          (-1 / 16, z) v v := by
    filter_upwards [eventually_ge_atTop k0] with i hik z hz
    refine le_bilin_of_unit _ fun w hw => ?_
    have hmem : ((-1 / 16, z, w, w) : ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
        Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ
          Metric.closedBall 0 1)) :=
      ⟨⟨by norm_num, le_rfl⟩, hz, by simp [hw], by simp [hw]⟩
    have h0 := hk0 i hik 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have h4 := (abs_le.mp h0).1
    have hR : rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (-1 / 16, z, w, w) =
        chartMetricTensorFamily ((X i).data.S.base.metric) (T i)
          (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm)
            (-1 / 16, z) w w := rfl
    have hI : inner ℝ w w = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hw]
      norm_num
    rw [hR, hI] at h4
    linarith
  have hinj : ∀ᶠ i in atTop, ∀ y ∈ V, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E)
      (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) y) := by
    filter_upwards [hlowL] with i hi y hy
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := hi y (hVL hy) v
    have h2 : chartMetricTensorFamily ((X i).data.S.base.metric) (T i)
        (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) (-1 / 16, y) v v =
        ((X i).data.S.base.metric (T i + -1 / 16)).inner
          ((χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) y)
          (mfderiv (𝓡 n) 𝓘(ℝ, E)
            (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) y v)
          (mfderiv (𝓡 n) 𝓘(ℝ, E)
            (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) y v) := rfl
    rw [h2, hv] at h1
    simp only [map_zero] at h1
    by_contra hv0
    have : 0 < 1 / 2 * ‖v‖ ^ 2 := mul_pos (by norm_num) (pow_pos (norm_pos_iff.2 hv0) 2)
    exact (not_le.2 this) h1
  -- spatial bounds at the initial time
  have hinner : ContDiff ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => inner ℝ y.2.2.1 y.2.2.2) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hbase : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K',
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily ((X i).data.S.base.metric) (T i)
        (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) (-1 / 16, z'))
          z‖ ≤ C := by
    intro k
    have hB4 : IsCompact (Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ (K' ×ˢ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
      isCompact_Icc.prod (hK'c.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    obtain ⟨Ci, hCi⟩ := hB4.exists_bound_of_continuousOn
      ((hinner.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn)
    obtain ⟨k1, hk1⟩ := hpast K' hK'c k 1 one_pos
    refine ⟨1 + max Ci 0, ?_⟩
    filter_upwards [eventually_ge_atTop k1, hsm] with i hik hsmi z hz
    have hSo : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (V ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n))))) := isOpen_Ioo.prod (hVo.prod isOpen_univ)
    have hrow : ContDiffOn ℝ ∞ (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))))
        (Ioo (-1 : ℝ) 1 ×ˢ (V ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n))))) := fun y hy =>
      ((X i).rowMetricCoord_contDiffAt_hlimGen (hreg1 i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) hy.1
        ((hsmi y.2.1 hy.2.1).contMDiffAt (hVo.mem_nhds hy.2.1))).contDiffWithinAt
    have hG : ContDiffOn ℝ ∞ (chartMetricTensorFamily ((X i).data.S.base.metric) (T i)
        (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm))
        (Ioo (-1 / 8 : ℝ) (1 / 4) ×ˢ V) :=
      chartMetricTensorFamily_contDiffOn_window (hflow i) hVo hsmi
    have hzW : ((-1 / 16 : ℝ), z) ∈ Ioo (-1 / 8 : ℝ) (1 / 4) ×ˢ V :=
      ⟨⟨by norm_num, by norm_num⟩, hK'V hz⟩
    have hH : ContDiffAt ℝ ∞ (fun z' => chartMetricTensorFamily ((X i).data.S.base.metric)
        (T i) (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm)
          (-1 / 16, z')) z :=
      contDiffAt_space (q := ((-1 / 16 : ℝ), z))
        (hG.contDiffAt ((isOpen_Ioo.prod hVo).mem_nhds hzW))
    refine norm_iteratedFDeriv_bilin_le hH k (by positivity) fun v w hv hw => ?_
    let L4 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n))).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    set c : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) := ((-1 / 16 : ℝ), 0, v, w) with hc
    have hLy : ∀ y, L4 y + c = ((-1 / 16 : ℝ), y, v, w) := fun y => by
      simp [L4, hc]
    have hfun : (fun y => chartMetricTensorFamily ((X i).data.S.base.metric) (T i)
        (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) (-1 / 16, y) v w) =
        fun y => rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (L4 y + c) := by
      funext y
      rw [hLy y]
      rfl
    have hmemS : L4 z + c ∈ Ioo (-1 : ℝ) 1 ×ˢ (V ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)))) := by
      rw [hLy z]
      exact ⟨⟨by norm_num, by norm_num⟩, hK'V hz, mem_univ _⟩
    have h1 := norm_iteratedFDeriv_comp_add_clm_le hSo hrow L4 c hmemS k
    have hL4 : ‖L4‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
        (ContinuousLinearMap.norm_inr_le_one ℝ _ _) (ContinuousLinearMap.norm_inl_le_one ℝ _ _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hLk : ‖L4‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hL4
    rw [hfun]
    refine h1.trans ((mul_le_of_le_one_right (norm_nonneg _) hLk).trans ?_)
    rw [hLy z]
    have hx : (((-1 / 16 : ℝ), z, v, w) : ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
        Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ (K' ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      ⟨⟨by norm_num, le_rfl⟩, hz, mem_closedBall_zero_iff.2 hv.le,
        mem_closedBall_zero_iff.2 hw.le⟩
    have h2 := hk1 i hik k le_rfl _ hx
    simp only [mapDerivNorm] at h2
    have hRx : ContDiffAt ℝ ∞ (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))) ((-1 / 16 : ℝ), z, v, w) :=
      hrow.contDiffAt (hSo.mem_nhds ⟨⟨by norm_num, by norm_num⟩, hK'V hz, mem_univ _⟩)
    have hIx := hinner.contDiffAt (x := (((-1 / 16 : ℝ), z, v, w) : ℝ ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    have hsplit : rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) =
        (fun y => rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) y - inner ℝ y.2.2.1 y.2.2.2) +
        fun y => inner ℝ y.2.2.1 y.2.2.2 := by
      funext y
      simp
    rw [hsplit, iteratedFDeriv_add_apply ((hRx.sub hIx).of_le (natCast_le_infty k))
      (hIx.of_le (natCast_le_infty k))]
    exact (norm_add_le _ _).trans (add_le_add h2 ((hCi _ hx).trans (le_max_left _ _)))
  -- the curvature input
  have hcd' : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K', ∀ σ ∈ Icc (-1 / 16 : ℝ) (1 / 8),
      curvDerivNorm m ((X i).data.S.base.metric (T i + σ))
        ((χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) z) ≤ C := by
    intro m
    obtain ⟨C, hC⟩ := hcd K' hK'c m
    refine ⟨C, hC.mono fun i hi z hz σ hσ => ?_⟩
    have h := hi z hz σ hσ
    rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq] at h
    exact h
  obtain ⟨C, hC⟩ := hamiltonChartMetric_closedWindow (E := E) (M := fun i => (X i).data.M)
    (fun i => (X i).data.S.base.metric) T
    (fun i => χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm)
    (U := V) (K := K') (a := -1 / 16) (b := 1 / 8) (a' := -1 / 8) (b' := 1 / 4)
    hdim.symm (by norm_num) (by norm_num) hVo hK'c hK'V (Eventually.of_forall hflow) hsm hinj
    ⟨1 / 2, by norm_num, hlowL.mono fun i hi z hz => hi z (hK'V.trans hVL hz)⟩ hbase hcd' q
  exact ⟨C, hC.mono fun i hi v hv => hi v ⟨hv.1, hR0 hv.2.1, hv.2.2⟩⟩

/-! ## Row 3 and row 5 in dimension `n` -/

/-- **`ForwardWindowShiStatementGen` over the initial-geometry binder**: the Shi step and
Hamilton's closed-window coordinate lemma in dimension `n`. -/
theorem forwardWindowShiGen_of_initialGeometry {n : ℕ}
    (hIG : ChartsInitialGeometryStatementGen.{u} E n) : ForwardWindowShiStatementGen.{u} E n :=
  forwardWindowShiGen_of_hamilton hIG (forwardWindowHamiltonGen n)

/-- **`ForwardWindowShiStatementGen E 4`, with no binder**: the n=4 proof `forwardWindowShi`
through the bridge `forwardWindowShiStatementGen_four`. -/
theorem forwardWindowShiGen_four : ForwardWindowShiStatementGen.{u} E 4 :=
  forwardWindowShiStatementGen_four.2 forwardWindowShi

/-- **Row 5 over the initial-geometry binder only**: `forwardFlatChartsGen_of_children` with
the Shi binder discharged by `forwardWindowShiGen_of_initialGeometry`. -/
theorem forwardFlatChartsGen_of_initialGeometry {n : ℕ}
    (hIG : ChartsInitialGeometryStatementGen.{u} E n) : ForwardFlatChartsStatementGen.{u} E n :=
  forwardFlatChartsGen_of_children (forwardWindowShiGen_of_initialGeometry hIG) hIG

end RicciFlow.Bamler.Structure
