/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsGenSplit
import RicciFlow.Bamler.Structure.HLimGenForwardWindowCompactness
import RicciFlow.Bamler.Structure.PastWindowOfSliceProof

/-! # From the slice to the past window, in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`; Hamilton,
Amer. J. Math. 117 (1995), Lemma 2.4. This file proves `PastWindowOfSliceStatementGen E n`
(child 3 of `CentredPastFlatChartsGenSplit.lean`, job J47) for every `n`, with no further
input: `pastWindowOfSliceGen`.

It is the proof of `pastWindowOfSlice` (`PastWindowOfSliceProof.lean`) with `Fin 4` replaced by
`Fin n` and `finrank E = 4` by `finrank E = n`:

* `pastWindowGen_derivBound` (Hamilton's coordinate lemma): `hamiltonChartMetric_closedWindow`
  is already stated for maps from `ℝ^d` with `d = finrank E`;
* `pastWindowGen_C0`: the Ricci-term constant `8 = 2 · 4` becomes `2 · finrank E`
  (`rowMetricCoord_refl_hasDerivAt_bound_gen`), and the tolerance `η` is scaled by it;
* `pastWindowOfSliceGen`: convex interpolation, as at `n = 4`, with the smoothness of the
  coefficients from `ClosedUnitRicciSource.rowMetricCoord_contDiffAt_hlimGen`.

The charts need not be injective; only the injectivity of their differentials, which follows
from the slice convergence, is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.HamiltonChart RicciFlow.Analysis.Heat.ParabolicInterior
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The coordinate expression through the identity chart of `ℝⁿ` is the chart metric family
(dimension-`n` form of `rowMetricCoord_refl_eq_chartMetricFamily`). -/
theorem rowMetricCoord_refl_eq_chartMetricFamily_gen {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (t : ℝ) (φ : EuclideanSpace ℝ (Fin n) → M) :
    rowMetricCoord g t φ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) =
      chartMetricFamily g t φ := rfl

section PastWindow
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {T : ℕ → ℝ}
  {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}

/-- **Hamilton's coordinate lemma on the past window, in dimension `n`.** Under the hypotheses
of `PastWindowOfSliceStatementGen`, every derivative of the coordinate coefficients is
eventually bounded on `[-1/8, -1/16] × K × B̄ × B̄`. -/
theorem pastWindowGen_derivBound (hdim : Module.finrank ℝ E = n)
    (hreg : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular)
    (hχ : ∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (χ i))
    (hslice : FlatSliceConvergesGen X n (fun i => T i - 1 / 8) χ)
    (hcurv : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ x ∈ K, ∀ s ∈ Icc (T i - 1 / 8) (T i - 1 / 16),
        curvDerivNorm m ((X i).data.S.base.metric s) (χ i x) ≤ ε)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (q : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ v ∈ Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ
        (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)),
      ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))) v‖ ≤ C := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set K' : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R0 with hK'def
  set V : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (R0 + 1) with hVdef
  set L : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (R0 + 1) with hLdef
  have hK'c : IsCompact K' := isCompact_closedBall _ _
  have hLc : IsCompact L := isCompact_closedBall _ _
  have hVo : IsOpen V := isOpen_ball
  have hK'V : K' ⊆ V := closedBall_subset_ball (by linarith)
  have hVL : V ⊆ L := ball_subset_closedBall
  -- the flow on the open window
  have hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn ((X i).data.S.base.metric)
      (Ioo (T i + -1 / 4) (T i + 1 / 4)) := fun i =>
    isRicciFlowOn_of_isOpen_subset_regular (X i).data.isSolution isOpen_Ioo
      (Ioo_subset_Icc_self.trans ((Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)))
  have hsm : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (χ i) V := fun i => (hχ i).contMDiffOn
  -- the coefficients at the initial time are the slice coefficients
  have hG : ∀ i (z v w : EuclideanSpace ℝ (Fin n)),
      chartMetricTensorFamily ((X i).data.S.base.metric) (T i) (χ i) (-1 / 8, z) v w =
        ((X i).data.S.base.metric (T i - 1 / 8)).inner (χ i z)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) z v) (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) z w) := by
    intro i z v w
    rw [show T i - 1 / 8 = T i + -1 / 8 by ring]
    rfl
  -- ellipticity at the initial time
  have hlowL : ∀ᶠ i in atTop, ∀ z ∈ L, ∀ v : EuclideanSpace ℝ (Fin n),
      1 / 2 * ‖v‖ ^ 2 ≤ chartMetricTensorFamily ((X i).data.S.base.metric) (T i) (χ i)
        (-1 / 8, z) v v := by
    filter_upwards [hslice L hLc 0 (1 / 2) (by norm_num)] with i hi z hz
    refine le_bilin_of_unit _ fun w hw => ?_
    have h0 := hi z hz w w hw.le hw.le
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have h4 := (abs_le.mp h0).1
    have hI : inner ℝ w w = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hw]
      norm_num
    rw [hI] at h4
    rw [hG]
    linarith
  have hinj : ∀ᶠ i in atTop, ∀ y ∈ V,
      Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) y) := by
    filter_upwards [hlowL] with i hi y hy
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := hi y (hVL hy) v
    have h2 : chartMetricTensorFamily ((X i).data.S.base.metric) (T i) (χ i) (-1 / 8, y) v v =
        ((X i).data.S.base.metric (T i + -1 / 8)).inner (χ i y)
          (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) y v) (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) y v) := rfl
    rw [h2, hv] at h1
    simp only [map_zero] at h1
    by_contra hv0
    have : 0 < 1 / 2 * ‖v‖ ^ 2 := mul_pos (by norm_num) (pow_pos (norm_pos_iff.2 hv0) 2)
    exact (not_le.2 this) h1
  -- spatial bounds at the initial time
  have hbase : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K',
      ‖iteratedFDeriv ℝ k (fun z' => chartMetricTensorFamily ((X i).data.S.base.metric) (T i)
        (χ i) (-1 / 8, z')) z‖ ≤ C := by
    intro k
    refine ⟨2, ?_⟩
    filter_upwards [hslice K' hK'c k 1 one_pos] with i hi z hz
    have hGo : ContDiffOn ℝ ∞ (chartMetricTensorFamily ((X i).data.S.base.metric) (T i) (χ i))
        (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ V) :=
      chartMetricTensorFamily_contDiffOn_window (hflow i) hVo (hsm i)
    have hzW : ((-1 / 8 : ℝ), z) ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ V :=
      ⟨⟨by norm_num, by norm_num⟩, hK'V hz⟩
    have hH : ContDiffAt ℝ ∞ (fun z' => chartMetricTensorFamily ((X i).data.S.base.metric)
        (T i) (χ i) (-1 / 8, z')) z :=
      contDiffAt_space (q := ((-1 / 8 : ℝ), z))
        (hGo.contDiffAt ((isOpen_Ioo.prod hVo).mem_nhds hzW))
    refine norm_iteratedFDeriv_bilin_le hH k (by norm_num) fun v w hv hw => ?_
    have hf : ContDiffAt ℝ ∞ (fun z' => chartMetricTensorFamily ((X i).data.S.base.metric)
        (T i) (χ i) (-1 / 8, z') v w) z :=
      (hH.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    have hsplit : (fun z' => chartMetricTensorFamily ((X i).data.S.base.metric) (T i) (χ i)
        (-1 / 8, z') v w) = (fun z' => chartMetricTensorFamily ((X i).data.S.base.metric)
          (T i) (χ i) (-1 / 8, z') v w - inner ℝ v w) +
        fun _ => (inner ℝ v w : ℝ) := by
      funext z'
      simp
    rw [hsplit, iteratedFDeriv_add_apply ((hf.sub contDiffAt_const).of_le (natCast_le_infty k))
      (contDiffAt_const.of_le (natCast_le_infty k))]
    have hfun : (fun z' => chartMetricTensorFamily ((X i).data.S.base.metric) (T i) (χ i)
        (-1 / 8, z') v w - inner ℝ v w) = fun z' =>
          ((X i).data.S.base.metric (T i - 1 / 8)).inner (χ i z')
            (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) z' v) (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) z' w) -
          inner ℝ v w := by
      funext z'
      rw [hG]
    rw [hfun]
    have h1 := hi z hz v w hv.le hw.le
    have h2 : ‖iteratedFDeriv ℝ k (fun _ : EuclideanSpace ℝ (Fin n) => (inner ℝ v w : ℝ)) z‖ ≤
        1 := by
      rcases eq_or_ne k 0 with rfl | hk
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm v w).trans (by rw [hv, hw, one_mul])
      · rw [iteratedFDeriv_const_of_ne hk]
        simp
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by norm_num))
  -- the curvature input
  have hcd : ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K', ∀ σ ∈ Icc (-1 / 8 : ℝ) (-1 / 16),
      curvDerivNorm m ((X i).data.S.base.metric (T i + σ)) (χ i z) ≤ C := fun m =>
    ⟨1, (hcurv K' hK'c m 1 one_pos).mono fun i hi z hz σ hσ =>
      hi z hz (T i + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩⟩
  obtain ⟨C, hC⟩ := hamiltonChartMetric_closedWindow (E := E) (M := fun i => (X i).data.M)
    (fun i => (X i).data.S.base.metric) T χ (U := V) (K := K') (a := -1 / 8) (b := -1 / 16)
    (a' := -1 / 4) (b' := 1 / 4) hdim.symm (by norm_num) (by norm_num) hVo hK'c hK'V
    (Eventually.of_forall hflow) (Eventually.of_forall hsm) hinj
    ⟨1 / 2, by norm_num, hlowL.mono fun i hi z hz => hi z (hK'V.trans hVL hz)⟩ hbase hcd q
  refine ⟨C, hC.mono fun i hi v hv => ?_⟩
  rw [rowMetricCoord_refl_eq_chartMetricFamily_gen]
  exact hi v ⟨hv.1, hR0 hv.2.1, hv.2.2⟩

/-- **`C⁰` closeness to the flat metric on the past window, in dimension `n`.** Under the
hypotheses of `PastWindowOfSliceStatementGen`, for every compact `K` and `ε > 0`, eventually
`|h_i - ⟨v, w⟩| ≤ ε` on `[-1/8, -1/16] × K × B̄ × B̄`. The Ricci-term constant is
`2 · finrank E`. -/
theorem pastWindowGen_C0 (hdim : Module.finrank ℝ E = n)
    (hreg : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular)
    (hχ : ∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (χ i))
    (hslice : FlatSliceConvergesGen X n (fun i => T i - 1 / 8) χ)
    (hcurv : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ x ∈ K, ∀ s ∈ Icc (T i - 1 / 8) (T i - 1 / 16),
        curvDerivNorm m ((X i).data.S.base.metric s) (χ i x) ≤ ε)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ
        (K ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1)),
      ‖rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) y -
        inner ℝ y.2.2.1 y.2.2.2‖ ≤ ε := by
  obtain ⟨C0, hC0⟩ := pastWindowGen_derivBound hdim hreg hχ hslice hcurv K hK 0
  set N : ℝ := (Module.finrank ℝ E : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set A := max C0 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  have hNA0 : 0 ≤ N * A := mul_nonneg hN0 hA0
  set η := ε / (N * A + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hηA : η * (N * A) ≤ ε := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  filter_upwards [hC0, hcurv K hK 0 η hη0, hslice K hK 0 (ε / 2) (by positivity)] with
    i hC0i hRi hsi y hy
  obtain ⟨σ, x, v, w⟩ := y
  obtain ⟨hσ, hx, hv, hw⟩ := hy
  set h := rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) with hh
  -- the slice
  have hpast0 : |h (-1 / 8, x, v, w) - inner ℝ v w| ≤ ε / 2 := by
    have h1 := hsi x hx v w (mem_closedBall_zero_iff.1 hv) (mem_closedBall_zero_iff.1 hw)
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have e : h (-1 / 8, x, v, w) = ((X i).data.S.base.metric (T i - 1 / 8)).inner (χ i x)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) x v) (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) x w) := by
      rw [show T i - 1 / 8 = T i + -1 / 8 by ring]
      rfl
    rw [e]
    exact h1
  -- the `C⁰` bound of the coefficients
  have hcoef : ∀ s ∈ Icc (-1 / 8 : ℝ) (-1 / 16), ∀ u ∈ closedBall
      (0 : EuclideanSpace ℝ (Fin n)) 1, Real.sqrt (h (s, x, u, u)) ≤ Real.sqrt A := by
    intro s hs u hu
    have := hC0i (s, x, u, u) ⟨hs, hx, hu, hu⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (this.trans (le_max_left _ _)))
  -- the derivative bound
  have hd : ∀ s ∈ Icc (-1 / 8 : ℝ) σ, ∃ d : ℝ,
      HasDerivAt (fun s' => h (s', x, v, w)) d s ∧ |d| ≤ 2 * N * η * A ∧
        (-1 / 8 + 0 ≤ s → |d| ≤ 2 * N * η * A) := by
    intro s hs
    have hs' : s ∈ Icc (-1 / 8 : ℝ) (-1 / 16) := ⟨hs.1, hs.2.trans hσ.2⟩
    have hsreg : T i + s ∈ (X i).domain.regular :=
      hreg i ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    obtain ⟨d, hdd, hdb⟩ :=
      rowMetricCoord_refl_hasDerivAt_bound_gen (X i) (T i) (χ i) hsreg x v w
    rw [← hh] at hdb hdd
    have hRm : RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric (T i + s)) (χ i x) ≤ η := by
      have := hRi x hx (T i + s) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at this
      exact this
    have hsq : Real.sqrt (h (s, x, v, v)) * Real.sqrt (h (s, x, w, w)) ≤ A := by
      calc _ ≤ Real.sqrt A * Real.sqrt A :=
            mul_le_mul (hcoef s hs' v hv) (hcoef s hs' w hw) (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
        _ = A := Real.mul_self_sqrt hA0
    have hdb' : |d| ≤ 2 * N * η * A := by
      refine hdb.trans ?_
      have e : 2 * N * RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (T i + s)) (χ i x) * Real.sqrt (h (s, x, v, v)) *
          Real.sqrt (h (s, x, w, w)) = 2 * N * RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (T i + s)) (χ i x) *
          (Real.sqrt (h (s, x, v, v)) * Real.sqrt (h (s, x, w, w))) := by
        ring
      rw [e]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hRm (by positivity)) hsq
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (by positivity) hη0.le)
    exact ⟨d, hdd, hdb', fun _ => hdb'⟩
  have hX0 : 0 ≤ 2 * N * η * A :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN0) hη0.le) hA0
  have hmv := abs_sub_le_of_hasDerivAt_split (f := fun s' => h (s', x, v, w)) (τ := 0)
    le_rfl hσ.1 hX0 hd
  have h2 : 2 * N * η * A * 0 + 2 * N * η * A * (σ - -1 / 8) ≤ ε / 2 := by
    have hσl : σ - -1 / 8 ≤ 1 / 16 := by linarith [hσ.2]
    have h3 := mul_le_mul_of_nonneg_left hσl hX0
    have e2 : 2 * N * η * A = 2 * (η * (N * A)) := by ring
    rw [e2] at h3 ⊢
    linarith
  rw [Real.norm_eq_abs]
  change |h (σ, x, v, w) - inner ℝ v w| ≤ ε
  have e : h (σ, x, v, w) - inner ℝ v w =
      (h (σ, x, v, w) - h (-1 / 8, x, v, w)) + (h (-1 / 8, x, v, w) - inner ℝ v w) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

end PastWindow

/-- **`PastWindowOfSliceStatementGen`, proved** for every `n`. `C⁰` closeness
(`pastWindowGen_C0`) and the uniform derivative bounds (`pastWindowGen_derivBound`)
interpolate to convergence of every derivative on the convex box
`[-1/8, -1/16] × B̄(0, R) × B̄ × B̄ ⊇ [-1/8, -1/16] × K × B̄ × B̄`
(`eventually_norm_iteratedFDeriv_le_of_convex`). -/
theorem pastWindowOfSliceGen (n : ℕ) : PastWindowOfSliceStatementGen.{u} E n := by
  intro hdim X T χ hreg hχ hslice hcurv K hK q
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set R := max R0 1 with hR
  have hKR : K ⊆ closedBall 0 R := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hRc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := isCompact_closedBall _ _
  set B := Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    with hBdef
  have hBK : Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ (K ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆ B :=
    prod_mono subset_rfl (prod_mono hKR subset_rfl)
  have hBconv : Convex ℝ B := (convex_Icc _ _).prod ((convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _)))
  have hBc : IsCompact B := isCompact_Icc.prod (hRc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hball : ball (((-3 / 32 : ℝ), (0 : EuclideanSpace ℝ (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))) :
      ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (1 / 32) ⊆ B := by
    rw [← ball_prod_same, ← ball_prod_same, ← ball_prod_same]
    refine prod_mono ?_ (prod_mono ?_ (prod_mono ?_ ?_))
    · rw [Real.ball_eq_Ioo]
      exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
    · exact ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [le_max_right R0 1]))
    · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
    · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hinner : ContDiff ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => inner ℝ y.2.2.1 y.2.2.2) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hrow : ∀ i, ∀ y ∈ B, ContDiffAt ℝ ∞ (rowMetricCoord (X i).data.S.base.metric (T i)
      (χ i) (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))) y := by
    intro i y hy
    exact (X i).rowMetricCoord_contDiffAt_hlimGen (hreg i) (χ i)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))
      ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩ ((hχ i).contMDiffAt)
  have hsm : ∀ᶠ i in atTop, ∀ y ∈ B, ContDiffAt ℝ ∞
      (fun y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) =>
        rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) y -
          inner ℝ y.2.2.1 y.2.2.2) y :=
    Eventually.of_forall fun i y hy => (hrow i y hy).sub hinner.contDiffAt
  have hb : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ i in atTop, ∀ y ∈ B, ‖iteratedFDeriv ℝ k
      (fun y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) =>
        rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) y -
          inner ℝ y.2.2.1 y.2.2.2) y‖ ≤ M := by
    intro k
    obtain ⟨C, hC⟩ := pastWindowGen_derivBound hdim hreg hχ hslice hcurv _ hRc k
    obtain ⟨C', hC'⟩ := hBc.exists_bound_of_continuousOn
      (hinner.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
    refine ⟨C + C', ?_⟩
    filter_upwards [hC] with i hi y hy
    have e := iteratedFDeriv_sub_apply (i := k)
      ((hrow i y hy).of_le (by exact_mod_cast le_top))
      (hinner.contDiffAt.of_le (by exact_mod_cast le_top))
    have e' : iteratedFDeriv ℝ k
        (fun y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) =>
          rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
            (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) y -
            inner ℝ y.2.2.1 y.2.2.2) y =
        iteratedFDeriv ℝ k (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))) y -
        iteratedFDeriv ℝ k (fun y : ℝ × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => inner ℝ y.2.2.1 y.2.2.2) y :=
      e
    rw [e']
    exact (norm_sub_le _ _).trans (add_le_add (hi y hy) (hC' y hy))
  have h0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ B,
      ‖rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) y -
        inner ℝ y.2.2.1 y.2.2.2‖ ≤ ε := fun ε hε =>
    pastWindowGen_C0 hdim hreg hχ hslice hcurv _ hRc ε hε
  have hall := eventually_norm_iteratedFDeriv_le_of_convex hBconv hBc.isBounded (by norm_num)
    hball hsm hb h0
  intro ε hε
  have hev := (eventually_all_finite (finite_Iic q)).2 fun r _ => hall r ε hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
  exact ⟨k0, fun k hk r hr y hy => hk0 k hk r hr y (hBK hy)⟩

end RicciFlow.Bamler.Structure
