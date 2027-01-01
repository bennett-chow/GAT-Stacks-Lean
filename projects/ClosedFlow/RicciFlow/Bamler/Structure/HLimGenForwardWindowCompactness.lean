/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenVocabulary
import RicciFlow.Bamler.Structure.ForwardWindowCompactnessProof

/-! # hLim general-`n` port, row 4: compactness on the fixed forward window in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147 (pseudolocality).
Plan `the project notes`, §2 row 4.

`ForwardWindowCompactnessStatementGen E n` is `ForwardWindowCompactnessStatement` with the
model `ℝ⁴` replaced by `ℝⁿ` and `Module.finrank ℝ E = 4` by `Module.finrank ℝ E = n`. It is
proved here with no further input (`forwardWindowCompactnessGen`), for every `n`.

The proof follows `ForwardWindowCompactnessProof.lean` (`C⁰` closeness by the Ricci flow
equation and the vanishing pseudolocality bounds, then convex interpolation), with one
change: on the initial interval `[-1/16, -1/16 + τ]` the time derivative of the
coefficients is bounded by the first-order hypothesis bound (`q = 1`) instead of by the
pseudolocality curvature bound from the base time `Tᵢ - 1/8`. This removes the
dependence on `chartsInitialGeometry` (proved only at `n = 4`) and on `finrank = 4`: the
Ricci-term constant is `2 · finrank`.

`forwardWindowCompactnessStatementGen_four`: at `n = 4` the Gen statement is the n=4 one
(`Iff.rfl`). The n=4 file is unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statement -/

/-- **Row 4: compactness and identification on the fixed forward window, in dimension `n`.**
Sibling of `ForwardWindowCompactnessStatement` (model `ℝⁿ`). Rows regular on
`[Tᵢ - 3, Tᵢ + 3]`, centred charts, flat past convergence on `[Tᵢ - 1/8, Tᵢ - 1/16]`,
uniform bounds of every derivative of the coefficients on `[-1/16, 1/8]`, and the
pseudolocality bounds `|Rm|(χ i x, Tᵢ - 1/16 + t) ≤ a/t + b` (`t ∈ (0, 1]`) for every
`a > 0`, `b ∈ (0, 1]`: then the metrics converge to the flat metric on `[-1/16, 1/8]`. -/
def ForwardWindowCompactnessStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  (∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular) →
  CentredChartsRegularGen X n p U χ →
  FlatWindowConvergesGen X n T χ (-1 / 8) (-1 / 16) →
  (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ v ∈ Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
      ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))) v‖ ≤ C) →
  (∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
      RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric (T i + -1 / 16 + t)) (χ i x) ≤ a / t + b) →
  FlatWindowConvergesGen X n T χ (-1 / 16) (1 / 8)

/-- At `n = 4` the Gen statement is `ForwardWindowCompactnessStatement`. -/
theorem forwardWindowCompactnessStatementGen_four :
    ForwardWindowCompactnessStatementGen.{u} E 4 ↔ ForwardWindowCompactnessStatement.{u} E :=
  Iff.rfl

/-! ## Smoothness of the coordinate coefficients in dimension `n` -/

open DifferentialGeometry.Geometry in
/-- The coordinate expression of a row metric in a chart from `ℝⁿ` is smooth at
`(σ, z, v, w)` when `|σ| < 1` and `φ ∘ c.symm` is smooth at `z` (dimension-`n` copy of
`ClosedUnitRicciSource.rowMetricCoord_contDiffAt`). -/
theorem ClosedUnitRicciSource.rowMetricCoord_contDiffAt_hlimGen {n : ℕ}
    (X : ClosedUnitRicciSource.{u} E) {s : ℝ} (hreg : Icc (s - 1) (s + 1) ⊆ X.domain.regular)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (φ : N → X.data.M) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)))
    {y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hy : y.1 ∈ Ioo (-1 : ℝ) 1)
    (hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (φ ∘ c.symm) y.2.1) :
    ContDiffAt ℝ ∞ (rowMetricCoord X.data.S.base.metric s φ c) y := by
  have hflow := isRicciFlowOn_of_isOpen_subset_regular X.data.isSolution
    (isOpen_Ioo (a := s - 1) (b := s + 1)) (Ioo_subset_Icc_self.trans hreg)
  have hJ : Ioo (s - 1) (s + 1) ×ˢ (univ : Set X.data.M) ∈
      𝓝 (s + y.1, (φ ∘ c.symm) y.2.1) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])) univ_mem
  have hH := chartMetricTensorFamily_contDiffAt X.data.S.base.metric s (φ ∘ c.symm)
    (y.1, y.2.1) (hflow.metric_local_extension.contMDiffOn.contMDiffAt hJ) hΦ
  have hpr : ContDiffAt ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (y.1, y.2.1)) y :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact ((hH.comp y hpr).clm_apply
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt

section Slices
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}

/-- The flat coefficient defect is smooth on `(-1, 1) × U i × ℝⁿ × ℝⁿ` (dimension-`n` copy of
`flatDefect_contDiffOn`). -/
theorem flatDefect_contDiffOn_gen (hreg : ∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegularGen X n p U χ) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) =>
        rowMetricCoord (X i).data.S.base.metric (S i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) q -
          inner ℝ q.2.2.1 q.2.2.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (U i ×ˢ univ)) := by
  intro q hq
  have hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞
      (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) q.2.1 :=
    (hch.2.2 i).1.contMDiffAt ((hch.1 i).1.mem_nhds hq.2.1)
  have h1 := (X i).rowMetricCoord_contDiffAt_hlimGen (hreg i) (χ i)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) hq.1 hΦ
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => inner ℝ q.2.2.1 q.2.2.2) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (h1.sub h2.contDiffAt).contDiffWithinAt

end Slices

/-! ## The time derivative of the coordinate coefficients -/

/-- **`|∂_σ h| ≤ 2 n |Rm| |v|_h |w|_h`** in a chart from `ℝⁿ` (dimension-`n` copy of
`rowMetricCoord_refl_hasDerivAt_bound`). -/
theorem rowMetricCoord_refl_hasDerivAt_bound_gen {n : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (t : ℝ) (φ : EuclideanSpace ℝ (Fin n) → X.data.M) {s : ℝ}
    (hs : t + s ∈ X.domain.regular) (x v w : EuclideanSpace ℝ (Fin n)) :
    ∃ d : ℝ, HasDerivAt (fun σ => rowMetricCoord X.data.S.base.metric t φ
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (σ, x, v, w)) d s ∧
      |d| ≤ 2 * (Module.finrank ℝ E : ℝ) *
        RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (t + s)) (φ x) *
        Real.sqrt (rowMetricCoord X.data.S.base.metric t φ
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (s, x, v, v)) *
        Real.sqrt (rowMetricCoord X.data.S.base.metric t φ
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (s, x, w, w)) := by
  set V := mfderiv (𝓡 n) 𝓘(ℝ, E)
    (φ ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) x v
  set W := mfderiv (𝓡 n) 𝓘(ℝ, E)
    (φ ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) x w
  refine ⟨-2 * ricciTensor (X.data.S.base.metric (t + s)) (φ x) V W, ?_, ?_⟩
  · have h := X.hasDerivAt_inner hs (φ x) V W
    have hl : HasDerivAt (fun σ : ℝ => t + σ) 1 s := (hasDerivAt_id s).const_add t
    exact (h.comp s hl).congr_deriv (mul_one _)
  · have hR := abs_ricciTensor_le_curvatureNorm (X.data.S.base.metric (t + s)) (φ x) V W
    rw [abs_mul, abs_neg, abs_two]
    calc 2 * |ricciTensor (X.data.S.base.metric (t + s)) (φ x) V W|
        ≤ 2 * ((Module.finrank ℝ E : ℝ) *
          RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (t + s)) (φ x) *
          Real.sqrt ((X.data.S.base.metric (t + s)).inner (φ x) V V) *
          Real.sqrt ((X.data.S.base.metric (t + s)).inner (φ x) W W)) := by gcongr
      _ = _ := by
        have e1 : rowMetricCoord X.data.S.base.metric t φ
            (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (s, x, v, v) =
            (X.data.S.base.metric (t + s)).inner (φ x) V V := rfl
        have e2 : rowMetricCoord X.data.S.base.metric t φ
            (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (s, x, w, w) =
            (X.data.S.base.metric (t + s)).inner (φ x) W W := rfl
        rw [e1, e2]
        ring

/-! ## `C⁰` closeness on the forward window -/

section Window
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {T : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}

/-- **`C⁰` closeness to the flat metric on `[-1/16, 1/8]`, in dimension `n`.** Under the
hypotheses of `ForwardWindowCompactnessStatementGen`, for every compact `K` and `ε > 0`,
eventually `|h_i - ⟨v, w⟩| ≤ ε` on `[-1/16, 1/8] × K × B̄ × B̄`. On `[-1/16, -1/16 + τ]`
the time derivative is bounded by the first-order bound; afterwards by `2 n |Rm| C₀` with
`|Rm| ≤ 2δ` from the pseudolocality bounds. -/
theorem forwardWindowGen_C0
    (hreg : ∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegularGen X n p U χ)
    (hpast : FlatWindowConvergesGen X n T χ (-1 / 8) (-1 / 16))
    (hbd : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ q : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ v ∈ Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ
        (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))) v‖ ≤ C)
    (hps : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
        RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (T i + -1 / 16 + t)) (χ i x) ≤ a / t + b)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ
        (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
      ‖rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) y -
        inner ℝ y.2.2.1 y.2.2.2‖ ≤ ε := by
  obtain ⟨C0, hC0⟩ := hbd K hK 0
  obtain ⟨C1, hC1⟩ := hbd K hK 1
  set N : ℝ := (Module.finrank ℝ E : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set A := max C0 0 with hA
  set B := max C1 0 with hB
  have hA0 : 0 ≤ A := le_max_right _ _
  have hB0 : 0 ≤ B := le_max_right _ _
  set τ := min (3 / 16 : ℝ) (ε / (4 * (B + 1))) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hε (by linarith))
  set δ := min (1 : ℝ) (ε / (16 * (4 * N * A + 1))) with hδ
  have hδ0 : 0 < δ :=
    lt_min one_pos (div_pos hε (by nlinarith [mul_nonneg hN0 hA0]))
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  obtain ⟨k0, hk0⟩ := hpast K hK 0 (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop k0, hC0, hC1, hch.2.1 K hK,
    hps (τ * δ) (mul_pos hτ0 hδ0) δ hδ0 (min_le_left _ _) K hK] with
    i hi hC0i hC1i hKU hpsi y hy
  obtain ⟨σ, x, v, w⟩ := y
  obtain ⟨hσ, hx, hv, hw⟩ := hy
  set h := rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) with hh
  -- the past slice
  have hpast0 : |h (-1 / 16, x, v, w) - inner ℝ v w| ≤ ε / 2 := by
    have := hk0 i hi 0 le_rfl (-1 / 16, x, v, w) ⟨⟨by norm_num, le_rfl⟩, hx, hv, hw⟩
    unfold mapDerivNorm at this
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  -- the `C⁰` bound of the coefficients
  have hcoef : ∀ s ∈ Icc (-1 / 16 : ℝ) (1 / 8), ∀ u ∈ Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin n)) 1, Real.sqrt (h (s, x, u, u)) ≤ Real.sqrt A := by
    intro s hs u hu
    have := hC0i (s, x, u, u) ⟨hs, hx, hu, hu⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (this.trans (le_max_left _ _)))
  have hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞
      (χ i ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm) x :=
    (hch.2.2 i).1.contMDiffAt ((hch.1 i).1.mem_nhds (hKU hx))
  -- the derivative bounds
  have hd : ∀ s ∈ Icc (-1 / 16 : ℝ) σ, ∃ d : ℝ,
      HasDerivAt (fun s' => h (s', x, v, w)) d s ∧ |d| ≤ B ∧
        (-1 / 16 + τ ≤ s → |d| ≤ 2 * N * (2 * δ) * A) := by
    intro s hs
    have hs' : s ∈ Icc (-1 / 16 : ℝ) (1 / 8) := ⟨hs.1, hs.2.trans hσ.2⟩
    have hsreg : T i + s ∈ (X i).domain.regular :=
      hreg i ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    obtain ⟨d, hdd, hdb⟩ :=
      rowMetricCoord_refl_hasDerivAt_bound_gen (X i) (T i) (χ i) hsreg x v w
    rw [← hh] at hdb hdd
    have hRm0 : 0 ≤ RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric (T i + s)) (χ i x) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (h (s, x, v, v)) * Real.sqrt (h (s, x, w, w)) ≤ A := by
      calc _ ≤ Real.sqrt A * Real.sqrt A :=
            mul_le_mul (hcoef s hs' v hv) (hcoef s hs' w hw) (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
        _ = A := Real.mul_self_sqrt hA0
    refine ⟨d, hdd, ?_, fun hτs => ?_⟩
    · -- the first-order bound
      have hcd : ContDiffAt ℝ ∞ h (s, x, v, w) :=
        (X i).rowMetricCoord_contDiffAt_hlimGen (hreg1 i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))
          (y := (s, x, v, w)) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ hΦ
      have hline : HasDerivAt (fun s' : ℝ => ((s', x, v, w) : ℝ × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
          ((1 : ℝ), ((0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n)))) s :=
        (hasDerivAt_id' s).prodMk (hasDerivAt_const s (x, v, w))
      have hcomp := ((hcd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s hline
      have hde : d = fderiv ℝ h (s, x, v, w) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) := hdd.unique hcomp
      have h1 := hC1i (s, x, v, w) ⟨hs', hx, hv, hw⟩
      rw [norm_iteratedFDeriv_one] at h1
      have hu : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)))‖ = 1 := by simp [Prod.norm_def]
      rw [hde, ← Real.norm_eq_abs]
      calc _ ≤ ‖fderiv ℝ h (s, x, v, w)‖ * ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B := by rw [hu, mul_one]; exact h1.trans (le_max_left _ _)
    · -- the pseudolocality bound
      have ht : s + 1 / 16 ∈ Ioc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [hs'.2]⟩
      have hRm := hpsi x hx (s + 1 / 16) ht
      have e : T i + -1 / 16 + (s + 1 / 16) = T i + s := by ring
      rw [e] at hRm
      have hτt : τ * δ / (s + 1 / 16) ≤ δ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hR2 : RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (T i + s)) (χ i x) ≤ 2 * δ := by linarith
      refine hdb.trans ?_
      calc 2 * N * RicciFlow.Pseudolocality.curvatureNorm
            ((X i).data.S.base.metric (T i + s)) (χ i x) * Real.sqrt (h (s, x, v, v)) *
            Real.sqrt (h (s, x, w, w))
          = 2 * N * RicciFlow.Pseudolocality.curvatureNorm
            ((X i).data.S.base.metric (T i + s)) (χ i x) *
            (Real.sqrt (h (s, x, v, v)) * Real.sqrt (h (s, x, w, w))) := by ring
        _ ≤ 2 * N * (2 * δ) * A := by
          gcongr
  have hσ0 : -1 / 16 ≤ σ := hσ.1
  have hmv : |h (σ, x, v, w) - h (-1 / 16, x, v, w)| ≤
      B * τ + 2 * N * (2 * δ) * A * (σ - -1 / 16) :=
    abs_sub_le_of_hasDerivAt_split (f := fun s' => h (s', x, v, w)) hτ0.le hσ0
      (by positivity) hd
  -- the arithmetic
  have hτle : τ ≤ ε / (4 * (B + 1)) := min_le_right _ _
  have hδle : δ ≤ ε / (16 * (4 * N * A + 1)) := min_le_right _ _
  have h1 : B * τ ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hτle
    nlinarith
  have h2 : 2 * N * (2 * δ) * A * (σ - -1 / 16) ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hδle
    have hσl : σ - -1 / 16 ≤ 3 / 16 := by linarith [hσ.2]
    have hσ0' : 0 ≤ σ - -1 / 16 := by linarith
    have hNA : 0 ≤ N * A * δ := mul_nonneg (mul_nonneg hN0 hA0) hδ0.le
    have : 2 * N * (2 * δ) * A * (σ - -1 / 16) ≤ 4 * (N * A * δ) * (3 / 16) := by
      have := mul_le_mul_of_nonneg_left hσl (by positivity : (0 : ℝ) ≤ 4 * (N * A * δ))
      nlinarith
    nlinarith
  rw [Real.norm_eq_abs]
  change |h (σ, x, v, w) - inner ℝ v w| ≤ ε
  have e : h (σ, x, v, w) - inner ℝ v w =
      (h (σ, x, v, w) - h (-1 / 16, x, v, w)) + (h (-1 / 16, x, v, w) - inner ℝ v w) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## The row-4 theorem -/

/-- **`ForwardWindowCompactnessStatementGen` holds in every dimension.** `C⁰` closeness
(`forwardWindowGen_C0`) and the uniform derivative bounds interpolate to convergence of every
derivative on the convex box `[-1/16, 1/8] × B̄(0, R) × B̄ × B̄`
(`eventually_norm_iteratedFDeriv_le_of_convex`). -/
theorem forwardWindowCompactnessGen (n : ℕ) : ForwardWindowCompactnessStatementGen.{u} E n := by
  intro _ X T p U χ hreg hch hpast hbd hps K hK q
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set R := max R0 1 with hR
  have hKR : K ⊆ closedBall 0 R := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hRc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := isCompact_closedBall _ _
  set B := Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    with hBdef
  have hBK : Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ (K ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆ B :=
    prod_mono subset_rfl (prod_mono hKR subset_rfl)
  have hBconv : Convex ℝ B := (convex_Icc _ _).prod ((convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _)))
  have hBb : Bornology.IsBounded B := (isCompact_Icc.prod (hRc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))).isBounded
  have hBc : IsCompact B := isCompact_Icc.prod (hRc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hball : ball (((1 / 32 : ℝ), (0 : EuclideanSpace ℝ (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))) :
      ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (3 / 32) ⊆ B := by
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
  have hsm : ∀ᶠ i in atTop, ∀ y ∈ B, ContDiffAt ℝ ∞
      (fun y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) =>
        rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) y -
          inner ℝ y.2.2.1 y.2.2.2) y := by
    filter_upwards [hch.2.1 _ hRc] with i hi y hy
    refine (flatDefect_contDiffOn_gen hreg1 hch i).contDiffAt
      ((isOpen_Ioo.prod ((hch.1 i).1.prod isOpen_univ)).mem_nhds ?_)
    exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hi hy.2.1, mem_univ _⟩
  have hb : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ i in atTop, ∀ y ∈ B, ‖iteratedFDeriv ℝ k
      (fun y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) =>
        rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) y -
          inner ℝ y.2.2.1 y.2.2.2) y‖ ≤ M := by
    intro k
    obtain ⟨C, hC⟩ := hbd _ hRc k
    obtain ⟨C', hC'⟩ := hBc.exists_bound_of_continuousOn
      (hinner.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
    refine ⟨C + C', ?_⟩
    filter_upwards [hC, hsm] with i hi hsi y hy
    have hh : ContDiffAt ℝ ∞ (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))) y := by
      have := (hsi y hy).add hinner.contDiffAt
      simpa only [sub_add_cancel] using this
    have e := iteratedFDeriv_sub_apply (i := k) (hh.of_le (by exact_mod_cast le_top))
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
    forwardWindowGen_C0 hreg hch hpast hbd hps _ hRc ε hε
  have hall := eventually_norm_iteratedFDeriv_le_of_convex hBconv hBb (by norm_num) hball
    hsm hb h0
  intro ε hε
  have hev := (eventually_all_finite (finite_Iic q)).2 fun r _ => hall r ε hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
  exact ⟨k0, fun k hk r hr y hy => hk0 k hk r hr y (hBK hy)⟩

end Window

/-- The n=4 statement, recovered from the Gen theorem. -/
theorem forwardWindowCompactness_of_gen : ForwardWindowCompactnessStatement.{u} E :=
  forwardWindowCompactnessStatementGen_four.1 (forwardWindowCompactnessGen 4)

end RicciFlow.Bamler.Structure
