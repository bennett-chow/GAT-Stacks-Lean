/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ForwardFlatChartsProof
import RicciFlow.Analysis.Calculus.ConvexJetInterpolation
import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarComparison

/-! # Compactness and identification on the fixed forward window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147 (pseudolocality). This file
proves `ForwardWindowCompactnessStatement` (child 2 of `ForwardFlatChartsProof.lean`) with no
further input, by a direct estimate instead of a subsequence argument.

* **`C⁰` closeness** (`forwardWindow_C0`). By the Ricci flow equation,
  `∂_σ h_i(σ, x, v, w) = -2 Ric_{g_i(Tᵢ+σ)}(dχ v, dχ w)`, and
  `|Ric(V, W)| ≤ n |Rm| |V| |W|` (`abs_ricciTensor_le_curvatureNorm`), so with the `C⁰` bound
  on `h_i` the time derivative is at most `8 C₀ |Rm|`. Pseudolocality at the base time
  `Tᵢ - 1/8` bounds `|Rm|` uniformly on the window (`forwardFlat_curvature_bound`), and the
  bounds `|Rm| ≤ a/t + b` from `Tᵢ - 1/16` with `a = τ δ`, `b = δ` give `|Rm| ≤ 2δ` once
  `t ≥ τ`. Integrating from the slice `-1/16`, where the past convergence gives
  `h_i → ⟨·,·⟩`, yields `sup |h_i - ⟨·,·⟩| → 0` on `[-1/16, 1/8] × K × B̄ × B̄`.
* **Interpolation** (`eventually_norm_iteratedFDeriv_le_of_convex`, generic): on the convex
  box `[-1/16, 1/8] × B̄(0, R) × B̄ × B̄`, which contains a ball, `C⁰` convergence and uniform
  bounds of every derivative give convergence of every derivative.

This replaces the paper's Arzelà–Ascoli/limit identification by the same two facts (Ricci
flow equation, vanishing pseudolocality bounds); no subsequence or limit flow is needed. No
all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2 or kernel input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Ricci by the full curvature norm -/

/-- `|Ric(v, w)| ≤ n |Rm| |v| |w|`, with `|Rm|` the full curvature tensor norm. -/
theorem abs_ricciTensor_le_curvatureNorm {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (z : M) (v w : TangentSpace 𝓘(ℝ, E) z) :
    |ricciTensor g z v w| ≤ (Module.finrank ℝ E : ℝ) * RicciFlow.Pseudolocality.curvatureNorm g z *
      Real.sqrt (g.inner z v v) * Real.sqrt (g.inner z w w) := by
  have hK0 : 0 ≤ RicciFlow.Pseudolocality.curvatureNorm g z := Real.sqrt_nonneg _
  have hrm : normSq0S g z 4 (metricRm04At g z) ≤
      RicciFlow.Pseudolocality.curvatureNorm g z ^ 2 := by
    rw [RicciFlow.Pseudolocality.curvatureNorm, Real.sq_sqrt (normSq0S_nonneg _ _ _ _)]
  refine abs_ricciTensor_le_of_riemannOp_le g (fun a b c => ?_) v w
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc _ ≤ RicciFlow.Pseudolocality.curvatureNorm g z ^ 2 * g.inner z a a * g.inner z b b *
        g.inner z c c := riemannOp_normSq_le_of_rmNormSq_le g z hrm a b c
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g z a),
        Real.sq_sqrt (metric_inner_self_nonneg g z b),
        Real.sq_sqrt (metric_inner_self_nonneg g z c)]

/-! ## The time derivative of the coordinate coefficients -/

/-- **`|∂_σ h| ≤ 2 n |Rm| |v|_h |w|_h`.** At a regular time `t + s`, the coordinate coefficient
`σ ↦ h(σ, x, v, w) = g(t + σ)(dφ v, dφ w)` has a derivative bounded by the curvature norm. -/
theorem rowMetricCoord_refl_hasDerivAt_bound (X : ClosedUnitRicciSource.{u} E) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin 4) → X.data.M) {s : ℝ} (hs : t + s ∈ X.domain.regular)
    (x v w : EuclideanSpace ℝ (Fin 4)) :
    ∃ d : ℝ, HasDerivAt (fun σ => rowMetricCoord X.data.S.base.metric t φ
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) (σ, x, v, w)) d s ∧
      |d| ≤ 2 * (Module.finrank ℝ E : ℝ) *
        RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (t + s)) (φ x) *
        Real.sqrt (rowMetricCoord X.data.S.base.metric t φ
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) (s, x, v, v)) *
        Real.sqrt (rowMetricCoord X.data.S.base.metric t φ
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) (s, x, w, w)) := by
  set V := mfderiv (𝓡 4) 𝓘(ℝ, E)
    (φ ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).symm) x v
  set W := mfderiv (𝓡 4) 𝓘(ℝ, E)
    (φ ∘ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))).symm) x w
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
            (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) (s, x, v, v) =
            (X.data.S.base.metric (t + s)).inner (φ x) V V := rfl
        have e2 : rowMetricCoord X.data.S.base.metric t φ
            (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) (s, x, w, w) =
            (X.data.S.base.metric (t + s)).inner (φ x) W W := rfl
        rw [e1, e2]
        ring

/-! ## A split mean value estimate -/

/-- If `|f'| ≤ C₁` on `[a, b]` and `|f'| ≤ C₂` on `[a + τ, b]`, then
`|f b - f a| ≤ C₁ τ + C₂ (b - a)`. -/
theorem abs_sub_le_of_hasDerivAt_split {f : ℝ → ℝ} {a b τ C₁ C₂ : ℝ} (hτ : 0 ≤ τ)
    (hab : a ≤ b) (hC₂ : 0 ≤ C₂)
    (hd : ∀ s ∈ Icc a b, ∃ d : ℝ, HasDerivAt f d s ∧ |d| ≤ C₁ ∧ (a + τ ≤ s → |d| ≤ C₂)) :
    |f b - f a| ≤ C₁ * τ + C₂ * (b - a) := by
  choose! d hdf hd1 hd2 using hd
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hd1 a ⟨le_rfl, hab⟩)
  have mvt : ∀ a' b' C, a ≤ a' → a' ≤ b' → b' ≤ b → (∀ s ∈ Icc a' b', |d s| ≤ C) →
      |f b' - f a'| ≤ C * (b' - a') := by
    intro a' b' C ha' hab' hb' hC
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := d) (C := C)
      (fun s hs => (hdf s ⟨ha'.trans hs.1, hs.2.trans hb'⟩).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hC s (Ico_subset_Icc_self hs))
      b' ⟨hab', le_rfl⟩
    rwa [Real.norm_eq_abs] at this
  rcases le_total b (a + τ) with h | h
  · have h1 := mvt a b C₁ le_rfl hab le_rfl fun s hs => hd1 s hs
    have h2 := mul_le_mul_of_nonneg_left (show b - a ≤ τ by linarith) hC₁
    nlinarith [mul_nonneg hC₂ (sub_nonneg.2 hab)]
  · have h1 := mvt a (a + τ) C₁ le_rfl (by linarith) h fun s hs =>
      hd1 s ⟨hs.1, hs.2.trans h⟩
    have h2 := mvt (a + τ) b C₂ (by linarith) h le_rfl fun s hs =>
      hd2 s ⟨by linarith [hs.1], hs.2⟩ hs.1
    have e : f b - f a = (f b - f (a + τ)) + (f (a + τ) - f a) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    nlinarith [mul_nonneg hC₂ hτ]

/-! ## `C⁰` closeness on the forward window -/

section Window
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {T : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin 4))} {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M}

/-- **`C⁰` closeness to the flat metric on `[-1/16, 1/8]`.** Under the hypotheses of
`ForwardWindowCompactnessStatement`, for every compact `K` and `ε > 0`, eventually
`|h_i - ⟨v, w⟩| ≤ ε` on `[-1/16, 1/8] × K × B̄ × B̄`. -/
theorem forwardWindow_C0 (hdim : Module.finrank ℝ E = 4)
    (hreg : ∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegular X p U χ) (hpast : FlatWindowConverges X T χ (-1 / 8) (-1 / 16))
    (hbd : ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ q : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ v ∈ Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ
        (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4)))) v‖ ≤ C)
    (hps : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set (EuclideanSpace ℝ (Fin 4)),
      IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
        RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (T i + -1 / 16 + t)) (χ i x) ≤ a / t + b)
    (K : Set (EuclideanSpace ℝ (Fin 4))) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ
        (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
      ‖rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) y -
        inner ℝ y.2.2.1 y.2.2.2‖ ≤ ε := by
  obtain ⟨C0, hC0⟩ := hbd K hK 0
  obtain ⟨CR, hCR⟩ := forwardFlat_curvature_bound hdim hreg hch hpast K hK
  set A := max C0 0 with hA
  set B := max CR 0 with hB
  have hA0 : 0 ≤ A := le_max_right _ _
  have hB0 : 0 ≤ B := le_max_right _ _
  set τ := min (3 / 16 : ℝ) (ε / (16 * (8 * A * B + 1))) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hε (by nlinarith [mul_nonneg hA0 hB0]))
  set δ := min (1 : ℝ) (ε / (16 * (8 * A + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  obtain ⟨k0, hk0⟩ := hpast K hK 0 (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop k0, hC0, hCR,
    hps (τ * δ) (mul_pos hτ0 hδ0) δ hδ0 (min_le_left _ _) K hK] with i hi hC0i hCRi hpsi y hy
  obtain ⟨σ, x, v, w⟩ := y
  obtain ⟨hσ, hx, hv, hw⟩ := hy
  set h := rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) with hh
  -- the past slice
  have hpast0 : |h (-1 / 16, x, v, w) - inner ℝ v w| ≤ ε / 2 := by
    have := hk0 i hi 0 le_rfl (-1 / 16, x, v, w) ⟨⟨by norm_num, le_rfl⟩, hx, hv, hw⟩
    unfold mapDerivNorm at this
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  -- the `C⁰` bound of the coefficients
  have hcoef : ∀ s ∈ Icc (-1 / 16 : ℝ) (1 / 8), ∀ u ∈ Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin 4)) 1, Real.sqrt (h (s, x, u, u)) ≤ Real.sqrt A := by
    intro s hs u hu
    have := hC0i (s, x, u, u) ⟨hs, hx, hu, hu⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (this.trans (le_max_left _ _)))
  -- the derivative bounds
  have hd : ∀ s ∈ Icc (-1 / 16 : ℝ) σ, ∃ d : ℝ,
      HasDerivAt (fun s' => h (s', x, v, w)) d s ∧ |d| ≤ 8 * B * A ∧
        (-1 / 16 + τ ≤ s → |d| ≤ 8 * (2 * δ) * A) := by
    intro s hs
    have hs' : s ∈ Icc (-1 / 16 : ℝ) (1 / 8) := ⟨hs.1, hs.2.trans hσ.2⟩
    have hsreg : T i + s ∈ (X i).domain.regular :=
      hreg i ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    obtain ⟨d, hdd, hdb⟩ := rowMetricCoord_refl_hasDerivAt_bound (X i) (T i) (χ i) hsreg x v w
    rw [← hh] at hdb hdd
    rw [hdim] at hdb
    have hRm0 : 0 ≤ RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric (T i + s)) (χ i x) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (h (s, x, v, v)) * Real.sqrt (h (s, x, w, w)) ≤ A := by
      calc _ ≤ Real.sqrt A * Real.sqrt A :=
            mul_le_mul (hcoef s hs' v hv) (hcoef s hs' w hw) (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
        _ = A := Real.mul_self_sqrt hA0
    have hdb' : |d| ≤ 8 * RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric (T i + s)) (χ i x) * A := by
      refine hdb.trans ?_
      have e : 2 * ((4 : ℕ) : ℝ) * RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (T i + s)) (χ i x) * Real.sqrt (h (s, x, v, v)) *
          Real.sqrt (h (s, x, w, w)) = 8 * RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (T i + s)) (χ i x) *
          (Real.sqrt (h (s, x, v, v)) * Real.sqrt (h (s, x, w, w))) := by
        push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hRm0)
    refine ⟨d, hdd, ?_, fun hτs => ?_⟩
    · refine hdb'.trans ?_
      have := (hCRi x hx s hs').trans (le_max_left CR 0)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) hA0
    · refine hdb'.trans ?_
      have ht : s + 1 / 16 ∈ Ioc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [hs'.2]⟩
      have hRm := hpsi x hx (s + 1 / 16) ht
      have e : T i + -1 / 16 + (s + 1 / 16) = T i + s := by ring
      rw [e] at hRm
      have hτt : τ * δ / (s + 1 / 16) ≤ δ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have : RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (T i + s)) (χ i x) ≤ 2 * δ := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) hA0
  have hσ0 : -1 / 16 ≤ σ := hσ.1
  have hmv : |h (σ, x, v, w) - h (-1 / 16, x, v, w)| ≤
      8 * B * A * τ + 8 * (2 * δ) * A * (σ - -1 / 16) :=
    abs_sub_le_of_hasDerivAt_split (f := fun s' => h (s', x, v, w)) hτ0.le hσ0
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hδ0.le)) hA0) hd
  -- the arithmetic
  have hτle : τ ≤ ε / (16 * (8 * A * B + 1)) := min_le_right _ _
  have hδle : δ ≤ ε / (16 * (8 * A + 1)) := min_le_right _ _
  have h1 : 8 * B * A * τ ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hτle
    nlinarith [mul_nonneg hA0 hB0]
  have h2 : 8 * (2 * δ) * A * (σ - -1 / 16) ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hδle
    have hσl : σ - -1 / 16 ≤ 3 / 16 := by linarith [hσ.2]
    have hσ0' : 0 ≤ σ - -1 / 16 := by linarith
    nlinarith [mul_nonneg hA0 hδ0.le, mul_nonneg (mul_nonneg hA0 hδ0.le) hσ0',
      mul_nonneg (mul_nonneg hA0 hδ0.le) (sub_nonneg.2 hσl)]
  rw [Real.norm_eq_abs]
  change |h (σ, x, v, w) - inner ℝ v w| ≤ ε
  have e : h (σ, x, v, w) - inner ℝ v w =
      (h (σ, x, v, w) - h (-1 / 16, x, v, w)) + (h (-1 / 16, x, v, w) - inner ℝ v w) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## The child -/

/-- **`ForwardWindowCompactnessStatement`.** `C⁰` closeness (`forwardWindow_C0`) and the
uniform derivative bounds interpolate to convergence of every derivative on the convex box
`[-1/16, 1/8] × B̄(0, R) × B̄ × B̄ ⊇ [-1/16, 1/8] × K × B̄ × B̄`
(`eventually_norm_iteratedFDeriv_le_of_convex`). -/
theorem forwardWindowCompactness : ForwardWindowCompactnessStatement.{u} E := by
  intro hdim X T p U χ hreg hch hpast hbd hps K hK q
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
  set R := max R0 1 with hR
  have hKR : K ⊆ closedBall 0 R := hR0.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hRc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 4)) R) := isCompact_closedBall _ _
  set B := Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ
    (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
    with hBdef
  have hBK : Icc (-1 / 16 : ℝ) (1 / 8) ×ˢ (K ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊆ B :=
    prod_mono subset_rfl (prod_mono hKR subset_rfl)
  have hBconv : Convex ℝ B := (convex_Icc _ _).prod ((convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _)))
  have hBb : Bornology.IsBounded B := (isCompact_Icc.prod (hRc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))).isBounded
  have hBc : IsCompact B := isCompact_Icc.prod (hRc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hball : ball (((1 / 32 : ℝ), (0 : EuclideanSpace ℝ (Fin 4)),
      (0 : EuclideanSpace ℝ (Fin 4)), (0 : EuclideanSpace ℝ (Fin 4))) :
      ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      (3 / 32) ⊆ B := by
    rw [← ball_prod_same, ← ball_prod_same, ← ball_prod_same]
    refine prod_mono ?_ (prod_mono ?_ (prod_mono ?_ ?_))
    · rw [Real.ball_eq_Ioo]
      exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
    · exact ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith [le_max_right R0 1]))
    · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
    · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hinner : ContDiff ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => inner ℝ y.2.2.1 y.2.2.2) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hsm : ∀ᶠ i in atTop, ∀ y ∈ B, ContDiffAt ℝ ∞
      (fun y : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) =>
        rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) y -
          inner ℝ y.2.2.1 y.2.2.2) y := by
    filter_upwards [hch.2.1 _ hRc] with i hi y hy
    refine (flatDefect_contDiffOn hreg1 hch i).contDiffAt
      ((isOpen_Ioo.prod ((hch.1 i).1.prod isOpen_univ)).mem_nhds ?_)
    exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hi hy.2.1, mem_univ _⟩
  have hb : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ i in atTop, ∀ y ∈ B, ‖iteratedFDeriv ℝ k
      (fun y : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) =>
        rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) y -
          inner ℝ y.2.2.1 y.2.2.2) y‖ ≤ M := by
    intro k
    obtain ⟨C, hC⟩ := hbd _ hRc k
    obtain ⟨C', hC'⟩ := hBc.exists_bound_of_continuousOn
      (hinner.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
    refine ⟨C + C', ?_⟩
    filter_upwards [hC, hsm] with i hi hsi y hy
    have hh : ContDiffAt ℝ ∞ (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4)))) y := by
      have := (hsi y hy).add hinner.contDiffAt
      simpa only [sub_add_cancel] using this
    have e := iteratedFDeriv_sub_apply (i := k) (hh.of_le (by exact_mod_cast le_top))
      (hinner.contDiffAt.of_le (by exact_mod_cast le_top))
    have e' : iteratedFDeriv ℝ k
        (fun y : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4) =>
          rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
            (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) y -
            inner ℝ y.2.2.1 y.2.2.2) y =
        iteratedFDeriv ℝ k (rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4)))) y -
        iteratedFDeriv ℝ k (fun y : ℝ × EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => inner ℝ y.2.2.1 y.2.2.2) y :=
      e
    rw [e']
    exact (norm_sub_le _ _).trans (add_le_add (hi y hy) (hC' y hy))
  have h0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ B,
      ‖rowMetricCoord (X i).data.S.base.metric (T i) (χ i)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) y -
        inner ℝ y.2.2.1 y.2.2.2‖ ≤ ε := fun ε hε =>
    forwardWindow_C0 hdim hreg hch hpast hbd hps _ hRc ε hε
  have hall := eventually_norm_iteratedFDeriv_le_of_convex hBconv hBb (by norm_num) hball
    hsm hb h0
  intro ε hε
  have hev := (eventually_all_finite (finite_Iic q)).2 fun r _ => hall r ε hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
  exact ⟨k0, fun k hk r hr y hy => hk0 k hk r hr y (hBK hy)⟩

end Window

end RicciFlow.Bamler.Structure
