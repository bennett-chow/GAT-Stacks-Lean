/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowCaptureAssembly
import RicciFlow.Bamler.Structure.LimitRowWindowPStarDistanceFloor
import RicciFlow.Bamler.Structure.Thm1528WindowFamilyExtensionProof

/-! # The base point `L1` over the `P*` capture of its approximants

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7248–7285; Bamler, HK paper
arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1916–1925.

* `LimitRowWindowBasePStarCaptureStatement` — child: in the setting of `L1`, for every `r > 0`
  and `δ > 0` there are a time `t₀ ∈ (-a - δ, -a)`, a point `z` of the window limit at `t₀` and
  row approximants `zs k` at the same time `t₀`, converging to `z` within the window
  correspondence, such that eventually `zs k ∈ P*(xs (k + M); 2r, -2r², 2r²)` in the slab pair.
* `limitRowRegularScaleWindowBase'_of_pstarCapture` — `LimitRowRegularScaleWindowBaseStatement'`
  over the child: `limitRowWindowPStarDistance_of_regularScaleFloor'` turns the `P*` capture into
  `d_{T + t₀}(zs k, xs (k + M)) < Λ r`, and `selbrRowRadius_le_of_close` turns that, with the
  floor `r_Rm ≥ ρ` at `xs`, into `r_Rm(zs k) > ρ/4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point of the `k`-th window row as a point of the slab pair of its row. -/
abbrev lrwbSlabPoint [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {σ : ℕ → ℕ} {M : ℕ} {a₀ : ℝ} {k : ℕ}
    (w : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime) :
    (Z (φ (σ (k + M)))).slabPair.flow.SpaceTime :=
  ⟨⟨w.time, w.time.2.1.1⟩, w.point⟩

variable (E) in
/-- **Child: the `P*` capture of exact-time approximants** (Bamler III, l.7248–7285). In the
setting of `L1`, for every `r > 0` and `δ > 0` there are `t₀ ∈ (-a - δ, -a)`, a point `z` of the
window limit at `t₀` and row approximants `zs k`, all at the time `t₀`, converging to `z` within
the window correspondence, with eventually `zs k ∈ P*(xs (k + M); 2r, -2r², 2r²)` (slab pair).

*Why true.* Take `δ' ≤ δ` with `√(H_n δ') < r/2` and `δ' < r²`, and `t₀` in
`(max(a₀, -a - δ'), -a)`. Since `Var(μ_{t₀}) ≤ H_n (-a - t₀)`, averaging gives `z` at `t₀` with
`∫ d(z, ·) dμ_{t₀} ≤ √(H_n δ')`. By `Setting.exists_pointConvergesWithin_extend` there are
approximants of `z` within the window correspondence, at the time `t₀` itself in every row
(each row window contains `t₀`, as `shiftStart < a₀`). At the fixed time `b = -a - r²`
(below `t₀` and eventually below `-s_{k+M}`, and above the base time `-s_{k+M} - 2r²`), the
reproduction formula and the `W₁`-contraction of kernels give `W₁(ν_{z;b}, μ_b) ≤ √(H_n δ')`;
the kernels of `zs k` converge to `ν_{z;b}` and those of `xs (k + M)` to `μ_b` within the
correspondence, so eventually `W₁(ν_{zs k; b}, ν_{xs(k+M); b}) < r`, and by monotonicity of
`W₁` to the earlier base time `-s_{k+M} - 2r²` it stays `< 2r`. The time window of `P*` holds
eventually since `s → a` and `|t₀ + a| < r²`. -/
def LimitRowWindowBasePStarCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, (Z (φ (σ n))).RegularScaleFloor' (s n) ρ (show (Z (φ (σ n))).M from
          (xs n).point.val)) →
      ∀ (_ : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure ≤
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (-a - t))) →
        MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
          (C.reindex (Option.map σ))
          (fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
            Iio (o.elim (-a) fun n => ((xs n).time : ℝ)))
          (fun _ => inter_subset_left)
          (fun o => match o with
            | none => μ
            | some n => MetricFlow.kernelFlowFrom _ (xs n).time (xs n).point
                inter_subset_left fun _ hs => hs.2.le) ∅ →
      ∀ (a₀ : ℝ), a₀ < -a → ∀ (M : ℕ),
        (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) →
      ∀ (_ : Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
          (bamlerHn (Module.finrank ℝ E))),
      ∀ r : ℝ≥0, 0 < r → ∀ δ : ℝ, 0 < δ →
      ∃ t₀ : ℝ, -a - δ < t₀ ∧ t₀ < -a ∧
      ∃ (z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
        (zs : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime),
        (z.time : ℝ) = t₀ ∧ (∀ k, ((zs k).time : ℝ) = t₀) ∧
        (lrwcC Z φ R C σ M a₀).PointConvergesWithin (fun o => (extend z zs o).time)
          (fun o => (extend z zs o).point) (∅ ∩ Ioo a₀ 0) ∧
        ∀ᶠ k in atTop, ∃ hb : ((xs (k + M)).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ∈
            Icc (Z (φ (σ (k + M)))).shiftStart 0,
          lrwbSlabPoint (zs k) ∈ (Z (φ (σ (k + M)))).slabPair.flow.parabolicNeighborhood
            (xs (k + M)) (2 * r) (2 * r ^ 2) (2 * r ^ 2) hb

/-- **`L1` over the `P*` capture.** -/
theorem limitRowRegularScaleWindowBase'_of_pstarCapture
    (hcap : LimitRowWindowBasePStarCaptureStatement.{u} E) :
    LimitRowRegularScaleWindowBaseStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt hS
  obtain ⟨c, Λ, hc, hΛ, hPD⟩ := limitRowWindowPStarDistance_of_regularScaleFloor'.{u} (E := E)
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hD : 0 < -a - a₀ := by linarith
  -- the scale `ρ'`
  set ρ' : ℝ := min (min 1 (ρ / (4 * n))) (min ((-a - a₀) / 2) (a / 2)) with hρ'_def
  have hρ'1 : ρ' ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ'n : ρ' ≤ ρ / (4 * n) := (min_le_left _ _).trans (min_le_right _ _)
  have hρ'D : ρ' ≤ (-a - a₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'a : ρ' ≤ a / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρ'0 : 0 < ρ' :=
    lt_min (lt_min one_pos (by positivity)) (lt_min (by linarith) (by linarith))
  have hsq : ρ' ^ 2 ≤ ρ' := by nlinarith
  have hnρ' : n * ρ' ≤ ρ / 4 := by
    calc n * ρ' ≤ n * (ρ / (4 * n)) := mul_le_mul_of_nonneg_left hρ'n (by linarith)
      _ = ρ / 4 := by field_simp
  have hρ'ρ : ρ' ≤ ρ / 4 := by nlinarith
  -- the `P*` radius `r`
  set rr : ℝ := min (c * ρ) (ρ' / (16 * Λ)) with hrr_def
  have hrr0 : 0 < rr := lt_min (by positivity) (by positivity)
  set r : ℝ≥0 := Real.toNNReal rr with hr_def
  have hrcoe : (r : ℝ) = rr := Real.coe_toNNReal _ hrr0.le
  have hr0 : 0 < r := Real.toNNReal_pos.mpr hrr0
  have hrc : (r : ℝ) ≤ c * ρ := by
    rw [hrcoe]
    exact min_le_left _ _
  have hΛr : Λ * r ≤ ρ' / 16 := by
    rw [hrcoe]
    calc Λ * rr ≤ Λ * (ρ' / (16 * Λ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hΛ.le
      _ = ρ' / 16 := by field_simp
  -- the time gap `δ`
  set κ : ℝ := (ρ / 4) ^ 2 / (4 * (n ^ 2 + 1)) with hκ_def
  have hκ0 : 0 < κ := by positivity
  have hκeq : 2 * (n ^ 2 + 1) * (2 * κ) = (ρ / 2 / 2) ^ 2 := by
    rw [hκ_def]
    field_simp
    ring
  set δ : ℝ := min ((ρ' / 2) ^ 2 / 2) κ with hδ_def
  have hδ0 : 0 < δ := lt_min (by positivity) hκ0
  have hδ1 : δ ≤ (ρ' / 2) ^ 2 / 2 := min_le_left _ _
  have hδ2 : δ ≤ κ := min_le_right _ _
  -- the child
  obtain ⟨t₀, ht₁, ht₂, z, zs, hzt, hzst, hconv, hP⟩ :=
    hcap Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt hS r hr0
      δ hδ0
  have hsM : Tendsto (fun k => s (k + M)) atTop (𝓝 a) := hs.comp (tendsto_add_atTop_nat M)
  have hsev : ∀ᶠ k in atTop, |s (k + M) - a| < κ := by
    filter_upwards [(Metric.tendsto_nhds.mp hsM) κ hκ0] with k hk
    rwa [Real.dist_eq] at hk
  have hq4 : (ρ' / 2) ^ 2 = ρ' ^ 2 / 4 := by ring
  refine ⟨ρ', ρ / 4, t₀, hρ'0, by linarith, hnρ', by linarith, by linarith, ht₂,
    by nlinarith, z, zs, hzt, hconv, ?_, ?_⟩
  · filter_upwards [hP, hsev] with k ⟨hb, hq⟩ hk
    have hd := hPD Y (Z (φ (σ (k + M)))) (s (k + M)) ρ (xs (k + M)) (lrwbSlabPoint (zs k)) r hρ
      (hxt (k + M)) (hxf (k + M)) hrc hb hq
    have hd' : riemannianEDistOf ((Z ((φ ∘ σ) (k + M))).S.base.metric
        ((Z ((φ ∘ σ) (k + M))).T + ((zs k).time : ℝ))) (zs k).point.val
        (xs (k + M)).point.val < ENNReal.ofReal (ρ / 2 / 2) :=
      hd.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have habs : |((xs (k + M)).time : ℝ) - (zs k).time| ≤ 2 * κ := by
      rw [hxt (k + M), hzst k]
      rw [abs_lt] at hk
      rw [abs_le]
      constructor <;> linarith
    have htime : 2 * (n ^ 2 + 1) * |((xs (k + M)).time : ℝ) - (zs k).time| ≤
        (ρ / 2 / 2) ^ 2 := by
      rw [← hκeq]
      gcongr
    have hcl := (selbrRowRadius_le_of_close Z ((φ ∘ σ) (k + M)) (zs k).point.val
      (xs (k + M)).point.val (zs k).time.2.1.1 (xs (k + M)).time.2 (half_pos hρ) hd'
      htime).2
    have hfl : ENNReal.ofReal ρ ≤ selbrRowRadius Z ((φ ∘ σ) (k + M)) (xs (k + M)).point.val
        ((xs (k + M)).time : ℝ) := by
      have h := (hxf (k + M)).1
      unfold selbrRowRadius
      rw [hxt (k + M), ← sub_eq_add_neg]
      exact h
    by_contra hcon
    rw [not_lt] at hcon
    have h3 : ENNReal.ofReal ρ ≤ ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 2) :=
      hfl.trans (hcl.trans (by gcongr))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
    linarith
  · filter_upwards [hP] with k ⟨hb, hq⟩
    have hd := hPD Y (Z (φ (σ (k + M)))) (s (k + M)) ρ (xs (k + M)) (lrwbSlabPoint (zs k)) r hρ
      (hxt (k + M)) (hxf (k + M)) hrc hb hq
    have hd' : riemannianEDistOf ((Z (φ (σ (k + M)))).S.base.metric
        ((Z (φ (σ (k + M)))).T + ((zs k).time : ℝ)))
        (show (Z (φ (σ (k + M)))).M from (zs k).point.val)
        (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val) < ENNReal.ofReal (Λ * r) := hd
    have hT : (Z (φ (σ (k + M)))).T + ((zs k).time : ℝ) = (Z (φ (σ (k + M)))).T + t₀ := by
      rw [hzst k]
    rw [hT] at hd'
    exact hd'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))

end RicciFlow.Bamler.Structure
