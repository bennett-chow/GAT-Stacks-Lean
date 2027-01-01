/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ScalarChartThm931Proof
import RicciFlow.Bamler.Structure.CodimTwoWindowCapturePrime
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! # Theorem 15.69, (Sc-i-w): weights on a chart slice, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613); Bamler II
(arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31 (`Thm_smooth_convergence`,
l.5430–5445, (a)) and Theorem 9.12(f).

`Thm1569ChartSliceWeightsStatement` (`Thm1569ScalarChartThm931Proof.lean:124`, frozen) is closed
here (`thm1569ChartSliceWeights_of_children`) with the weights
`wₖ(p) = ofReal(v_k(ψₖ p)) · 1_{Uₖ'}(p) · Jₖ(p)` (`0` while `T_k + s` precedes the row start),
`v_k = K^k(p_k, T_k; ·, T_k + s)`, `Uₖ' = thm1569ChartSliceDomain D c hs k`,
`Jₖ = thm1569ChartSliceJacobian D c hs k` the Riemannian Jacobian of `ψₖ`, over three children:

* (w1) `Thm1569ChartSliceDensityLimitStatement`: `v^∞ = K(x₀; ·)` on chart slices;
* (w2) `Thm1569ChartSliceJacobianTendstoStatement`: `Jₖ(p) → 1`;
* (w3) `Thm1569ChartSliceJacobianMapStatement`: `1_{Uₖ'} Jₖ` is measurable and
  `ψₖ_*(1_{Uₖ'} Jₖ dg_s) ≤ dg_k(T_k + s)` (change of variables).

Proved here: the push-forward bound with a density (`map_withDensity_comp_mul_le`), the
measurability of the row kernel slice (`measurable_limitRow_kernel_slice`) and the glue.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## Generic: push-forward of a weighted density -/

/-- **Push-forward with a density.** If `ψ_*(J dμ) ≤ ν`, then `ψ_*((F ∘ ψ) J dμ) ≤ F dν`. -/
theorem map_withDensity_comp_mul_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {ψ : α → β} {J : α → ℝ≥0∞} {F : β → ℝ≥0∞}
    (hψ : Measurable ψ) (hJ : Measurable J) (hF : Measurable F)
    (hle : (μ.withDensity J).map ψ ≤ ν) :
    (μ.withDensity fun x => F (ψ x) * J x).map ψ ≤ ν.withDensity F := by
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.map_apply hψ hA, withDensity_apply _ (hψ hA), withDensity_apply _ hA,
    ← lintegral_indicator (hψ hA), ← lintegral_indicator hA]
  calc ∫⁻ x, (ψ ⁻¹' A).indicator (fun x => F (ψ x) * J x) x ∂μ
      = ∫⁻ x, A.indicator F (ψ x) * J x ∂μ := by
        refine lintegral_congr fun x => ?_
        by_cases hx : ψ x ∈ A
        · simp [hx, Set.indicator_of_mem, Set.mem_preimage]
        · simp [hx, Set.indicator_of_notMem, Set.mem_preimage]
    _ ≤ ∫⁻ y, A.indicator F y ∂ν :=
        lintegral_comp_mul_le_of_map_withDensity_le hψ hJ (hF.indicator hA) hle

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **The row kernel slice is measurable** once `T + s` lies in the row's slab before `T`. -/
theorem measurable_limitRow_kernel_slice [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z' : LimitRow.{u} E Y) {s : ℝ} (hss : Z'.shiftStart < s) (hs : s < 0) :
    Measurable fun y : Z'.M => Z'.K Z'.p Z'.T y (Z'.T + s) := by
  have hK := Z'.kernel _ _ Z'.start_lt Z'.window
  have hc := (hK.smooth.contMDiff_earlier le_rfl Z'.p).continuousOn
  have hf : Continuous (fun y : Z'.M => ((Z'.T + s, y) : ℝ × Z'.M)) := by fun_prop
  have hss' := Z'.shiftStart_eq
  exact (hc.comp_continuous hf fun y => ⟨⟨by linarith, by linarith⟩, mem_univ _⟩).measurable

/-! ## The Jacobian of the chart slice maps -/

section Jacobian

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **The Riemannian Jacobian of `ψₖ = D.map k ∘ c(·, s)`** relative to `g_s` and `g_k(T_k + s)`:
`√(det(ψₖ^* g_k)/det g_s)` at `p`, both Gram matrices read in the chart `chartAt p` (the ratio
does not depend on the chart). -/
def thm1569ChartSliceJacobian (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times) (k : ℕ) (p : c.Carrier) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt
    ((Matrix.of fun i j : Fin c.dim => rowSliceMetricCoord
        ((Z (φ k)).S.base.metric ((Z (φ k)).T + s))
        (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩)))
        (chartAt (EuclideanSpace ℝ (Fin c.dim)) p)
        (chartAt (EuclideanSpace ℝ (Fin c.dim)) p p, EuclideanSpace.single i 1,
          EuclideanSpace.single j 1)).det /
      (Matrix.of fun i j : Fin c.dim => sliceMetricCoord (c.metric s)
        (chartAt (EuclideanSpace ℝ (Fin c.dim)) p)
        (chartAt (EuclideanSpace ℝ (Fin c.dim)) p p, EuclideanSpace.single i 1,
          EuclideanSpace.single j 1)).det))

end Jacobian

/-! ## Children -/

variable (E) in
/-- **(w1) The limit density is the limit kernel on chart slices.** For glued maps `D` of
Theorem 9.31 on a window `(a, 0)`, `x₀` at time `0`, a regular chart `c` and a relatively open
chart time `s ∈ (a, 0)`: `v^∞(c(p, s)) = K(x₀; c(p, s))` for every chart point `p`.

*Source:* Bamler II Theorem 9.12(f) (`dν_{x₀;s} = K(x₀; ·) dg_s` on `ℛ_s`) and the density clause
of Theorem 9.31 (`D.density_eq`).
*Why true.* `D.density_eq` and Theorem 9.12(f) give two densities of the chart pull-back of
`ν^∞_s` w.r.t. `dg_s` (`R.conjugate` is the kernel at the singleton slice `{x₀}`,
`R.HasSingletonSlice 0` from `IsLimitRowSlabLimit`); both are continuous on the chart slice
(`D.density_joint`, `thm1569ChartKernel_contMDiff`), `dg_s` charges open sets, so their `ofReal`
agree everywhere, and `K(x₀; ·) > 0` (`thm1569ChartKernel_pos`) removes the `ofReal`.
*Size:* 60–100 lines. -/
def Thm1569ChartSliceDensityLimitStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
        ∀ p : c.Carrier, D.densityLimit (c.toSpaceTime (p, ⟨s, hs.1⟩)) =
          thm1569ChartKernel R.flow x₀ c hs.1 p

variable (E) in
/-- **(w2) The Jacobian of the chart slice maps tends to `1`.** For glued maps `D` of
Theorem 9.31 on a window `(a, 0)`, a regular chart `c` and a relatively open chart time
`s ∈ (a, 0)`: `Jₖ(p) → 1` for every chart point `p`.

*Source:* Bamler II Theorem 9.31 (a) (`ψₖ^* g_k → g` in `C^∞_loc(ℛ*)`).
*Why true.* `c(p, s) ∈ ℛ ⊆ ℛ*` (`mem_limitRowStar_of_regularStar`, `limitRowRegularStar`), so
`D.slice_metric` with `c' = chartAt p` (in the atlas), `K = {c' p}` and order `0` gives
entrywise convergence of the Gram matrix of `ψₖ^* g_k` at `c' p` to that of `g_s` (the basis
vectors lie in the unit ball); `det` is continuous and the limit `det` is positive (`g_s`
positive definite, `d(c'⁻¹)` invertible on `c'.target`), so the ratio tends to `1`, and
`√` and `ofReal` are continuous.
*Size:* 60–90 lines. -/
def Thm1569ChartSliceJacobianTendstoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
        ∀ p : c.Carrier,
          Tendsto (fun k => thm1569ChartSliceJacobian D c hs.1 k p) atTop (𝓝 1)

variable (E) in
/-- **(w3) Change of variables for the chart slice maps.** For glued maps `D` of Theorem 9.31 on
a window `(a, 0)`, a regular chart `c` and a relatively open chart time `s ∈ (a, 0)`, for every
`k`: `1_{Uₖ'} Jₖ` is measurable and `ψₖ_*(1_{Uₖ'} Jₖ dg_s) ≤ dg_k(T_k + s)`.

*Source:* Bamler II Theorem 9.31 (`ψₖ` a diffeomorphism of `U_k ∩ {t = s}` onto its image).
*Why true.* If `Uₖ'` is empty both sides are trivial. Otherwise `c.dim = dim E`
(`D.dim_eq`, `D.domain_subset`), `ψₖ = D.map k ∘ c(·, s)` on the open set `Uₖ'` is smooth
(`D.slice_smooth`) and injective (`D.injOn`, `c.toSpaceTime` injective). The ratio of Gram
determinants is chart independent, so `Jₖ` is continuous on `Uₖ'` (hence `1_{Uₖ'} Jₖ`
measurable). In charts of `c.Carrier` and of `M_k` (`riemannianVolumeMeasure` is
`√det g dz` there) the change of variables for injective `C¹` maps
(`lintegral_image_eq_lintegral_abs_det_fderiv_mul`) gives
`ψₖ_*(1_{Uₖ'} Jₖ dg_s) = dg_k(T_k + s)|_{ψₖ(Uₖ')} ≤ dg_k(T_k + s)`.
*Size:* 100–160 lines; next split: (w3a) chart independence and continuity of `Jₖ` on `Uₖ'`,
(w3b) the generic Riemannian change of variables for an injective smooth map of equal
dimension. -/
def Thm1569ChartSliceJacobianMapStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat),
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
        ∀ k : ℕ,
          Measurable ((thm1569ChartSliceDomain D c hs.1 k).indicator
            (thm1569ChartSliceJacobian D c hs.1 k)) ∧
          Measure.map (thm1569ChartSliceMap D c hs.1 k)
              ((riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
                ((thm1569ChartSliceDomain D c hs.1 k).indicator
                  (thm1569ChartSliceJacobian D c hs.1 k))) ≤
            riemannianVolumeMeasure 𝓘(ℝ, E) (Z (φ k)).M
              ((Z (φ k)).S.base.metric ((Z (φ k)).T + s))

/-! ## The glue -/

open scoped Classical in
/-- **(Sc-i-w) `Thm1569ChartSliceWeightsStatement`** over (w1), (w2), (w3), with
`wₖ = ofReal(v_k ∘ ψₖ) · 1_{Uₖ'} Jₖ` once `T_k + s` is a row time, `0` before. -/
theorem thm1569ChartSliceWeights_of_children
    (h1 : Thm1569ChartSliceDensityLimitStatement.{u} E)
    (h2 : Thm1569ChartSliceJacobianTendstoStatement.{u} E)
    (h3 : Thm1569ChartSliceJacobianMapStatement.{u} E) :
    Thm1569ChartSliceWeightsStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hM hS hI hIn hcompat D x₀ hx₀ c s hs hsw
  set J : ℕ → c.Carrier → ℝ≥0∞ := fun k =>
    (thm1569ChartSliceDomain D c hs.1 k).indicator (thm1569ChartSliceJacobian D c hs.1 k)
  have hJm : ∀ k, Measurable (J k) := fun k =>
    (h3 Y Z htol φ R C hZ a M hM hS hI hIn hcompat D c s hs hsw k).1
  have hψ := measurable_thm1569ChartSliceMap D c hs.1
  -- eventually `T_k + s` is a row time
  have hev : ∀ᶠ k in atTop, (Z (φ k)).shiftStart < s := by
    refine eventually_atTop.2 ⟨M, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (hM j).trans hsw.1
  refine ⟨fun k p => if (Z (φ k)).shiftStart < s then
    ENNReal.ofReal ((Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (thm1569ChartSliceMap D c hs.1 k p)
      ((Z (φ k)).T + s)) * J k p else 0, fun k => ?_, fun p => ?_, ?_⟩
  · -- measurability
    by_cases hk : (Z (φ k)).shiftStart < s
    · simp only [hk, ↓reduceIte]
      exact (ENNReal.measurable_ofReal.comp
        ((measurable_limitRow_kernel_slice (Z (φ k)) hk hsw.2).comp (hψ k))).mul (hJm k)
    · simp only [hk, ↓reduceIte]
      exact measurable_const
  · -- pointwise convergence
    set x : R.flow.SpaceTime := c.toSpaceTime (p, ⟨s, hs.1⟩)
    have hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
      mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hZ hS hI hIn hcompat
        (c.isRegularPoint (p, ⟨s, hs.1⟩) hs.2) hsw
    have hxs : {x} ⊆ limitRowStar Z φ R C M a hI hIn hcompat := singleton_subset_iff.2 hx
    have hdom := D.exhausts {x} isCompact_singleton hxs
    have hv : Tendsto (fun k => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (D.map k x)
        ((Z (φ k)).T + s)) atTop (𝓝 (D.densityLimit x)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [D.density_tendsto {x} isCompact_singleton hxs ε hε] with k hk
      rw [Real.dist_eq]
      exact hk x (mem_singleton x)
    have hlim1 : D.densityLimit x = thm1569ChartKernel R.flow x₀ c hs.1 p :=
      h1 Y Z htol φ R C hZ a M hM hS hI hIn hcompat D x₀ hx₀ c s hs hsw p
    have hJ1 : Tendsto (fun k => J k p) atTop (𝓝 1) := by
      refine (h2 Y Z htol φ R C hZ a M hM hS hI hIn hcompat D c s hs hsw p).congr' ?_
      filter_upwards [hdom] with k hk
      have hpk : p ∈ thm1569ChartSliceDomain D c hs.1 k :=
        (singleton_subset_iff.1 hk : x ∈ D.domain k)
      exact (Set.indicator_of_mem hpk _).symm
    have hprod := ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.tendsto _).comp hv)
      (Or.inr ENNReal.one_ne_top) hJ1 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_one, Function.comp_def, hlim1] at hprod
    refine hprod.congr' ?_
    filter_upwards [hdom, hev] with k hk hks
    have hpk : p ∈ thm1569ChartSliceDomain D c hs.1 k :=
      (singleton_subset_iff.1 hk : x ∈ D.domain k)
    have hmap : thm1569ChartSliceMap D c hs.1 k p = D.map k x :=
      Set.piecewise_eq_of_mem _ _ _ hpk
    simp only [hks, ↓reduceIte, hmap]
  · -- the push-forward bound
    filter_upwards [hev] with k hk
    have hle := (h3 Y Z htol φ R C hZ a M hM hS hI hIn hcompat D c s hs hsw k).2
    have hlt : (Z (φ k)).T - -s < (Z (φ k)).T := by linarith [hsw.2]
    rw [conjugateKernelMeasure_of_lt _ _ hlt, sub_neg_eq_add]
    simp only [hk, ↓reduceIte]
    have key := map_withDensity_comp_mul_le (hψ k) (hJm k)
      (ENNReal.measurable_ofReal.comp (measurable_limitRow_kernel_slice (Z (φ k)) hk hsw.2))
      hle
    exact key

end RicciFlow.Bamler.Structure
