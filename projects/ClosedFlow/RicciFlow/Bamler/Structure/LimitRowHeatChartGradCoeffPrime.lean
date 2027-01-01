/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartCoordCoeffBoundJetProof

/-! # Moving-chart coefficients on a window `(w, 0)`: smoothness, bounds, ellipticity (primed)

Add-only primed copy of `LimitRowHeatChartGradCoeffProof.lean` for glued maps
`Dg : LimitRowSpacetimeMapsAlong' …` (the original takes `LimitRowSpacetimeMapsAlong'' …`); every
`lrhcg_*` lemma is renamed `lrhcg_*_prime`. No `point_tendsto` is read.

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`.

Lane A proved the chart coefficient package for glued maps `Dg` on the window `(-1, 0)`
(`centredChartCoordCoeffSmooth`, `centredChartCoordCoeffBound`, `centredChartCoordElliptic`).
Here the same proofs are run for glued maps `Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w …`
on an arbitrary window `(w, 0)`. The only place where the window enters numerically is the
regular slab of the rows: the row time `Tᵢ + s`, `s ∈ (w, 0)`, lies in
`(Tᵢ - tolᵢ⁻¹, Tᵢ)` once `shiftStartᵢ < w`, which is assumed for the rows in question.

* `lrhcg_coeffSmooth_prime`: `A = G⁻¹`, `b` are smooth at domain points with `det G ≠ 0`;
* `lrhcg_elliptic_prime`: eventual uniform ellipticity of `A` on compacta;
* `lrhcg_coeffBound_prime`: eventual `C^r` bounds of `A`, `b` on compacta (through the generic
  `centredChartCoordCoeffAlgebra`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Window

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}

/-! ## Smoothness of the coefficients -/

/-- **The read is smooth and the row time regular at a good chart point** (window `(w, 0)`). -/
theorem lrhcg_read_setup_prime (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx₀ : x₀ ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) ∈ Dg.domain i) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (Dg.map i) (Z (φ i)).p c ch) (x₀.2, x₀.1) ∧
      (Z (φ i)).T + x₀.2 ∈ Ioo (splittingStart (Z (φ i)).T (Z (φ i)).tolerance 1) (Z (φ i)).T := by
  have hIcc : x₀.2 ∈ Icc a b := Ioo_subset_Icc_self hx₀.2
  have hint : x₀.2 ∈ interior c.times := hsub hIcc
  have hreg : ((x₀.2, x₀.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      lrstChartRegion₀ c ch (Dg.domain i) := by
    refine ⟨hint, hx₀.1, fun h => ?_⟩
    have he : stChartWindowTime c hab hsub x₀.2 = ⟨x₀.2, h⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hIcc)
    rw [show stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) =
      c.toSpaceTime (ch.symm x₀.1, ⟨x₀.2, h⟩) from
        congrArg (fun t => c.toSpaceTime (ch.symm x₀.1, t)) he] at hD
    exact hD
  have hO : IsOpen (lrstChartRegion₀ c ch (Dg.domain i)) :=
    isOpen_lrstChartRegion₀ c ch (Dg.domain_open i)
  refine ⟨(Dg.joint_smooth c i ch hch).contMDiffAt (hO.mem_nhds hreg), ?_⟩
  have hσ : x₀.2 ∈ Ioo w 0 := hwin hIcc
  have he := (Z (φ i)).shiftStart_eq
  exact mem_Ioo.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- **The metric entries are smooth at a good chart point** (window `(w, 0)`). -/
theorem lrhcg_metric_contDiffAt_prime
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx₀ : x₀ ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) ∈ Dg.domain i) (k l : Fin c.dim) :
    ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ Dg.map c ch i x k l) x₀ := by
  obtain ⟨hF, htime⟩ := lrhcg_read_setup_prime Dg c hab hsub hwin hch i hst hx₀ hD
  have hint : x₀.2 ∈ interior c.times := hsub (Ioo_subset_Icc_self hx₀.2)
  have hB := contDiffAt_pullbackMetricCoefficients_partial
    (Z (φ i)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ i)).regularSlab (Z (φ i)).T hF htime
  have hcomp := ((hB.comp x₀ (contDiff_snd.prodMk contDiff_fst).contDiffAt).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single k (1 : ℝ)))).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single l (1 : ℝ)))
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y : EuclideanSpace ℝ (Fin c.dim) × ℝ in 𝓝 x₀, y.2 ∈ interior c.times :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
  filter_upwards [hev] with y hy
  have hy' : y.2 ∈ c.times := interior_subset hy
  simp only [ccpMetric, Matrix.of_apply, lrstRowMetricCoord, hy', ↓reduceDIte,
    Function.comp_apply, pullbackMetricCoefficients_apply, lrstRead_slice_eq _ _ c ch hy']
  rfl

/-- **The time coefficients are smooth at a good chart point** (window `(w, 0)`). -/
theorem lrhcg_time_contDiffAt_prime
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx₀ : x₀ ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) ∈ Dg.domain i) (m : Fin c.dim) :
    ContDiffAt ℝ ∞ (fun x => ccpTime Z φ Dg.map c ch i x m) x₀ := by
  obtain ⟨hF, htime⟩ := lrhcg_read_setup_prime Dg c hab hsub hwin hch i hst hx₀ hD
  have hB := ccps_contDiffAt_timeCoefficients
    (Z (φ i)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ i)).regularSlab (Z (φ i)).T hF htime
  exact ((hB.comp x₀ (contDiff_snd.prodMk contDiff_fst).contDiffAt).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single m (1 : ℝ)))

/-- **The coefficients `A = G⁻¹` and `b` are smooth where `det G ≠ 0`** (window `(w, 0)`; as
`centredChartCoordCoeffSmooth`). -/
theorem lrhcg_coeffSmooth_prime (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i)
    (hdet : (ccpMetric Z φ Dg.map c ch i x).det ≠ 0) :
    (∀ k l, ContDiffAt ℝ ∞ (ccpA Z φ Dg.map c ch i k l) x) ∧
      ∀ k, ContDiffAt ℝ ∞ (ccpB Z φ Dg.map c ch i k) x := by
  have hG : ∀ k l, ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ Dg.map c ch i x k l) x :=
    lrhcg_metric_contDiffAt_prime Dg c hab hsub hwin hch i hst hx hD
  have hA : ∀ k l, ContDiffAt ℝ ∞ (ccpA Z φ Dg.map c ch i k l) x := fun k l =>
    ccps_contDiffAt_inv (fun x => ccpMetric Z φ Dg.map c ch i x) hG hdet k l
  have hdG : ∀ l a' b', ContDiffAt ℝ ∞ (fun x => ccpMetricDeriv Z φ Dg.map c ch i x l a' b') x :=
    fun l a' b' => ((hG a' b').fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((EuclideanSpace.single l (1 : ℝ), (0 : ℝ)) :
        EuclideanSpace ℝ (Fin c.dim) × ℝ)))
  have hΓ : ∀ k a' b', ContDiffAt ℝ ∞
      (fun x => ccpChristoffel Z φ Dg.map c ch i x k a' b') x := by
    intro k a' b'
    simp only [ccpChristoffel]
    refine ContDiffAt.sum fun m _ => ?_
    exact (hA k m).mul ((((hdG a' b' m).add (hdG b' a' m)).sub (hdG m a' b')).div_const 2)
  have hτ : ∀ m, ContDiffAt ℝ ∞ (fun x => ccpTime Z φ Dg.map c ch i x m) x :=
    lrhcg_time_contDiffAt_prime Dg c hab hsub hwin hch i hst hx hD
  refine ⟨hA, fun k => ?_⟩
  change ContDiffAt ℝ ∞ (fun x => ccpB Z φ Dg.map c ch i k x) x
  simp only [ccpB]
  refine ((ContDiffAt.sum fun a' _ => ContDiffAt.sum fun b' _ => ?_).neg).add
    (ContDiffAt.sum fun m _ => (hA k m).mul (hτ m))
  exact (hA a' b').mul (hΓ k a' b')

/-! ## Joint smoothness of the reads on chart regions -/

/-- On the chart region over `U_n` the read is smooth and the row time regular
(window `(w, 0)`). -/
theorem lrhcg_region_setup_prime (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (n : ℕ)
    (hst : (Z (φ n)).shiftStart < w)
    {p : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hp : p ∈ lrstChartRegion₀ c ch (Dg.domain n)) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (Dg.map n) (Z (φ n)).p c ch) p ∧
      (Z (φ n)).T + p.1 ∈ Ioo (splittingStart (Z (φ n)).T (Z (φ n)).tolerance 1) (Z (φ n)).T := by
  have hO := isOpen_lrstChartRegion₀ c ch (Dg.domain_open n)
  refine ⟨(Dg.joint_smooth c n ch hch _ hp).contMDiffAt (hO.mem_nhds hp), ?_⟩
  have hσ : p.1 ∈ Ioo w 0 := by
    obtain ⟨hsw, -⟩ := Dg.domain_subset n (hp.2.2 (interior_subset hp.1))
    simpa only [RegularChart.toSpaceTime_time] using hsw
  have he := (Z (φ n)).shiftStart_eq
  exact mem_Ioo.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- **The row metric reads are jointly smooth on the chart region over `U_n`.** -/
theorem lrhcg_rowMetric_contDiffAt_prime
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (n : ℕ)
    (hst : (Z (φ n)).shiftStart < w)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)}
    (hq : q ∈ lrstChartRegion c ch (Dg.domain n)) :
    ContDiffAt ℝ ∞ (lrstRowMetricCoord (Z (φ n)).S.base.metric (Z (φ n)).T (Dg.map n) c ch) q := by
  obtain ⟨hF, htime⟩ := lrhcg_region_setup_prime Dg c hch n hst (p := (q.1, q.2.1)) hq
  have hB := contDiffAt_pullbackMetricCoefficients_partial
    (Z (φ n)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ n)).regularSlab (Z (φ n)).T hF htime
  have hcomp := ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    ).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) in 𝓝 q, x.1 ∈ interior c.times :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq.1)
  filter_upwards [hev] with x hx
  have hx' : x.1 ∈ c.times := interior_subset hx
  simp only [lrstRowMetricCoord, hx', ↓reduceDIte, Function.comp_apply,
    pullbackMetricCoefficients_apply, lrstRead_slice_eq _ _ c ch hx']
  rfl

/-- **The row time reads are jointly smooth on the chart region over `U_n`.** -/
theorem lrhcg_rowTime_contDiffAt_prime
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (n : ℕ)
    (hst : (Z (φ n)).shiftStart < w)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)}
    (hq : q ∈ lrstChartRegion c ch (Dg.domain n)) :
    ContDiffAt ℝ ∞
      (lrstTimeCoord (Z (φ n)).S.base.metric (Z (φ n)).T (Dg.map n) (Z (φ n)).p c ch) q := by
  obtain ⟨hF, htime⟩ := lrhcg_region_setup_prime Dg c hch n hst (p := (q.1, q.2.1)) hq
  have hB := ccps_contDiffAt_timeCoefficients
    (Z (φ n)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ n)).regularSlab (Z (φ n)).T hF htime
  exact ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).clm_apply (contDiff_snd.comp contDiff_snd).contDiffAt

/-! ## Window points lie in `ℛ*` -/

/-- **Chart window points lie in `ℛ*`** (`ℛ ⊆ ℛ*`, `limitRowRegularStar`). -/
theorem lrhcg_mem_star_prime (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0) (q : c.Carrier) (s : ℝ) :
    stChartWindowPoint c hab hsub (q, s) ∈ limitRowStar Z φ R C M w hI hIn hcompat := by
  have ht := (projIcc a b hab s).2
  exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
    (c.isRegularPoint (q, stChartWindowTime c hab hsub s)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub ht)))) (hwin ht)

/-- The chart region points over `ℛ*` at the points of `ch.target × (a, b)`. -/
theorem lrhcg_mem_region_star_prime (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (c : R.flow.RegularChart) {a b : ℝ} (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (v w' : EuclideanSpace ℝ (Fin c.dim)) :
    ((x.2, x.1, v, w') : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) ∈
      lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat) := by
  have hIcc : x.2 ∈ Icc a b := Ioo_subset_Icc_self hx.2
  refine ⟨hsub hIcc, hx.1, fun h => ?_⟩
  exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
    (c.isRegularPoint (ch.symm x.1, ⟨x.2, h⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub hIcc)))) (hwin hIcc)

/-! ## Ellipticity -/

/-- **Eventual uniform ellipticity of `A = G⁻¹` on compacta** (window `(w, 0)`; the proof of
`centredChartCoordElliptic`). -/
theorem lrhcg_elliptic_prime (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ch.target ×ˢ Ioo a b) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop, ∀ x ∈ K, ∀ ξ : Fin c.dim → ℝ,
      lam * ∑ k, ξ k ^ 2 ≤ ∑ k, ∑ l, ccpA Z φ Dg.map c ch i k l x * ξ k * ξ l := by
  classical
  have hreg : ∀ x ∈ K, ∀ v w' : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v, w') : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat) := fun x hx v w' =>
    lrhcg_mem_region_star_prime htol hlim hS c hsub hwin (hKU hx) v w'
  -- the limit Gram entries
  let Ginf : EuclideanSpace ℝ (Fin c.dim) × ℝ → Fin c.dim → Fin c.dim → ℝ := fun x k l =>
    lrstChartMetricCoord c ch (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
  have hGc : ∀ k l, ContinuousOn (fun x => Ginf x k l) K := by
    intro k l x hx
    have hx' := hKU hx
    have hca := lrgt_contDiffAt_chartMetricCoord c hch
      (x := (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)))
      (hsub (Ioo_subset_Icc_self hx'.2)) hx'.1
    let fk : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ))
    have hf : Continuous fk := by fun_prop
    exact (ContinuousAt.comp (f := fk) hca.continuousAt hf.continuousAt).continuousWithinAt
  obtain ⟨C0, hC0⟩ : ∃ C0, ∀ x ∈ K, ∀ k l, |Ginf x k l| ≤ C0 := by
    have hc : ContinuousOn (fun x => Ginf x) K :=
      continuousOn_pi.2 fun k => continuousOn_pi.2 fun l => hGc k l
    obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨C0, fun x hx k l => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (Ginf x k) l).trans ((norm_le_pi_norm (Ginf x) k).trans (hC0 x hx))
  -- the positive lower bound of the limit quadratic form on `K`
  set S : Set (Fin c.dim → ℝ) := {η | ∑ k, η k ^ 2 = 1} with hSdef
  have hcont : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin c.dim) × ℝ) × (Fin c.dim → ℝ) =>
      ∑ k, ∑ l, p.2 k * Ginf p.1 k l * p.2 l) (K ×ˢ S) := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
    refine (((continuous_apply k).comp continuous_snd).continuousOn.mul ?_).mul
      ((continuous_apply l).comp continuous_snd).continuousOn
    exact (hGc k l).comp continuousOn_fst fun p hp => hp.1
  have hposK : ∀ p ∈ K ×ˢ S, (0 : ℝ) < ∑ k, ∑ l, p.2 k * Ginf p.1 k l * p.2 l := by
    rintro ⟨x, η⟩ ⟨hx, hη⟩
    have hxt : x.1 ∈ ch.target := (hKU hx).1
    have hinj : Function.Injective (mfderiv (𝓡 c.dim) (𝓡 c.dim) ch.symm x.1) :=
      (mdifferentiable_of_mem_atlas (I := 𝓡 c.dim) hch).symm.mfderiv_injective
        (by simpa using hxt)
    have hq := lrgcsp_gram_quad ((c.metric x.2).inner (ch.symm x.1))
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) ch.symm x.1) (fun k => EuclideanSpace.single k (1 : ℝ)) η
    have hv : (∑ k, η k • EuclideanSpace.single k (1 : ℝ)) ≠ 0 := by
      intro h0
      have hz : ∀ k, η k = 0 := Fintype.linearIndependent_iff.1
        (EuclideanSpace.basisFun (Fin c.dim) ℝ).toBasis.linearIndependent η
        (by simpa [EuclideanSpace.basisFun_apply] using h0)
      have hη' : ∑ k, η k ^ 2 = 1 := hη
      simp [hz] at hη'
    have hLv : mfderiv (𝓡 c.dim) (𝓡 c.dim) ch.symm x.1
        (∑ k, η k • EuclideanSpace.single k (1 : ℝ)) ≠ 0 := fun h0 =>
      hv (hinj (h0.trans (map_zero _).symm))
    have hpos := (c.metric x.2).pos (ch.symm x.1) _ hLv
    simp only [Ginf, lrstChartMetricCoord]
    rw [hq]
    exact hpos
  obtain ⟨m, hm, hmle⟩ := ((hK.prod (ccpe_isCompact_sphere c.dim))).exists_forall_le' hcont hposK
  have hlowinf : ∀ x ∈ K, ∀ η : Fin c.dim → ℝ,
      m * ∑ k, η k ^ 2 ≤ ∑ k, ∑ l, η k * Ginf x k l * η l := fun x hx η =>
    ccpe_quad_lower_of_sphere (Ginf x) (fun η hη => hmle (x, η) ⟨hx, hη⟩) η
  -- uniform closeness of the entries
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = m / (2 * ((c.dim : ℝ) + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεd : ε * c.dim ≤ m / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hclose : ∀ᶠ i in atTop, ∀ k l, ∀ x ∈ K,
      |ccpMetric Z φ Dg.map c ch i x k l - Ginf x k l| ≤ ε := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    let f : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
    have hf : Continuous f := by fun_prop
    obtain ⟨k0, hk0⟩ := Dg.joint_metric c ch hch (f '' K) (hK.image hf)
      (by rintro _ ⟨x, hx, rfl⟩; exact hreg x hx _ _) 0 ε hε
    refine eventually_atTop.2 ⟨k0, fun i hi x hx => ?_⟩
    have h0 := hk0 i hi 0 le_rfl (f x) (mem_image_of_mem f hx)
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0
  refine ⟨m / 2 / ((c.dim : ℝ) ^ 2 * (|C0| + ε) ^ 2 + 1), by positivity, ?_⟩
  filter_upwards [hclose] with i hi x hx ξ
  have hlowi : ∀ η : Fin c.dim → ℝ, m / 2 * ∑ k, η k ^ 2 ≤
      ∑ k, ∑ l, η k * ccpMetric Z φ Dg.map c ch i x k l * η l := by
    intro η
    have h1 := ccpe_quad_perturb (ccpMetric Z φ Dg.map c ch i x) (Ginf x) hε.le
      (fun k l => hi k l x hx) η
    have h2 := hlowinf x hx η
    have h4 : 0 ≤ ∑ k, η k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hεd h4]
  have hent : ∀ k l, |ccpMetric Z φ Dg.map c ch i x k l| ≤ |C0| + ε := by
    intro k l
    have h1 := hi k l x hx
    have h2 := hC0 x hx k l
    have h3 := abs_sub_abs_le_abs_sub (ccpMetric Z φ Dg.map c ch i x k l) (Ginf x k l)
    linarith [le_abs_self C0]
  exact ccpe_inv_quad_lower (ccpMetric Z φ Dg.map c ch i x) (by positivity) hlowi hent ξ

/-! ## A compact set of metric matrices -/

/-- **Eventually `Gᵢ(K)` lies in a fixed compact set of invertible matrices** (window `(w, 0)`;
the proof of `centredChartCoordMetricCompact`). -/
theorem lrhcg_metricCompact_prime (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ch.target ×ˢ Ioo a b) :
    ∃ L : Set (Matrix (Fin c.dim) (Fin c.dim) ℝ), IsCompact L ∧ (∀ G ∈ L, G.det ≠ 0) ∧
      ∀ᶠ i in atTop, ∀ x ∈ K, ccpMetric Z φ Dg.map c ch i x ∈ L := by
  classical
  have hreg : ∀ x ∈ K, ∀ v w' : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v, w') : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat) := fun x hx v w' =>
    lrhcg_mem_region_star_prime htol hlim hS c hsub hwin (hKU hx) v w'
  -- the limit Gram matrices
  let Ginf : EuclideanSpace ℝ (Fin c.dim) × ℝ → Fin c.dim → Fin c.dim → ℝ := fun x k l =>
    lrstChartMetricCoord c ch (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
  have hGc : ContinuousOn Ginf K := by
    refine continuousOn_pi.2 fun k => continuousOn_pi.2 fun l => ?_
    intro x hx
    have hx' := hKU hx
    have hca := lrgt_contDiffAt_chartMetricCoord c hch
      (x := (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)))
      (hsub (Ioo_subset_Icc_self hx'.2)) hx'.1
    let fk : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ))
    have hf : Continuous fk := by fun_prop
    exact (ContinuousAt.comp (f := fk) hca.continuousAt hf.continuousAt).continuousWithinAt
  -- the limit Gram matrices are invertible
  have hdet : ∀ x ∈ K, (Matrix.of (Ginf x)).det ≠ 0 := fun x hx =>
    ccb_chartGram_det_ne_zero c hch (hKU hx).1
  -- a closed thickening inside the invertible matrices
  have hGK : IsCompact (Ginf '' K) := hK.image_of_continuousOn hGc
  have hUo : IsOpen {G : Fin c.dim → Fin c.dim → ℝ | (Matrix.of G).det ≠ 0} :=
    isOpen_ne_fun (continuous_matrix (f := fun G : Fin c.dim → Fin c.dim → ℝ => Matrix.of G)
      fun a' b' => continuous_apply_apply a' b').matrix_det
      continuous_const
  have hGU : Ginf '' K ⊆ {G : Fin c.dim → Fin c.dim → ℝ | (Matrix.of G).det ≠ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hdet x hx
  obtain ⟨ε, hε, hεU⟩ := hGK.exists_cthickening_subset_open hUo hGU
  -- uniform closeness of the entries
  have hclose : ∀ᶠ i in atTop, ∀ k l, ∀ x ∈ K,
      |ccpMetric Z φ Dg.map c ch i x k l - Ginf x k l| ≤ ε := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    let f : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
    have hf : Continuous f := by fun_prop
    obtain ⟨k0, hk0⟩ := Dg.joint_metric c ch hch (f '' K) (hK.image hf)
      (by rintro _ ⟨x, hx, rfl⟩; exact hreg x hx _ _) 0 ε hε
    refine eventually_atTop.2 ⟨k0, fun i hi x hx => ?_⟩
    have h0 := hk0 i hi 0 le_rfl (f x) (mem_image_of_mem f hx)
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0
  let ofM : (Fin c.dim → Fin c.dim → ℝ) → Matrix (Fin c.dim) (Fin c.dim) ℝ :=
    fun G => Matrix.of G
  have hofc : Continuous ofM := continuous_matrix fun a' b' => continuous_apply_apply a' b'
  refine ⟨ofM '' Metric.cthickening ε (Ginf '' K), hGK.cthickening.image hofc, ?_, ?_⟩
  · rintro _ ⟨G, hG, rfl⟩
    exact hεU hG
  filter_upwards [hclose] with i hi x hx
  refine ⟨fun k l => ccpMetric Z φ Dg.map c ch i x k l, ?_, rfl⟩
  refine Metric.mem_cthickening_of_dist_le _ (Ginf x) ε (Ginf '' K)
    (mem_image_of_mem Ginf hx) ?_
  refine (dist_pi_le_iff hε.le).2 fun k => (dist_pi_le_iff hε.le).2 fun l => ?_
  rw [Real.dist_eq]
  exact hi k l x hx

/-! ## Jet bounds of the metric entries and the time coefficients -/

/-- **Eventual `C^r` bounds of `Gᵢ` and `τᵢ` on compacta** (window `(w, 0)`; the proof of
`centredChartCoordInputJetBound`, with the exhausting index raised past `M`, beyond which the
rows' slabs start before `w`). -/
theorem lrhcg_inputJetBound_prime (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    (hst : ∀ n, M ≤ n → (Z (φ n)).shiftStart < w)
    {K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ch.target ×ˢ Ioo a b) (r : ℕ) :
    ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ Dg.map c ch i x k l) x‖ ≤ Cb) ∧
        ∀ m, ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ Dg.map c ch i x m) x‖ ≤ Cb := by
  classical
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (ch.symm x.1, x.2) with hP
  have hPc : ContinuousOn P (ch.target ×ˢ Ioo a b) :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hSs : P '' K ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
    rintro _ ⟨x, -, rfl⟩
    exact lrhcg_mem_star_prime htol hlim hS c hab hsub hwin _ _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (Dg.exhausts _ (hK.image_of_continuousOn (hPc.mono hKU)) hSs)
  set N := max N₀ M with hNdef
  have hdomN : ∀ x ∈ K, P x ∈ Dg.domain N := fun x hx =>
    hN₀ N (le_max_left _ _) (mem_image_of_mem P hx)
  have hstar : ∀ x ∈ K, P x ∈ limitRowStar Z φ R C M w hI hIn hcompat :=
    fun x hx => hSs (mem_image_of_mem P hx)
  have hmono : ∀ {β : Type} (n : ℕ), N ≤ n →
      lrstChartRegion (β := β) c ch (Dg.domain N) ⊆ lrstChartRegion c ch (Dg.domain n) :=
    fun n hn q hq => ⟨hq.1, hq.2.1, fun h => Dg.domain_mono hn (hq.2.2 h)⟩
  have hstN : ∀ n, N ≤ n → (Z (φ n)).shiftStart < w := fun n hn =>
    hst n ((le_max_right _ _).trans hn)
  -- the metric entries
  have hmet : ∀ k l : Fin c.dim, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ Dg.map c ch i x k l) x‖ ≤ Cb := by
    intro k l
    let Λ : (EuclideanSpace ℝ (Fin c.dim) × ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) :=
      (ContinuousLinearMap.snd ℝ _ ℝ).prod ((ContinuousLinearMap.fst ℝ _ ℝ).prod 0)
    let a0 : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) :=
      (0, 0, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
    have hΛx : ∀ y, Λ y = (y.2, y.1, 0) := fun y => rfl
    have hΛa : ∀ y : EuclideanSpace ℝ (Fin c.dim) × ℝ,
        Λ y + a0 = (y.2, y.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1) := by
      intro y
      rw [hΛx]
      simp only [a0, Prod.mk_add_mk, add_zero, zero_add]
    have hΛ : ‖Λ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      rw [hΛx, one_mul, Prod.norm_mk, Prod.norm_mk, norm_zero, max_le_iff, max_le_iff]
      exact ⟨norm_snd_le y, norm_fst_le y, norm_nonneg y⟩
    obtain ⟨Cb, hCb⟩ := ccb_slice_eventually_bound
      (S := lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat))
      (O := lrstChartRegion c ch (Dg.domain N))
      (O' := interior c.times ×ˢ (ch.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)))))
      (Φ := fun n => lrstRowMetricCoord (Z (φ n)).S.base.metric (Z (φ n)).T (Dg.map n) c ch)
      (Φ₀ := lrstChartMetricCoord c ch) (N := N)
      (ccb_isOpen_lrstChartRegion c ch (Dg.domain_open N))
      (isOpen_interior.prod (ch.open_target.prod isOpen_univ))
      (fun n hn q hq =>
        (lrhcg_rowMetric_contDiffAt_prime Dg c hch n (hstN n hn) (hmono n hn hq)).contDiffWithinAt)
      (fun q hq => (lrgt_contDiffAt_chartMetricCoord c hch hq.1 hq.2.1).contDiffWithinAt)
      (Dg.joint_metric c ch hch) Λ hΛ a0 hK (fun x hx => by
        rw [hΛa]
        exact ⟨ccb_mem_region c hab hsub (hKU hx) (hstar x hx) _,
          ccb_mem_region c hab hsub (hKU hx) (hdomN x hx) _,
          hsub (Ioo_subset_Icc_self (hKU hx).2), (hKU hx).1, mem_univ _⟩) r
    refine ⟨Cb, hCb.mono fun i hi x hx => ?_⟩
    have hfun : (fun y => lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (Dg.map i) c ch
        (Λ y + a0)) = fun x => ccpMetric Z φ Dg.map c ch i x k l := by
      funext y
      rw [hΛa]
      rfl
    rw [← hfun]
    exact hi x hx
  -- the time coefficients
  have htime : ∀ m : Fin c.dim, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ Dg.map c ch i x m) x‖ ≤ Cb := by
    intro m
    let Λ : (EuclideanSpace ℝ (Fin c.dim) × ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) :=
      (ContinuousLinearMap.snd ℝ _ ℝ).prod ((ContinuousLinearMap.fst ℝ _ ℝ).prod 0)
    let a0 : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      (0, 0, EuclideanSpace.single m 1)
    have hΛx : ∀ y, Λ y = (y.2, y.1, 0) := fun y => rfl
    have hΛa : ∀ y : EuclideanSpace ℝ (Fin c.dim) × ℝ,
        Λ y + a0 = (y.2, y.1, EuclideanSpace.single m 1) := by
      intro y
      rw [hΛx]
      simp only [a0, Prod.mk_add_mk, add_zero, zero_add]
    have hΛ : ‖Λ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
      rw [hΛx, one_mul, Prod.norm_mk, Prod.norm_mk, norm_zero, max_le_iff, max_le_iff]
      exact ⟨norm_snd_le y, norm_fst_le y, norm_nonneg y⟩
    obtain ⟨Cb, hCb⟩ := ccb_slice_eventually_bound
      (S := lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat))
      (O := lrstChartRegion c ch (Dg.domain N)) (O' := univ)
      (Φ := fun n => lrstTimeCoord (Z (φ n)).S.base.metric (Z (φ n)).T (Dg.map n) (Z (φ n)).p
        c ch)
      (Φ₀ := fun _ => 0) (N := N)
      (ccb_isOpen_lrstChartRegion c ch (Dg.domain_open N)) isOpen_univ
      (fun n hn q hq =>
        (lrhcg_rowTime_contDiffAt_prime Dg c hch n (hstN n hn) (hmono n hn hq)).contDiffWithinAt)
      contDiffOn_const (Dg.time_vector c ch hch) Λ hΛ a0 hK (fun x hx => by
        rw [hΛa]
        exact ⟨ccb_mem_region c hab hsub (hKU hx) (hstar x hx) _,
          ccb_mem_region c hab hsub (hKU hx) (hdomN x hx) _, mem_univ _⟩) r
    refine ⟨Cb, hCb.mono fun i hi x hx => ?_⟩
    have hfun : (fun y => lrstTimeCoord (Z (φ i)).S.base.metric (Z (φ i)).T (Dg.map i)
        (Z (φ i)).p c ch (Λ y + a0)) = fun x => ccpTime Z φ Dg.map c ch i x m := by
      funext y
      rw [hΛa]
      rfl
    rw [← hfun]
    exact hi x hx
  -- a common constant
  choose Cm hCm using hmet
  choose Ct hCt using htime
  refine ⟨∑ p : Fin c.dim × Fin c.dim, |Cm p.1 p.2| + ∑ m, |Ct m|, ?_⟩
  have h1 : ∀ᶠ i in atTop, ∀ p : Fin c.dim × Fin c.dim, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ Dg.map c ch i x p.1 p.2) x‖ ≤ Cm p.1 p.2 :=
    eventually_all.2 fun p => hCm p.1 p.2
  have h2 : ∀ᶠ i in atTop, ∀ m, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ Dg.map c ch i x m) x‖ ≤ Ct m :=
    eventually_all.2 hCt
  filter_upwards [h1, h2] with i hi1 hi2 x hx
  refine ⟨fun k l => (hi1 (k, l) x hx).trans ?_, fun m => (hi2 m x hx).trans ?_⟩
  · exact (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun p : Fin c.dim × Fin c.dim => |Cm p.1 p.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (k, l))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun m => |Ct m|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ m)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

/-! ## Coefficient bounds -/

/-- **Eventual `C^r` bounds of `A` and `b` on compacta** (window `(w, 0)`; as
`centredChartCoordCoeffBound_of_children`, through the generic `centredChartCoordCoeffAlgebra`).
-/
theorem lrhcg_coeffBound_prime (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    (hst : ∀ n, M ≤ n → (Z (φ n)).shiftStart < w)
    {K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ch.target ×ˢ Ioo a b) (r : ℕ) :
    ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ‖iteratedFDeriv ℝ r (ccpA Z φ Dg.map c ch i k l) x‖ ≤ Cb) ∧
        ∀ k, ‖iteratedFDeriv ℝ r (ccpB Z φ Dg.map c ch i k) x‖ ≤ Cb := by
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (ch.symm x.1, x.2) with hP
  have hPc : ContinuousOn P (ch.target ×ˢ Ioo a b) :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hSs : P '' K ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
    rintro _ ⟨x, -, rfl⟩
    exact lrhcg_mem_star_prime htol hlim hS c hab hsub hwin _ _
  have hsm : ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ Dg.map c ch i x k l) x) ∧
        ∀ m, ContDiffAt ℝ ∞ (fun x => ccpTime Z φ Dg.map c ch i x m) x := by
    filter_upwards [Dg.exhausts _ (hK.image_of_continuousOn (hPc.mono hKU)) hSs,
      eventually_ge_atTop M] with i hi hiM x hx
    have hD : P x ∈ Dg.domain i := hi (mem_image_of_mem P hx)
    exact ⟨fun k l =>
      lrhcg_metric_contDiffAt_prime Dg c hab hsub hwin hch i (hst i hiM) (hKU hx) hD k l,
      fun m => lrhcg_time_contDiffAt_prime Dg c hab hsub hwin hch i (hst i hiM) (hKU hx) hD m⟩
  exact (centredChartCoordCoeffAlgebra (E := E)) Y _ R.flow Z φ Dg.map c ch K hsm
    (fun r => lrhcg_inputJetBound_prime htol hlim hS Dg c hab hsub hwin hch hst hK hKU r)
    (lrhcg_metricCompact_prime htol hlim hS Dg c hsub hwin hch hK hKU) r

end Window

end RicciFlow.Bamler.Structure
