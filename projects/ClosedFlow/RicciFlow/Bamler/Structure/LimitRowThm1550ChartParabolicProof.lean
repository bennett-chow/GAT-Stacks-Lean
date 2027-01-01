/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowHeatChartGradDriftProof
import RicciFlow.Bamler.Structure.LimitRowThm1550InteriorEstimateRoute
import RicciFlow.Bamler.Structure.LimitRowChartCoeffTendstoProof

/-! # (Lc-1c) the space-time chart reads solve uniformly parabolic equations

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5348); Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

`limitRowThm1550ChartParabolic` proves the frozen child (Lc-1c)
`LimitRowThm1550ChartParabolicStatement` (`LimitRowThm1550ChartBoundsSplit.lean`) for every `k`.

*The `D`-versions of the moving-chart lemmas.* The window lemmas `lrhcg_*`
(`LimitRowHeatChartGradCoeffProof.lean`, `LimitRowHeatChartGradDriftProof.lean`) are stated for
glued maps `Dg : LimitRowSpacetimeMapsAlong'' … id`, but read only the fields `domain`, `map`,
`domain_open`, `domain_mono`, `domain_subset`, `exhausts`, `dim_eq`, `joint_smooth`,
`joint_metric` and `time_vector`, which `D : LimitRowSpacetimeMaps …` has too (it has no
`kernel_pairs` or `point_tendsto`, so no bridge `D ↦ Dg` exists). The lemmas `lrhcgD_*` below
are the retyped copies over `D`. Two of them are slightly more general than the originals:
`lrhcgD_read_contDiffAt` and `lrhcgD_heatDrift` take the smoothness and the heat equation of
`v` on an arbitrary row-time interval `[t₀, t₁]` with `Tᵢ + s ∈ (t₀, t₁)` (a strong splitting
map solves the heat equation on its band `[Tᵢ - tolᵢ⁻¹, Tᵢ - tolᵢ]`, not up to `Tᵢ`).
`limitRowChartCoeffTendstoD` is the retyped `limitRowChartCoeffTendsto`
(`LimitRowChartCoeffTendstoProof.lean`): `Aᵢ(x)`, `bᵢ(x)` converge to the limit coefficients.

`limitRowThm1550ChartBounds_of_C0_slice`: (Lc-1) over (Lc-1a) and (Lc-1d) alone.

*The proof of (Lc-1c).* Coefficients `Aᵢʲˡ(σ, z) = (Gᵢ⁻¹)ʲˡ(z, σ)` and
`bᵢʲ(σ, z) = -Gᵢ^{ab}Γᵢʲ_ab + Gᵢ^{jm}τᵢ,m` at `(z, σ)` (`ccpA`, `ccpB` with the coordinates
swapped). For a compact `K` of the chart region of `ℛ_{(a,0)}` take a compact `K₂` with
`K ⊆ interior K₂ ⊆ K₂ ⊆` region, the time window `[a', b']` spanned by `K₂` (inside
`interior c.times ∩ (a, 0)`), and a compact `K₃` with `K ⊆ interior K₃ ⊆ K₃ ⊆ interior K₂`;
put `V = interior K₃`. The swapped `K₃` lies in `c'.target × (a', b')` (time is an open map), so
`lrhcgD_elliptic` and `lrhcgD_coeffBound` give `λ` and the `C^r` bounds on `K₃`; `D.exhausts`
(the chart image of `K₃` lies in `ℛ_{(a,0)} ⊆ ℛ*`, `limitRowRegularStar`) puts `K₃` eventually
in the domain, where `lrhcgD_read_contDiffAt`, `lrhcgD_coeffSmooth` and `lrhcgD_heatDrift`
(with the band of `IsStrongSplittingMap`, which eventually contains `[Tᵢ + a', Tᵢ + b']` since
`tolᵢ → 0` and `shiftStart < a`) give smoothness and the equation; the swap
`(σ, z) ↦ (z, σ)` is a linear isometry, so it preserves the norms of iterated derivatives.

No `hstar`, B1 or `NashRowOriginalRadius*` input; the draft `LimitRowSplittingCoordBoundProof` is
not imported.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The moving-chart coefficients over `D` (retyped `lrhcg_*` of the coefficient file) -/

section CoeffD

open DifferentialGeometry.Tensor0SBundle RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}

/-! ## Smoothness of the coefficients -/

/-- **The read is smooth and the row time regular at a good chart point** (window `(w, 0)`). -/
theorem lrhcgD_read_setup (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx₀ : x₀ ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) ∈ D.domain i) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (D.map i) (Z (φ i)).p c ch) (x₀.2, x₀.1) ∧
      (Z (φ i)).T + x₀.2 ∈ Ioo (splittingStart (Z (φ i)).T (Z (φ i)).tolerance 1) (Z (φ i)).T := by
  have hIcc : x₀.2 ∈ Icc a b := Ioo_subset_Icc_self hx₀.2
  have hint : x₀.2 ∈ interior c.times := hsub hIcc
  have hreg : ((x₀.2, x₀.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      lrstChartRegion₀ c ch (D.domain i) := by
    refine ⟨hint, hx₀.1, fun h => ?_⟩
    have he : stChartWindowTime c hab hsub x₀.2 = ⟨x₀.2, h⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hIcc)
    rw [show stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) =
      c.toSpaceTime (ch.symm x₀.1, ⟨x₀.2, h⟩) from
        congrArg (fun t => c.toSpaceTime (ch.symm x₀.1, t)) he] at hD
    exact hD
  have hO : IsOpen (lrstChartRegion₀ c ch (D.domain i)) :=
    isOpen_lrstChartRegion₀ c ch (D.domain_open i)
  refine ⟨(D.joint_smooth c i ch hch).contMDiffAt (hO.mem_nhds hreg), ?_⟩
  have hσ : x₀.2 ∈ Ioo w 0 := hwin hIcc
  have he := (Z (φ i)).shiftStart_eq
  exact mem_Ioo.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- **The metric entries are smooth at a good chart point** (window `(w, 0)`). -/
theorem lrhcgD_metric_contDiffAt
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx₀ : x₀ ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) ∈ D.domain i) (k l : Fin c.dim) :
    ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ D.map c ch i x k l) x₀ := by
  obtain ⟨hF, htime⟩ := lrhcgD_read_setup D c hab hsub hwin hch i hst hx₀ hD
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
theorem lrhcgD_time_contDiffAt
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx₀ : x₀ ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) ∈ D.domain i) (m : Fin c.dim) :
    ContDiffAt ℝ ∞ (fun x => ccpTime Z φ D.map c ch i x m) x₀ := by
  obtain ⟨hF, htime⟩ := lrhcgD_read_setup D c hab hsub hwin hch i hst hx₀ hD
  have hB := ccps_contDiffAt_timeCoefficients
    (Z (φ i)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ i)).regularSlab (Z (φ i)).T hF htime
  exact ((hB.comp x₀ (contDiff_snd.prodMk contDiff_fst).contDiffAt).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single m (1 : ℝ)))

/-- **The coefficients `A = G⁻¹` and `b` are smooth where `det G ≠ 0`** (window `(w, 0)`; as
`centredChartCoordCoeffSmooth`). -/
theorem lrhcgD_coeffSmooth (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ D.domain i)
    (hdet : (ccpMetric Z φ D.map c ch i x).det ≠ 0) :
    (∀ k l, ContDiffAt ℝ ∞ (ccpA Z φ D.map c ch i k l) x) ∧
      ∀ k, ContDiffAt ℝ ∞ (ccpB Z φ D.map c ch i k) x := by
  have hG : ∀ k l, ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ D.map c ch i x k l) x :=
    lrhcgD_metric_contDiffAt D c hab hsub hwin hch i hst hx hD
  have hA : ∀ k l, ContDiffAt ℝ ∞ (ccpA Z φ D.map c ch i k l) x := fun k l =>
    ccps_contDiffAt_inv (fun x => ccpMetric Z φ D.map c ch i x) hG hdet k l
  have hdG : ∀ l a' b', ContDiffAt ℝ ∞ (fun x => ccpMetricDeriv Z φ D.map c ch i x l a' b') x :=
    fun l a' b' => ((hG a' b').fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((EuclideanSpace.single l (1 : ℝ), (0 : ℝ)) :
        EuclideanSpace ℝ (Fin c.dim) × ℝ)))
  have hΓ : ∀ k a' b', ContDiffAt ℝ ∞
      (fun x => ccpChristoffel Z φ D.map c ch i x k a' b') x := by
    intro k a' b'
    simp only [ccpChristoffel]
    refine ContDiffAt.sum fun m _ => ?_
    exact (hA k m).mul ((((hdG a' b' m).add (hdG b' a' m)).sub (hdG m a' b')).div_const 2)
  have hτ : ∀ m, ContDiffAt ℝ ∞ (fun x => ccpTime Z φ D.map c ch i x m) x :=
    lrhcgD_time_contDiffAt D c hab hsub hwin hch i hst hx hD
  refine ⟨hA, fun k => ?_⟩
  change ContDiffAt ℝ ∞ (fun x => ccpB Z φ D.map c ch i k x) x
  simp only [ccpB]
  refine ((ContDiffAt.sum fun a' _ => ContDiffAt.sum fun b' _ => ?_).neg).add
    (ContDiffAt.sum fun m _ => (hA k m).mul (hτ m))
  exact (hA a' b').mul (hΓ k a' b')

/-! ## Joint smoothness of the reads on chart regions -/

/-- On the chart region over `U_n` the read is smooth and the row time regular
(window `(w, 0)`). -/
theorem lrhcgD_region_setup (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (n : ℕ)
    (hst : (Z (φ n)).shiftStart < w)
    {p : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hp : p ∈ lrstChartRegion₀ c ch (D.domain n)) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (D.map n) (Z (φ n)).p c ch) p ∧
      (Z (φ n)).T + p.1 ∈ Ioo (splittingStart (Z (φ n)).T (Z (φ n)).tolerance 1) (Z (φ n)).T := by
  have hO := isOpen_lrstChartRegion₀ c ch (D.domain_open n)
  refine ⟨(D.joint_smooth c n ch hch _ hp).contMDiffAt (hO.mem_nhds hp), ?_⟩
  have hσ : p.1 ∈ Ioo w 0 := by
    obtain ⟨hsw, -⟩ := D.domain_subset n (hp.2.2 (interior_subset hp.1))
    simpa only [RegularChart.toSpaceTime_time] using hsw
  have he := (Z (φ n)).shiftStart_eq
  exact mem_Ioo.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- **The row metric reads are jointly smooth on the chart region over `U_n`.** -/
theorem lrhcgD_rowMetric_contDiffAt
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (n : ℕ)
    (hst : (Z (φ n)).shiftStart < w)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)}
    (hq : q ∈ lrstChartRegion c ch (D.domain n)) :
    ContDiffAt ℝ ∞ (lrstRowMetricCoord (Z (φ n)).S.base.metric (Z (φ n)).T (D.map n) c ch) q := by
  obtain ⟨hF, htime⟩ := lrhcgD_region_setup D c hch n hst (p := (q.1, q.2.1)) hq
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
theorem lrhcgD_rowTime_contDiffAt
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (n : ℕ)
    (hst : (Z (φ n)).shiftStart < w)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)}
    (hq : q ∈ lrstChartRegion c ch (D.domain n)) :
    ContDiffAt ℝ ∞
      (lrstTimeCoord (Z (φ n)).S.base.metric (Z (φ n)).T (D.map n) (Z (φ n)).p c ch) q := by
  obtain ⟨hF, htime⟩ := lrhcgD_region_setup D c hch n hst (p := (q.1, q.2.1)) hq
  have hB := ccps_contDiffAt_timeCoefficients
    (Z (φ n)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ n)).regularSlab (Z (φ n)).T hF htime
  exact ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).clm_apply (contDiff_snd.comp contDiff_snd).contDiffAt

/-! ## Window points lie in `ℛ*` -/

/-- **Chart window points lie in `ℛ*`** (`ℛ ⊆ ℛ*`, `limitRowRegularStar`). -/
theorem lrhcgD_mem_star (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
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
theorem lrhcgD_mem_region_star (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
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
theorem lrhcgD_elliptic (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ch.target ×ˢ Ioo a b) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop, ∀ x ∈ K, ∀ ξ : Fin c.dim → ℝ,
      lam * ∑ k, ξ k ^ 2 ≤ ∑ k, ∑ l, ccpA Z φ D.map c ch i k l x * ξ k * ξ l := by
  classical
  have hreg : ∀ x ∈ K, ∀ v w' : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v, w') : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat) := fun x hx v w' =>
    lrhcgD_mem_region_star htol hlim hS c hsub hwin (hKU hx) v w'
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
      |ccpMetric Z φ D.map c ch i x k l - Ginf x k l| ≤ ε := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    let f : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
    have hf : Continuous f := by fun_prop
    obtain ⟨k0, hk0⟩ := D.joint_metric c ch hch (f '' K) (hK.image hf)
      (by rintro _ ⟨x, hx, rfl⟩; exact hreg x hx _ _) 0 ε hε
    refine eventually_atTop.2 ⟨k0, fun i hi x hx => ?_⟩
    have h0 := hk0 i hi 0 le_rfl (f x) (mem_image_of_mem f hx)
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0
  refine ⟨m / 2 / ((c.dim : ℝ) ^ 2 * (|C0| + ε) ^ 2 + 1), by positivity, ?_⟩
  filter_upwards [hclose] with i hi x hx ξ
  have hlowi : ∀ η : Fin c.dim → ℝ, m / 2 * ∑ k, η k ^ 2 ≤
      ∑ k, ∑ l, η k * ccpMetric Z φ D.map c ch i x k l * η l := by
    intro η
    have h1 := ccpe_quad_perturb (ccpMetric Z φ D.map c ch i x) (Ginf x) hε.le
      (fun k l => hi k l x hx) η
    have h2 := hlowinf x hx η
    have h4 : 0 ≤ ∑ k, η k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hεd h4]
  have hent : ∀ k l, |ccpMetric Z φ D.map c ch i x k l| ≤ |C0| + ε := by
    intro k l
    have h1 := hi k l x hx
    have h2 := hC0 x hx k l
    have h3 := abs_sub_abs_le_abs_sub (ccpMetric Z φ D.map c ch i x k l) (Ginf x k l)
    linarith [le_abs_self C0]
  exact ccpe_inv_quad_lower (ccpMetric Z φ D.map c ch i x) (by positivity) hlowi hent ξ

/-! ## A compact set of metric matrices -/

/-- **Eventually `Gᵢ(K)` lies in a fixed compact set of invertible matrices** (window `(w, 0)`;
the proof of `centredChartCoordMetricCompact`). -/
theorem lrhcgD_metricCompact (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ch.target ×ˢ Ioo a b) :
    ∃ L : Set (Matrix (Fin c.dim) (Fin c.dim) ℝ), IsCompact L ∧ (∀ G ∈ L, G.det ≠ 0) ∧
      ∀ᶠ i in atTop, ∀ x ∈ K, ccpMetric Z φ D.map c ch i x ∈ L := by
  classical
  have hreg : ∀ x ∈ K, ∀ v w' : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v, w') : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat) := fun x hx v w' =>
    lrhcgD_mem_region_star htol hlim hS c hsub hwin (hKU hx) v w'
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
      |ccpMetric Z φ D.map c ch i x k l - Ginf x k l| ≤ ε := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    let f : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
    have hf : Continuous f := by fun_prop
    obtain ⟨k0, hk0⟩ := D.joint_metric c ch hch (f '' K) (hK.image hf)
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
  refine ⟨fun k l => ccpMetric Z φ D.map c ch i x k l, ?_, rfl⟩
  refine Metric.mem_cthickening_of_dist_le _ (Ginf x) ε (Ginf '' K)
    (mem_image_of_mem Ginf hx) ?_
  refine (dist_pi_le_iff hε.le).2 fun k => (dist_pi_le_iff hε.le).2 fun l => ?_
  rw [Real.dist_eq]
  exact hi k l x hx

/-! ## Jet bounds of the metric entries and the time coefficients -/

/-- **Eventual `C^r` bounds of `Gᵢ` and `τᵢ` on compacta** (window `(w, 0)`; the proof of
`centredChartCoordInputJetBound`, with the exhausting index raised past `M`, beyond which the
rows' slabs start before `w`). -/
theorem lrhcgD_inputJetBound (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    (hst : ∀ n, M ≤ n → (Z (φ n)).shiftStart < w)
    {K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ch.target ×ˢ Ioo a b) (r : ℕ) :
    ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ D.map c ch i x k l) x‖ ≤ Cb) ∧
        ∀ m, ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ D.map c ch i x m) x‖ ≤ Cb := by
  classical
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (ch.symm x.1, x.2) with hP
  have hPc : ContinuousOn P (ch.target ×ˢ Ioo a b) :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hSs : P '' K ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
    rintro _ ⟨x, -, rfl⟩
    exact lrhcgD_mem_star htol hlim hS c hab hsub hwin _ _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (D.exhausts _ (hK.image_of_continuousOn (hPc.mono hKU)) hSs)
  set N := max N₀ M with hNdef
  have hdomN : ∀ x ∈ K, P x ∈ D.domain N := fun x hx =>
    hN₀ N (le_max_left _ _) (mem_image_of_mem P hx)
  have hstar : ∀ x ∈ K, P x ∈ limitRowStar Z φ R C M w hI hIn hcompat :=
    fun x hx => hSs (mem_image_of_mem P hx)
  have hmono : ∀ {β : Type} (n : ℕ), N ≤ n →
      lrstChartRegion (β := β) c ch (D.domain N) ⊆ lrstChartRegion c ch (D.domain n) :=
    fun n hn q hq => ⟨hq.1, hq.2.1, fun h => D.domain_mono hn (hq.2.2 h)⟩
  have hstN : ∀ n, N ≤ n → (Z (φ n)).shiftStart < w := fun n hn =>
    hst n ((le_max_right _ _).trans hn)
  -- the metric entries
  have hmet : ∀ k l : Fin c.dim, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ D.map c ch i x k l) x‖ ≤ Cb := by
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
      (O := lrstChartRegion c ch (D.domain N))
      (O' := interior c.times ×ˢ (ch.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)))))
      (Φ := fun n => lrstRowMetricCoord (Z (φ n)).S.base.metric (Z (φ n)).T (D.map n) c ch)
      (Φ₀ := lrstChartMetricCoord c ch) (N := N)
      (ccb_isOpen_lrstChartRegion c ch (D.domain_open N))
      (isOpen_interior.prod (ch.open_target.prod isOpen_univ))
      (fun n hn q hq =>
        (lrhcgD_rowMetric_contDiffAt D c hch n (hstN n hn) (hmono n hn hq)).contDiffWithinAt)
      (fun q hq => (lrgt_contDiffAt_chartMetricCoord c hch hq.1 hq.2.1).contDiffWithinAt)
      (D.joint_metric c ch hch) Λ hΛ a0 hK (fun x hx => by
        rw [hΛa]
        exact ⟨ccb_mem_region c hab hsub (hKU hx) (hstar x hx) _,
          ccb_mem_region c hab hsub (hKU hx) (hdomN x hx) _,
          hsub (Ioo_subset_Icc_self (hKU hx).2), (hKU hx).1, mem_univ _⟩) r
    refine ⟨Cb, hCb.mono fun i hi x hx => ?_⟩
    have hfun : (fun y => lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (D.map i) c ch
        (Λ y + a0)) = fun x => ccpMetric Z φ D.map c ch i x k l := by
      funext y
      rw [hΛa]
      rfl
    rw [← hfun]
    exact hi x hx
  -- the time coefficients
  have htime : ∀ m : Fin c.dim, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ D.map c ch i x m) x‖ ≤ Cb := by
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
      (O := lrstChartRegion c ch (D.domain N)) (O' := univ)
      (Φ := fun n => lrstTimeCoord (Z (φ n)).S.base.metric (Z (φ n)).T (D.map n) (Z (φ n)).p
        c ch)
      (Φ₀ := fun _ => 0) (N := N)
      (ccb_isOpen_lrstChartRegion c ch (D.domain_open N)) isOpen_univ
      (fun n hn q hq =>
        (lrhcgD_rowTime_contDiffAt D c hch n (hstN n hn) (hmono n hn hq)).contDiffWithinAt)
      contDiffOn_const (D.time_vector c ch hch) Λ hΛ a0 hK (fun x hx => by
        rw [hΛa]
        exact ⟨ccb_mem_region c hab hsub (hKU hx) (hstar x hx) _,
          ccb_mem_region c hab hsub (hKU hx) (hdomN x hx) _, mem_univ _⟩) r
    refine ⟨Cb, hCb.mono fun i hi x hx => ?_⟩
    have hfun : (fun y => lrstTimeCoord (Z (φ i)).S.base.metric (Z (φ i)).T (D.map i)
        (Z (φ i)).p c ch (Λ y + a0)) = fun x => ccpTime Z φ D.map c ch i x m := by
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
      ‖iteratedFDeriv ℝ r (fun x => ccpMetric Z φ D.map c ch i x p.1 p.2) x‖ ≤ Cm p.1 p.2 :=
    eventually_all.2 fun p => hCm p.1 p.2
  have h2 : ∀ᶠ i in atTop, ∀ m, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x => ccpTime Z φ D.map c ch i x m) x‖ ≤ Ct m :=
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
theorem lrhcgD_coeffBound (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hlim : IsLimitRowSlabLimit Z φ R C)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    (hst : ∀ n, M ≤ n → (Z (φ n)).shiftStart < w)
    {K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ ch.target ×ˢ Ioo a b) (r : ℕ) :
    ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ‖iteratedFDeriv ℝ r (ccpA Z φ D.map c ch i k l) x‖ ≤ Cb) ∧
        ∀ k, ‖iteratedFDeriv ℝ r (ccpB Z φ D.map c ch i k) x‖ ≤ Cb := by
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (ch.symm x.1, x.2) with hP
  have hPc : ContinuousOn P (ch.target ×ˢ Ioo a b) :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hSs : P '' K ⊆ limitRowStar Z φ R C M w hI hIn hcompat := by
    rintro _ ⟨x, -, rfl⟩
    exact lrhcgD_mem_star htol hlim hS c hab hsub hwin _ _
  have hsm : ∀ᶠ i in atTop, ∀ x ∈ K,
      (∀ k l, ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ D.map c ch i x k l) x) ∧
        ∀ m, ContDiffAt ℝ ∞ (fun x => ccpTime Z φ D.map c ch i x m) x := by
    filter_upwards [D.exhausts _ (hK.image_of_continuousOn (hPc.mono hKU)) hSs,
      eventually_ge_atTop M] with i hi hiM x hx
    have hD : P x ∈ D.domain i := hi (mem_image_of_mem P hx)
    exact ⟨fun k l => lrhcgD_metric_contDiffAt D c hab hsub hwin hch i (hst i hiM) (hKU hx) hD k l,
      fun m => lrhcgD_time_contDiffAt D c hab hsub hwin hch i (hst i hiM) (hKU hx) hD m⟩
  exact (centredChartCoordCoeffAlgebra (E := E)) Y _ R.flow Z φ D.map c ch K hsm
    (fun r => lrhcgD_inputJetBound htol hlim hS D c hab hsub hwin hch hst hK hKU r)
    (lrhcgD_metricCompact htol hlim hS D c hsub hwin hch hK hKU) r

end CoeffD

/-! ## Heat reads in the moving chart over `D` (retyped `lrhcg_*` of the drift file) -/

section DriftD

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}

/-- **The moving chart is smooth at a good chart point** (window `(w, 0)`). -/
theorem lrhcgD_moving_contMDiffAt
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w)
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ D.domain i) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E) ∞
      (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        D.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x := by
  obtain ⟨hF, -⟩ := lrhcgD_read_setup D c hab hsub hwin hch i hst hx hD
  have hΦev : (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      D.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) =ᶠ[𝓝 x]
      lrstRead (D.map i) (Z (φ i)).p c ch ∘
        fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (x'.2, x'.1) := by
    have hev : ∀ᶠ x' : EuclideanSpace ℝ (Fin c.dim) × ℝ in 𝓝 x, x'.2 ∈ Ioo a b :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx.2)
    filter_upwards [hev] with x' hx'
    exact cchd_window_read (D.map i) _ c hab hsub ch (Ioo_subset_Icc_self hx') x'.1
  have hsw : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ)
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ∞
      (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (x'.2, x'.1)) x :=
    (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt
  exact (hF.comp x hsw).congr_of_eventuallyEq hΦev

/-- The row time of a point of the window is interior to `[Tᵢ + w, Tᵢ]`. -/
theorem lrhcgD_rowTime_mem {T : ℝ} {a b : ℝ} (hwin : Icc a b ⊆ Ioo w 0) {s : ℝ}
    (hs : s ∈ Ioo a b) : T + s ∈ Ioo (T + w) T := by
  have hσ := hwin (Ioo_subset_Icc_self hs)
  exact mem_Ioo.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- **The read of a smooth function in the moving chart is smooth** at a good chart point. -/
theorem lrhcgD_read_contDiffAt
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w) {t₀ t₁ : ℝ} (v : ℝ → (Z (φ i)).M → ℝ)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Icc t₀ t₁ ×ˢ univ))
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (hTs : (Z (φ i)).T + x.2 ∈ Ioo t₀ t₁)
    (hD : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ D.domain i) :
    ContDiffAt ℝ ∞ (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      v ((Z (φ i)).T + x'.2)
        (D.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2)))) x := by
  have hΦ := lrhcgD_moving_contMDiffAt D c hab hsub hwin hch i hst hx hD
  have hu : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      ((Z (φ i)).T + x.2, D.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))) :=
    hsm.contMDiffAt (prod_mem_nhds (Icc_mem_nhds hTs.1 hTs.2) univ_mem)
  have hτs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ => (Z (φ i)).T + x'.2) x :=
    (contDiff_const.add contDiff_snd).contMDiff.contMDiffAt
  exact contMDiffAt_iff_contDiffAt.1 (hu.comp x (hτs.prodMk hΦ))

/-- **The heat read solves the drift equation** (window `(w, 0)`; Lane A's
`centredChartCoordHeatDrift_of_children` for a general heat solution `v`). -/
theorem lrhcgD_heatDrift
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    (hst : (Z (φ i)).shiftStart < w) {t₀ t₁ : ℝ} (v : ℝ → (Z (φ i)).M → ℝ)
    (hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Icc t₀ t₁ ×ˢ univ))
    (hheat : ∀ s ∈ Icc t₀ t₁, ∀ q,
      HasDerivWithinAt (fun s => v s q) (sliceLaplacian (Z (φ i)).S.base.metric s (v s) q)
        (Icc t₀ t₁) s)
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b)
    (hTs : (Z (φ i)).T + x.2 ∈ Ioo t₀ t₁)
    (hD : stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ D.domain i)
    (hdet : (ccpMetric Z φ D.map c ch i x).det ≠ 0) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        v ((Z (φ i)).T + x.2) (D.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
        (0, 1) =
      ∑ k, ∑ l, ccpA Z φ D.map c ch i k l x *
        iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          v ((Z (φ i)).T + x.2) (D.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
          ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] +
      ∑ k, ccpB Z φ D.map c ch i k x *
        fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          v ((Z (φ i)).T + x.2) (D.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
          (EuclideanSpace.single k (1 : ℝ), 0) := by
  have hs : x.2 ∈ Icc a b := Ioo_subset_Icc_self hx.2
  have hsT : x.2 ∈ c.times := interior_subset (hsub hs)
  have hdimc : c.dim = Module.finrank ℝ E :=
    D.dim_eq c (ch.symm x.1, stChartWindowTime c hab hsub x.2) (D.domain_subset i hD)
  have hΦsm := lrhcgD_moving_contMDiffAt D c hab hsub hwin hch i hst hx hD
  -- the slice and its open set
  have hslice : lrstSliceRead (D.map i) c ch x.2 hsT =
      fun z => D.map i (stChartWindowPoint c hab hsub (ch.symm z, x.2)) :=
    funext fun z => (cchd_window_slice (D.map i) c hab hsub ch hs hsT z).symm
  have hreg : ((x.2, x.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      lrstChartRegion₀ c ch (D.domain i) := by
    refine ⟨hsub hs, hx.1, fun h' => ?_⟩
    have he : stChartWindowTime c hab hsub x.2 = ⟨x.2, h'⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hs)
    rw [show stChartWindowPoint c hab hsub (ch.symm x.1, x.2) =
      c.toSpaceTime (ch.symm x.1, ⟨x.2, h'⟩) from
        congrArg (fun t => c.toSpaceTime (ch.symm x.1, t)) he] at hD
    exact hD
  have hUo : IsOpen {z : EuclideanSpace ℝ (Fin c.dim) |
      (x.2, z) ∈ lrstChartRegion₀ c ch (D.domain i)} :=
    (isOpen_lrstChartRegion₀ c ch (D.domain_open i)).preimage
      (continuous_const.prodMk continuous_id)
  have hΨ : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (lrstSliceRead (D.map i) c ch x.2 hsT)
      {z | (x.2, z) ∈ lrstChartRegion₀ c ch (D.domain i)} := by
    have h1 := (D.joint_smooth c i ch hch).comp
      ((contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin c.dim) => (x.2, z)).contMDiff.contMDiffOn)
      (fun z hz => hz)
    refine h1.congr fun z _ => ?_
    exact (congrFun (lrstRead_slice_eq (D.map i) _ c ch hsT) z).symm
  -- the time vector of the moving chart
  have hI4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun σ => lrstRead (D.map i) (Z (φ i)).p c ch (σ, x.1)) x.2 1 =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E)
        (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          D.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x (0, 1) := by
    have hev : (fun σ => lrstRead (D.map i) (Z (φ i)).p c ch (σ, x.1)) =ᶠ[𝓝 x.2]
        (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          D.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) ∘
          fun σ => (x.1, σ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx.2] with σ hσ
      exact (cchd_window_read (D.map i) _ c hab hsub ch (Ioo_subset_Icc_self hσ) x.1).symm
    have hκ : HasFDerivAt (fun σ : ℝ => (x.1, σ))
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin c.dim)).prod (ContinuousLinearMap.id ℝ ℝ)) x.2 :=
      (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have hcomp := HasMFDerivAt.comp (f := fun σ : ℝ => (x.1, σ)) x.2
      (hΦsm.mdifferentiableAt (by simp)).hasMFDerivAt hκ.hasMFDerivAt
    rw [(hcomp.congr_of_eventuallyEq_abuse hev).mfderiv]
    rfl
  have hτ : ∀ m : Fin c.dim, ccpTime Z φ D.map c ch i x m =
      ((Z (φ i)).S.base.metric ((Z (φ i)).T + x.2)).inner
        (D.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim) × ℝ) 𝓘(ℝ, E)
          (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
            D.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2))) x (0, 1))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (D.map i) c ch x.2 hsT) x.1
          (EuclideanSpace.single m 1)) := by
    intro m
    have e1 := cchd_inner_congr
      ((Z (φ i)).S.base.metric ((Z (φ i)).T + x.2))
      (cchd_window_read (D.map i) (Z (φ i)).p c hab hsub ch hs x.1).symm
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun σ => lrstRead (D.map i) (Z (φ i)).p c ch (σ, x.1)) x.2 1)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
        (fun z => lrstRead (D.map i) (Z (φ i)).p c ch (x.2, z)) x.1
        (EuclideanSpace.single m 1))
    refine e1.trans ?_
    rw [hI4, lrstRead_slice_eq (D.map i) _ c ch hsT]
    rfl
  exact cchd_core chartHeatTimeChain gramTimeVector movingSliceLaplacian
    ((Z (φ i)).S.base.metric ((Z (φ i)).T + x.2)) v
    (fun x' : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
      D.map i (stChartWindowPoint c hab hsub (ch.symm x'.1, x'.2)))
    (Z (φ i)).T x (lrstSliceRead (D.map i) c ch x.2 hsT)
    {z | (x.2, z) ∈ lrstChartRegion₀ c ch (D.domain i)}
    (ccpMetric Z φ D.map c ch i) (ccpTime Z φ D.map c ch i)
    hdimc hΦsm (hsm.contMDiffAt (prod_mem_nhds (Icc_mem_nhds hTs.1 hTs.2) univ_mem))
    (hsm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      fun _ => ⟨Ioo_subset_Icc_self hTs, mem_univ _⟩)
    ((hheat _ (Ioo_subset_Icc_self hTs) _).hasDerivAt (Icc_mem_nhds hTs.1 hTs.2))
    hUo hreg hΨ hslice
    (fun z a' b' => by
      simp only [ccpMetric, Matrix.of_apply, lrstRowMetricCoord, hsT, ↓reduceDIte])
    (fun a' b' =>
      (lrhcgD_metric_contDiffAt D c hab hsub hwin hch i hst hx hD a' b').differentiableAt
        (by simp))
    hτ hdet

end DriftD

/-! ## (Lc-1c) proved -/

section ChartParabolic

variable (E) in
/-- **(Lc-1c) proved: the space-time chart reads solve uniformly parabolic equations.**
See the module docstring. -/
theorem limitRowThm1550ChartParabolic (k : ℕ) :
    LimitRowThm1550ChartParabolicStatement.{u} E k := by
  intro _ Y Z y htol hy φ R C hZ a M hlt hS hI hIn hcompat D l c c' hc'
  set sw := LinearIsometryEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin c.dim)) with hsw
  refine ⟨fun i j l' => ccpA Z φ D.map c c' i j l' ∘ sw,
    fun i j => ccpB Z φ D.map c c' i j ∘ sw, ?_⟩
  intro K hK hKU
  have hUo : IsOpen (lrstChartRegion₀ c c' (thm1550Reg R.flow a)) :=
    isOpen_lrstChartRegion₀ c c' (R.flow.isOpen_regularPart.inter
      ((isOpen_Ioi.preimage R.flow.continuous_time).inter
        (isOpen_Iio.preimage R.flow.continuous_time)))
  obtain ⟨K₂, hK₂, hKK₂, hK₂U⟩ := exists_compact_between hK hUo hKU
  rcases K₂.eq_empty_or_nonempty with h0 | hne
  · refine ⟨∅, isOpen_empty, ?_, empty_subset _, 1, one_pos, fun r => ⟨0, ?_⟩⟩
    · rw [h0, interior_empty] at hKK₂
      exact hKK₂
    · exact Eventually.of_forall fun i => ⟨contDiffOn_empty, fun _ _ => contDiffOn_empty,
        fun _ => contDiffOn_empty, fun q hq => absurd hq (notMem_empty q)⟩
  -- the window `[qa.1, qb.1]` of chart times spanned by `K₂`
  have hT : IsCompact (Prod.fst '' K₂) := hK₂.image continuous_fst
  have hmem : ∀ q ∈ K₂, q.1 ∈ interior c.times ∧ a < q.1 ∧ q.1 < 0 := by
    intro q hq
    obtain ⟨h1, -, h3⟩ := hK₂U hq
    obtain ⟨-, h4, h5⟩ := h3 (interior_subset h1)
    simp only [RegularChart.toSpaceTime_time] at h4 h5
    exact ⟨h1, h4, h5⟩
  obtain ⟨qa, hqa, hqa1⟩ : sInf (Prod.fst '' K₂) ∈ Prod.fst '' K₂ := hT.sInf_mem (hne.image _)
  obtain ⟨qb, hqb, hqb1⟩ : sSup (Prod.fst '' K₂) ∈ Prod.fst '' K₂ := hT.sSup_mem (hne.image _)
  have hle : ∀ q ∈ K₂, qa.1 ≤ q.1 ∧ q.1 ≤ qb.1 := fun q hq => by
    rw [hqa1, hqb1]
    exact ⟨csInf_le hT.bddBelow ⟨q, hq, rfl⟩, le_csSup hT.bddAbove ⟨q, hq, rfl⟩⟩
  have hab : qa.1 ≤ qb.1 := (hle qa hqa).2
  have hsub : Icc qa.1 qb.1 ⊆ interior c.times :=
    c.ordConnected_times.interior.out (hmem qa hqa).1 (hmem qb hqb).1
  have hwin : Icc qa.1 qb.1 ⊆ Ioo a 0 := fun s hs =>
    ⟨lt_of_lt_of_le (hmem qa hqa).2.1 hs.1, lt_of_le_of_lt hs.2 (hmem qb hqb).2.2⟩
  have hint : ∀ q ∈ interior K₂, q.2 ∈ c'.target ∧ q.1 ∈ Ioo qa.1 qb.1 := by
    intro q hq
    refine ⟨(hK₂U (interior_subset hq)).2.1, ?_⟩
    have ho : IsOpen (Prod.fst '' interior K₂) := isOpenMap_fst _ isOpen_interior
    have hsI : Prod.fst '' interior K₂ ⊆ Icc qa.1 qb.1 := by
      rintro _ ⟨q', hq', rfl⟩
      exact hle q' (interior_subset hq')
    rw [← interior_Icc]
    exact interior_maximal hsI ho ⟨q, hq, rfl⟩
  -- the compact `K₃` and the swapped compact `K₃'` inside the open window
  obtain ⟨K₃, hK₃, hKK₃, hK₃K₂⟩ := exists_compact_between hK isOpen_interior hKK₂
  have hswq : ∀ q : ℝ × EuclideanSpace ℝ (Fin c.dim), sw q = (q.2, q.1) := fun q => rfl
  have hK₃'c : IsCompact (sw '' K₃) := hK₃.image sw.continuous
  have hK₃'W : sw '' K₃ ⊆ c'.target ×ˢ Ioo qa.1 qb.1 := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hswq]
    exact hint q (hK₃K₂ hq)
  have hst : ∀ n, M ≤ n → (Z (φ n)).shiftStart < a := fun n hn => by
    have h := hlt (n - M)
    rwa [Nat.sub_add_cancel hn] at h
  obtain ⟨lam, hlam, hel⟩ := lrhcgD_elliptic htol hZ hS D c hsub hwin hc' hK₃'c hK₃'W
  -- the chart points of `K₃'` are eventually in the domain
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (c'.symm x.1, x.2) with hP
  have hPc : ContinuousOn P (c'.target ×ˢ Ioo qa.1 qb.1) :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((c'.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hSs : P '' (sw '' K₃) ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨x, -, rfl⟩
    exact lrhcgD_mem_star htol hZ hS c hab hsub hwin (c'.symm x.1) x.2
  have hdom := D.exhausts _ (hK₃'c.image_of_continuousOn (hPc.mono hK₃'W)) hSs
  -- the splitting band eventually contains the row times of the window
  have hb0 : qb.1 < 0 := (hmem qb hqb).2.2
  have hband : ∀ᶠ i in atTop, (Z (φ i)).tolerance < -qb.1 :=
    (tendsto_order.1 (htol.comp hZ.1.tendsto_atTop)).2 _ (by linarith)
  refine ⟨interior K₃, isOpen_interior, hKK₃,
    interior_subset.trans (hK₃K₂.trans (interior_subset.trans hK₂U)), lam, hlam, fun r => ?_⟩
  obtain ⟨Bc, hBc⟩ := lrhcgD_coeffBound htol hZ hS D c hab hsub hwin hc' hst hK₃'c hK₃'W r
  refine ⟨Bc, ?_⟩
  filter_upwards [hBc, hel, hdom, hband, eventually_ge_atTop M] with i hb hl hd htl hiM
  have hpt : ∀ q ∈ interior K₃, sw q ∈ sw '' K₃ ∧ sw q ∈ c'.target ×ˢ Ioo qa.1 qb.1 ∧
      P (sw q) ∈ D.domain i ∧ (ccpMetric Z φ D.map c c' i (sw q)).det ≠ 0 ∧
      (Z (φ i)).T + (sw q).2 ∈ Ioo (splittingStart (Z (φ i)).T (Z (φ i)).tolerance 1)
        (splittingEnd (Z (φ i)).T (Z (φ i)).tolerance 1) := by
    intro q hq
    have h1 : sw q ∈ sw '' K₃ := mem_image_of_mem _ (interior_subset hq)
    have h2 := hK₃'W h1
    refine ⟨h1, h2, hd (mem_image_of_mem _ h1), det_ne_zero_of_inv_elliptic hlam (hl _ h1), ?_⟩
    have he := (Z (φ i)).shiftStart_eq
    have hs1 := hst i hiM
    have hσ := h2.2
    have hσ' := hwin (Ioo_subset_Icc_self hσ)
    simp only [splittingEnd, one_pow, mul_one]
    exact ⟨by linarith [hσ'.1], by linarith [hσ.2]⟩
  -- the read is the swapped moving-chart read near `interior K₃`
  have hreadEq : ∀ q ∈ interior K₃, thm1550ChartRead D y l c c' i =ᶠ[𝓝 q]
      (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        y (φ i) l ((Z (φ i)).T + x.2)
          (D.map i (stChartWindowPoint c hab hsub (c'.symm x.1, x.2)))) ∘ sw := by
    intro q hq
    have hσ : q.1 ∈ Ioo qa.1 qb.1 := (hint q (hK₃K₂ (interior_subset hq))).2
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hσ] with q' hq'
    have hs : q'.1 ∈ Icc qa.1 qb.1 := Ioo_subset_Icc_self hq'
    have hsT : q'.1 ∈ c.times := interior_subset (hsub hs)
    simp only [thm1550ChartRead, hsT, ↓reduceDIte, Function.comp_apply, hswq]
    rw [cchd_window_slice (D.map i) c hab hsub c' hs hsT q'.2]
  have hsmooth : ∀ q ∈ interior K₃, (∀ j l', ContDiffAt ℝ ∞ (ccpA Z φ D.map c c' i j l') (sw q)) ∧
      ∀ j, ContDiffAt ℝ ∞ (ccpB Z φ D.map c c' i j) (sw q) := fun q hq =>
    lrhcgD_coeffSmooth D c hab hsub hwin hc' i (hst i hiM) (hpt q hq).2.1 (hpt q hq).2.2.1
      (hpt q hq).2.2.2.1
  refine ⟨fun q hq => ?_, fun j l' q hq => ?_, fun j q hq => ?_, fun q hq => ?_⟩
  · have hFq := lrhcgD_read_contDiffAt D c hab hsub hwin hc' i (hst i hiM) (y (φ i) l)
      ((hy (φ i)).smooth l) (hpt q hq).2.1 (hpt q hq).2.2.2.2 (hpt q hq).2.2.1
    exact ((hFq.comp q sw.contDiff.contDiffAt).congr_of_eventuallyEq
      (hreadEq q hq)).contDiffWithinAt
  · exact (((hsmooth q hq).1 j l').comp q sw.contDiff.contDiffAt).contDiffWithinAt
  · exact (((hsmooth q hq).2 j).comp q sw.contDiff.contDiffAt).contDiffWithinAt
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hpt q hq
  refine ⟨?_, fun j l' => ?_, fun j => ?_, fun ξ => hl _ hq1 ξ⟩
  · have hE := lrhcgD_heatDrift D c hab hsub hwin hc' i (hst i hiM) (y (φ i) l)
      ((hy (φ i)).smooth l) (fun s hs q' => (hy (φ i)).heat l s hs q') hq2 hq5 hq3 hq4
    have heq := hreadEq q hq
    rw [heq.fderiv_eq, (heq.iteratedFDeriv ℝ 2).eq_of_nhds]
    have h2 := iteratedFDeriv_comp_continuousLinearEquiv sw.toContinuousLinearEquiv
      (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        y (φ i) l ((Z (φ i)).T + x.2)
          (D.map i (stChartWindowPoint c hab hsub (c'.symm x.1, x.2)))) q 2
    have h1 := sw.toContinuousLinearEquiv.comp_right_fderiv
      (f := fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        y (φ i) l ((Z (φ i)).T + x.2)
          (D.map i (stChartWindowPoint c hab hsub (c'.symm x.1, x.2)))) (x := q)
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h1 h2
    rw [h1, h2]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply]
    have hv : ∀ j l' : Fin c.dim,
        (fun t : Fin 2 => sw (![((0 : ℝ), EuclideanSpace.single j (1 : ℝ)),
          (0, EuclideanSpace.single l' 1)] t)) =
          ![(EuclideanSpace.single j (1 : ℝ), (0 : ℝ)), (EuclideanSpace.single l' 1, 0)] := by
      intro j l'
      funext t
      fin_cases t <;> rfl
    have e10 : sw ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin c.dim))) = (0, 1) := rfl
    have e0j : ∀ j : Fin c.dim, sw ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) =
        (EuclideanSpace.single j 1, 0) := fun j => rfl
    simp only [hv, e10, e0j]
    exact hE
  · rw [sw.norm_iteratedFDeriv_comp_right]
    exact (hb _ hq1).1 j l'
  · rw [sw.norm_iteratedFDeriv_comp_right]
    exact (hb _ hq1).2 j

/-- **(Lc-1) over (Lc-1a) and (Lc-1d)**, every `k`: (Lc-1b) and (Lc-1c) discharged by
`chartParabolicInteriorEstimate` and `limitRowThm1550ChartParabolic`. -/
theorem limitRowThm1550ChartBounds_of_C0_slice {k : ℕ}
    (hA : LimitRowThm1550ChartC0BoundsStatement.{u} E k)
    (hD : LimitRowThm1550SliceBoundsStatement.{u} E k) :
    LimitRowThm1550ChartBoundsStatement.{u} E k :=
  limitRowThm1550ChartBounds_of_driftInterior hA (limitRowThm1550ChartParabolic E k) hD

end ChartParabolic

/-! ## The moving-chart coefficients converge, over `D` (retyped `limitRowChartCoeffTendsto`) -/

section CoeffTendstoD

open DifferentialGeometry.Tensor0SBundle RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator

/-- **The moving-chart coefficients converge at a window point**, over
`D : LimitRowSpacetimeMaps …`: `Aᵢ(x) → G∞(x)⁻¹` and `bᵢ(x) →` the limit drift
(`regularChartMetricJet`, `regularChartDrift`). The retyped copy of `limitRowChartCoeffTendsto`
(`LimitRowChartCoeffTendstoProof.lean`, stated there for `Dg : LimitRowSpacetimeMapsAlong'' … id`
through `LimitRowChartCoeffTendstoStatement`); it reads only `D.joint_metric`, `D.time_vector`,
`D.exhausts`, `D.domain_open`, `D.domain_subset` and `D.joint_smooth`. -/
theorem limitRowChartCoeffTendstoD [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit Z φ R C) {w : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}
    (D : LimitRowSpacetimeMaps Z φ R C M w hI hIn hcompat)
    (c : R.flow.RegularChart) {a b : ℝ} (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo w 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {x : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx : x ∈ ch.target ×ˢ Ioo a b) :
    (∀ k l, Tendsto (fun i => ccpA Z φ D.map c ch i k l x) atTop
        (𝓝 ((regularChartMetricJet c ch x).1⁻¹ k l))) ∧
      ∀ k, Tendsto (fun i => ccpB Z φ D.map c ch i k x) atTop
        (𝓝 (regularChartDrift c ch x k)) := by
  classical
  have hsi : x.2 ∈ interior c.times := hsub (Ioo_subset_Icc_self hx.2)
  have hs : x.2 ∈ c.times := interior_subset hsi
  have hreg4 : ∀ v v' : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v, v') : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat) := fun v v' =>
    lrhcgD_mem_region_star htol hlim hS c hsub hwin hx v v'
  have hreg3 : ∀ v : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v) : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M w hI hIn hcompat) := fun v =>
    ⟨(hreg4 v v).1, (hreg4 v v).2.1, (hreg4 v v).2.2⟩
  -- the limit metric read as the chart metric coordinate
  have hlimG : ∀ (z v v' : EuclideanSpace ℝ (Fin c.dim)),
      lrstChartMetricCoord c ch (x.2, z, v, v') =
        pullbackMetricCoefficients (c.metric x.2) ch.symm z v v' := fun z v v' => by
    simp only [lrstChartMetricCoord, pullbackMetricCoefficients_apply]
  -- the metric entries
  have hG0 : ∀ k l, Tendsto (fun i => ccpMetric Z φ D.map c ch i x k l) atTop
      (𝓝 ((regularChartMetricJet c ch x).1 k l)) := by
    intro k l
    have h := mapCInf_tendsto_at (D.joint_metric c ch hch)
      (hreg4 (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))
    rw [hlimG] at h
    exact h
  have hGm : Tendsto (fun i => ccpMetric Z φ D.map c ch i x) atTop
      (𝓝 (regularChartMetricJet c ch x).1) :=
    tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun l => hG0 k l
  have hdet : (regularChartMetricJet c ch x).1.det ≠ 0 := by
    have hmat : (regularChartMetricJet c ch x).1 = Matrix.of fun k l : Fin c.dim =>
        lrstChartMetricCoord c ch
          (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)) := by
      ext k l
      simp only [regularChartMetricJet, coordJet, Matrix.of_apply,
        pullbackMetricCoefficients_apply, lrstChartMetricCoord]
    rw [hmat]
    exact ccb_chartGram_det_ne_zero c hch hx.1
  have hinv : Tendsto (fun i => (ccpMetric Z φ D.map c ch i x)⁻¹) atTop
      (𝓝 (regularChartMetricJet c ch x).1⁻¹) := by
    have hc : ContinuousAt Inv.inv (regularChartMetricJet c ch x).1 := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    exact hc.tendsto.comp hGm
  have hA : ∀ k l, Tendsto (fun i => ccpA Z φ D.map c ch i k l x) atTop
      (𝓝 ((regularChartMetricJet c ch x).1⁻¹ k l)) := fun k l => tendsto_matrix_entry hinv k l
  -- the first derivatives of the metric entries
  have hstev : ∀ᶠ i in atTop, (Z (φ i)).shiftStart < w :=
    ((LimitRow.shiftStart_tendsto_atBot Z htol).comp hlim.1.tendsto_atTop).eventually_lt_atBot w
  have hpt : c.toSpaceTime (ch.symm x.1, ⟨x.2, hs⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat :=
    (hreg4 0 0).2.2 hs
  have hdom : ∀ᶠ i in atTop, c.toSpaceTime (ch.symm x.1, ⟨x.2, hs⟩) ∈ D.domain i :=
    (D.exhausts _ isCompact_singleton (singleton_subset_iff.2 hpt)).mono fun i hi =>
      hi (mem_singleton _)
  have hP : DifferentiableAt ℝ (pullbackMetricCoefficients (c.metric x.2) ch.symm) x.1 :=
    ((contDiffOn_pullback_metric_coefficients (c.metric x.2) ch.open_target
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch))).contDiffAt
        (ch.open_target.mem_nhds hx.1)).differentiableAt (by simp)
  have hG1 : ∀ l a' b', Tendsto (fun i => ccpMetricDeriv Z φ D.map c ch i x l a' b') atTop
      (𝓝 ((regularChartMetricJet c ch x).2.1 l a' b')) := by
    intro l a' b'
    have hPreg := hreg4 (EuclideanSpace.single a' (1 : ℝ)) (EuclideanSpace.single b' (1 : ℝ))
    have hev : ∀ᶠ i in atTop, ContDiffAt ℝ ∞
        (lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (D.map i) c ch)
        (x.2, x.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ)) := by
      filter_upwards [hdom, hstev] with i hi hst
      exact lrhcgD_rowMetric_contDiffAt D c hch i hst ⟨hPreg.1, hPreg.2.1, fun _ => hi⟩
    have hRinf : ContDiffAt ℝ ∞ (lrstChartMetricCoord c ch)
        (x.2, x.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ)) :=
      lrgt_contDiffAt_chartMetricCoord c hch hsi hx.1
    have h1 := tendsto_iteratedFDeriv_of_mapCInf (D.joint_metric c ch hch) hPreg 1 hev hRinf
    have hd := ((continuous_eval_const
      (fun _ : Fin 1 => ((0 : ℝ), EuclideanSpace.single l (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim))))).tendsto _).comp h1
    simp only [Function.comp_def, iteratedFDeriv_one_apply] at hd
    -- the row side
    have hrow : ∀ᶠ i in atTop, ccpMetricDeriv Z φ D.map c ch i x l a' b' =
        fderiv ℝ (lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (D.map i) c ch)
          (x.2, x.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ))
          (0, EuclideanSpace.single l (1 : ℝ), 0) := by
      filter_upwards [hev] with i hi
      have hfun : (fun x' => ccpMetric Z φ D.map c ch i x' a' b') = fun x' =>
          lrstRowMetricCoord (Z (φ i)).S.base.metric (Z (φ i)).T (D.map i) c ch
            (x'.2, x'.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ)) :=
        funext fun x' => by simp only [ccpMetric, Matrix.of_apply]
      rw [ccpMetricDeriv, hfun]
      exact lrcct_fderiv_swap (hi.differentiableAt (by simp)) _
    -- the limit side
    have hlimd : (regularChartMetricJet c ch x).2.1 l a' b' =
        fderiv ℝ (lrstChartMetricCoord c ch)
          (x.2, x.1, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ))
          (0, EuclideanSpace.single l (1 : ℝ), 0) := by
      have e3 : fderiv ℝ (pullbackMetricCoefficients (c.metric x.2) ch.symm) x.1
          (EuclideanSpace.single l 1) (EuclideanSpace.single a' 1)
          (EuclideanSpace.single b' 1) =
          fderiv ℝ (fun z => pullbackMetricCoefficients (c.metric x.2) ch.symm z
            (EuclideanSpace.single a' 1) (EuclideanSpace.single b' 1)) x.1
            (EuclideanSpace.single l 1) := by
        have h := (hP.hasFDerivAt.clm_apply
          (hasFDerivAt_const (EuclideanSpace.single a' (1 : ℝ)) x.1)).clm_apply
            (hasFDerivAt_const (EuclideanSpace.single b' (1 : ℝ)) x.1)
        rw [h.fderiv]
        simp
      have e2 : (fun z => pullbackMetricCoefficients (c.metric x.2) ch.symm z
          (EuclideanSpace.single a' 1) (EuclideanSpace.single b' 1)) = fun z =>
          lrstChartMetricCoord c ch
            (x.2, z, EuclideanSpace.single a' (1 : ℝ), EuclideanSpace.single b' (1 : ℝ)) :=
        funext fun z => (hlimG _ _ _).symm
      change fderiv ℝ (pullbackMetricCoefficients (c.metric x.2) ch.symm) x.1
        (EuclideanSpace.single l 1) (EuclideanSpace.single a' 1)
        (EuclideanSpace.single b' 1) = _
      rw [e3, e2]
      exact lrcct_fderiv_mid (hRinf.differentiableAt (by simp)) _
    rw [hlimd]
    exact hd.congr' (hrow.mono fun i hi => hi.symm)
  -- the time vector
  have hτ : ∀ m, Tendsto (fun i => ccpTime Z φ D.map c ch i x m) atTop (𝓝 0) := fun m =>
    mapCInf_tendsto_at (D.time_vector c ch hch) (hreg3 (EuclideanSpace.single m 1))
  -- the Christoffel symbols and the drift
  have hΓ : ∀ k a' b', Tendsto (fun i => ccpChristoffel Z φ D.map c ch i x k a' b') atTop
      (𝓝 (jetChristoffel (regularChartMetricJet c ch x) k a' b')) := by
    intro k a' b'
    unfold ccpChristoffel jetChristoffel
    exact tendsto_finsetSum Finset.univ fun m _ => (hA k m).mul
      ((((hG1 a' b' m).add (hG1 b' a' m)).sub (hG1 m a' b')).div_const 2)
  refine ⟨hA, fun k => ?_⟩
  have h := ((tendsto_finsetSum Finset.univ fun a' _ => tendsto_finsetSum Finset.univ
      fun b' _ => (hA a' b').mul (hΓ k a' b')).neg).add
    (tendsto_finsetSum Finset.univ fun m _ => (hA k m).mul (hτ m))
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

end CoeffTendstoD

end RicciFlow.Bamler.Structure
