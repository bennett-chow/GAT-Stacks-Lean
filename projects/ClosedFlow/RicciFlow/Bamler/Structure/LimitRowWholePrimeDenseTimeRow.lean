/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioCentreSpeed
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.Variance.GaussianTail

/-! # Short backward kernels on the slab pair of a limit row stay near the base point

Bamler II (Inventiones 2023), Lemma 9.19(a) (`Lem_HK_regular_weak`), read on the slab pair of
a smooth limit row; Bamler I, arXiv:2008.07093v3, `H_n`-centres.

* `LimitRow.slab_wassersteinOnePrimal_dirac_le_of_center`: on the slab pair,
  `d_{W₁}(ν_{a;𝔱b}, δ_b) ≤ d(c, b) + √(H_n τ)` for an `H_n`-centre `c` of the row kernel, for
  every `b` strictly after the slab start (the argument of `LimitRow.slab_wassersteinOnePrimal_le`
  in `Thm1560RowSlabGaussianProof`, whose import closure is not used here).
* `LimitRow.exists_slab_wassersteinOnePrimal_dirac_le`: there is `C = C(n)` such that if `a` and
  `b` lie over the same row point, `shiftStart < 𝔱b ≤ 𝔱a < 0`, `𝔱a - 𝔱b ≤ r²` and
  `r < r_Rm(a)` (at the untranslated time `T + 𝔱a`), then
  `d_{W₁}(ν_{a;𝔱b}, δ_b) ≤ C √τ + 2 √(H_n τ)`, `τ = 𝔱a - 𝔱b`
  (from `LimitRow.exists_edist_center_le`, Lemma 9.19(a) on the row).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.SmoothFlow
open scoped ENNReal Topology NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

private local instance (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- Integral of a constant plus a function against a probability measure. -/
theorem lintegral_const_add_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {C : ℝ≥0∞} {g : α → ℝ≥0∞} :
    ∫⁻ v, (C + g v) ∂μ = C + ∫⁻ v, g v ∂μ := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- The row start lies strictly below `T + s` for `shiftStart < s`. -/
theorem start_lt_of_shiftStart_lt (X : LimitRow.{u} E Y) {s : ℝ} (hs : X.shiftStart < s) :
    splittingStart X.T X.tolerance 1 < X.T + s := by
  have h1 := X.shiftStart_eq
  linarith

/-- **The slab transport distance to a point mass, through an `H_n`-centre.** For slab points
`b` before `a`, with `b` strictly after the slab start, and an `H_n`-centre `c` of the row
kernel of `a` at `T + 𝔱b`, `d_{W₁}(ν_{a;𝔱b}, δ_b) ≤ d_{T + 𝔱b}(c, b) + √(H_n (𝔱a - 𝔱b))`. -/
theorem slab_wassersteinOnePrimal_dirac_le_of_center [NeZero (Module.finrank ℝ E)]
    (X : LimitRow.{u} E Y) (a b : X.slabPair.flow.SpaceTime) (hba : b.time ≤ a.time)
    (hs : X.shiftStart < (b.time : ℝ)) (c : X.M)
    (hc : IsHnCenter X.S.base.metric X.K a.point.val (X.T + a.time) (X.T + b.time) c) :
    wassersteinOnePrimal (X.slabPair.flow.kernelProbability _ _ hba a.point)
        (Measure.dirac b.point).toProbabilityMeasure ≤
      ENNReal.ofReal ((riemannianEDistOf (X.S.base.metric (X.T + b.time)) c
        b.point.val).toReal +
        Real.sqrt (Hn (Module.finrank ℝ E) * ((a.time : ℝ) - b.time))) := by
  set s : Icc X.shiftStart 0 := b.time with hsdef
  set t : Icc X.shiftStart 0 := a.time with htdef
  have hstart := X.start_lt_of_shiftStart_lt hs
  have hst' : X.T + (s : ℝ) ≤ X.T + t := by
    have : (s : ℝ) ≤ t := hba
    linarith
  have htb : X.T + (t : ℝ) ≤ X.T := by linarith [t.2.2]
  have hmean := IsHnCenter.mean_distance_le X.heatKernel hstart.le htb hc
  rw [show X.T + (t : ℝ) - (X.T + s) = t - s by ring] at hmean
  have hker : (X.slabPair.flow.kernel s t hba a.point).map Subtype.val =
      conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s) := by
    refine (ofConjugateHeatFlowSupport_map_kernel X.slabConjugate s t hba a.point).trans ?_
    exact (metricFlowOfRicciFlowOn_kernel ordConnected_Icc X.shift_isRicciFlowOn
      X.shift_isEvolvingHeatKernelOn hba a.point.val).trans
        (X.shift_conjugateKernelMeasure_gen t _ s)
  have hprob : IsProbabilityMeasure
      (conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) :=
    X.heatKernel.isProbabilityMeasure_conjugate hstart.le hst' htb a.point.val
  have hmetric : X.shiftMetric s = X.S.base.metric (X.T + s) := X.shiftMetric_apply s
  have hed : ∀ v w : X.M, edist (α := X.slabFlow.Slice s) v w =
      ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + s)) v w).toReal := by
    intro v w
    have hne : edist (α := X.slabFlow.Slice s) v w ≠ ⊤ := edist_ne_top _ _
    have he : edist (α := X.slabFlow.Slice s) v w =
        riemannianEDistOf (X.S.base.metric (X.T + s)) v w := by
      change riemannianEDistOf (X.shiftMetric s) v w = _
      rw [hmetric]
    rw [he] at hne ⊢
    rw [ENNReal.ofReal_toReal hne]
  have hint : Integrable (fun y => (riemannianEDistOf (X.S.base.metric (X.T + s)) c y).toReal)
      (conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) := by
    let : PseudoMetricSpace X.M := (X.S.base.metric (X.T + s)).toPseudoMetricSpace
    have hcont : Continuous (fun y => dist c y) := continuous_const.dist continuous_id
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]
  have hiso := X.slabConjugate.restrictSupport_isometry s
  have hme := X.slabConjugate.restrictSupport_measurableEmbedding s
  have hfm : Measurable fun v : X.slabFlow.Slice s =>
      edist (α := X.slabFlow.Slice s) b.point.val v :=
    (continuous_const.edist continuous_id).measurable
  calc ∫⁻ y, edist b.point y ∂(X.slabPair.flow.kernelProbability s t hba a.point :
        Measure (X.slabPair.flow.Slice s))
      = ∫⁻ y, edist (α := X.slabFlow.Slice s) b.point.val y.val
          ∂(X.slabPair.flow.kernel s t hba a.point) := by
        refine lintegral_congr fun y => ?_
        exact (hiso.edist_eq b.point y).symm
    _ = ∫⁻ v, edist (α := X.slabFlow.Slice s) b.point.val v
          ∂((X.slabPair.flow.kernel s t hba a.point).map Subtype.val) :=
        (lintegral_map hfm hme.measurable).symm
    _ = ∫⁻ v : X.M, edist (α := X.slabFlow.Slice s) b.point.val v
          ∂(conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) := by
        rw [hker]
        rfl
    _ ≤ ∫⁻ v : X.M, (edist (α := X.slabFlow.Slice s) b.point.val c +
          edist (α := X.slabFlow.Slice s) c v)
          ∂(conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) :=
        lintegral_mono fun v => edist_triangle _ _ _
    _ = edist (α := X.slabFlow.Slice s) b.point.val c +
          ∫⁻ v : X.M, ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + s)) c v).toReal
          ∂(conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) := by
        exact lintegral_const_add_of_isProbabilityMeasure.trans
          (congrArg _ (lintegral_congr fun v => hed c v))
    _ = ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + s)) c b.point.val).toReal +
          ENNReal.ofReal (∫ v, (riemannianEDistOf (X.S.base.metric (X.T + s)) c v).toReal
          ∂(conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s))) := by
        refine congrArg₂ (· + ·)
          ((edist_comm (α := X.slabFlow.Slice s) _ _).trans (hed c b.point.val)) ?_
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
    _ ≤ ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + s)) c b.point.val).toReal +
          ENNReal.ofReal (Real.sqrt (Hn (Module.finrank ℝ E) * ((t : ℝ) - s))) := by
        gcongr
    _ = _ := (ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).symm

/-- **Short backward kernels on the slab pair stay near the base point** (Bamler II,
Lemma 9.19(a), on the slab pair of a limit row). There is `C > 0`, depending only on
`n = dim E`, such that on every limit row, for slab points `a`, `b` over the same row point
with `shiftStart < 𝔱b ≤ 𝔱a < 0`, `𝔱a - 𝔱b ≤ r²` and `r < r_Rm(a)` at the row time `T + 𝔱a`,
`d_{W₁}(ν_{a;𝔱b}, δ_b) ≤ C √(𝔱a - 𝔱b) + 2 √(H_n (𝔱a - 𝔱b))`. -/
theorem exists_slab_wassersteinOnePrimal_dirac_le [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : ℝ} (X : LimitRow.{u} E Y) (a b : X.slabPair.flow.SpaceTime)
      (hba : b.time ≤ a.time), a.point.val = b.point.val →
      X.shiftStart < (b.time : ℝ) → (a.time : ℝ) < 0 → ∀ {r : ℝ}, 0 < r →
      (a.time : ℝ) - b.time ≤ r ^ 2 →
      ENNReal.ofReal r < curvatureRadius X.S a.point.val (X.T + a.time) →
      wassersteinOnePrimal (X.slabPair.flow.kernelProbability _ _ hba a.point)
          (Measure.dirac b.point).toProbabilityMeasure ≤
        ENNReal.ofReal (C * Real.sqrt ((a.time : ℝ) - b.time) +
          2 * Real.sqrt (Hn (Module.finrank ℝ E) * ((a.time : ℝ) - b.time))) := by
  obtain ⟨C, hC, hcen⟩ := LimitRow.exists_edist_center_le.{u} (E := E)
  refine ⟨C, hC, ?_⟩
  intro Y X a b hba hab hs ha r hr hgap hrad
  have hstart := X.start_lt_of_shiftStart_lt hs
  have hba' : ((b.time : ℝ)) ≤ a.time := hba
  have hst' : X.T + (b.time : ℝ) ≤ X.T + a.time := by linarith
  have htb : X.T + (a.time : ℝ) ≤ X.T := by linarith
  obtain ⟨c, hc⟩ := X.heatKernel.exists_isHnCenter X.locallySmooth
    (fun q hq x v => by
      have hh := (metricDerivAt X.S X.isSolutionOn ⟨q, X.regularSlab hq⟩ x v v).deriv
      simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
        metricRicciAt_apply_eq_ricciTensor] using hh.symm.le)
    hstart.le hst' htb a.point.val
  have hW := X.slab_wassersteinOnePrimal_dirac_le_of_center a b hba hs c hc
  have hd := hcen X a.point.val hr hstart hst' (by linarith) (by
    rw [show X.T + (a.time : ℝ) - (X.T + b.time) = a.time - b.time by ring]
    exact hgap) hrad c hc
  rw [show X.T + (a.time : ℝ) - (X.T + b.time) = a.time - b.time by ring] at hd
  have hd' := ENNReal.toReal_le_of_le_ofReal (by positivity) hd
  have hcomm : riemannianEDistOf (X.S.base.metric (X.T + b.time)) c b.point.val =
      riemannianEDistOf (X.S.base.metric (X.T + b.time)) a.point.val c :=
    (riemannianEDistOf_comm _ _ _).trans
      (congrArg (fun z => riemannianEDistOf (X.S.base.metric (X.T + b.time)) z c) hab.symm)
  have key : (riemannianEDistOf (X.S.base.metric (X.T + b.time)) c b.point.val).toReal ≤
      C * Real.sqrt ((a.time : ℝ) - b.time) +
        Real.sqrt (Hn (Module.finrank ℝ E) * ((a.time : ℝ) - b.time)) := by
    rw [hcomm]
    exact hd'
  refine hW.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

end LimitRow

end RicciFlow.Bamler.Structure
