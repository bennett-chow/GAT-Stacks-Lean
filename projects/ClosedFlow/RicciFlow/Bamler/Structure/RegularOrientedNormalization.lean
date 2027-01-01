/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedUnitSourceScaling
import RicciFlow.Bamler.Structure.RegularOrientationCoverSource
import RicciFlow.Bamler.Structure.SplitStaticRadiusRestriction
import RicciFlow.Bamler.Structure.SelfsimilarGoodScale
import RicciFlow.Bamler.Structure.SelfsimilarScaling
import RicciFlow.Bamler.Structure.StrongSplittingScaling
import RicciFlow.Bamler.Structure.AlmostStaticUnitRescaling
import RicciFlow.Bamler.Entropy.NashLowerTransport
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # Actual orientation and scale normalization on regular kernel slabs

For actual closed bad rows with orientations and regular compact kernel slabs,
select a subsequence, choose a genuine selfsimilar radius bounded below by the
uniform bad-scale count, and canonically rescale the SAME rows and kernels.
The output has all fields of `NormalizedOneSplitStaticCounterexamples`.
The already oriented theorem permits independent model and source universes.
The common-universe theorem constructs the orientation cover internally. Both
retain the explicit regular full-kernel-slab scope; the unrestricted endpoint
producer is not discharged.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Topology
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

private structure RegularOrientedScaleRow {A' : ℝ}
    (B : ClosedUnitRicciSource.{u} E) (ε : ℝ) where
  row : UnitOneSplitStaticCounterexample.{u} E A'
  tolerance_eq : row.tolerance = ε
  comparison : ParabolicCoverComparison B row.source
  time_zero : row.source.time = 0
  orientation : ManifoldOrientation 𝓘(ℝ, E) row.source.data.M 4
  selfsimilar : IsAlmostSelfsimilar row.source.data.S row.source.kernel
    row.source.time row.tolerance 1 row.source.data.basepoint

private theorem exists_regular_oriented_scale_row {A A' : ℝ}
    (B : ClosedUnitRicciSource.{u} E)
    (X : UnitOneSplitStaticCounterexample.{u} E A) (hAA' : A ≤ A')
    (P : ParabolicCoverComparison B X.source) (hP : P.scale = 1)
    (ho : ManifoldOrientation 𝓘(ℝ, E) X.source.data.M 4)
    (hJ : Icc X.source.kernelStart X.source.time ⊆ X.source.domain.regular)
    {ε ρ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hbudget : X.tolerance ≤ ε * ρ ^ 2)
    (hss : IsAlmostSelfsimilar X.source.data.S X.source.kernel X.source.time ε ρ
      X.source.data.basepoint) : Nonempty (RegularOrientedScaleRow (A' := A') B ε) := by
  let C := X.source
  have hab : C.kernelStart < C.time :=
    X.kernel_start_before_unit.trans_lt (sub_lt_self _ (by norm_num : (0 : ℝ) < 1))
  have hT : C.time ∈ C.domain.carrier := C.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
  have hg := C.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  let c := ρ⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hρ.1) 2
  have hscale : Real.sqrt c * ρ = 1 := by
    dsimp only [c]
    rw [Real.sqrt_sq (inv_nonneg.mpr hρ.1.le), inv_mul_cancel₀ hρ.1.ne']
  have hsqrt : Real.sqrt c = ρ⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hρ.1.le)
  let Z := C.parabolicAtPole c hc hT hab hg
  have hband := splitting_band_subset_of_unit_radius_budget (T := C.time)
    X.positive hε.1 hρ hbudget
  have hstart : C.kernelStart ≤ splittingStart C.time ε ρ :=
    X.kernel_start_before.trans
      ((hband ⟨le_rfl, (splitting_time_order (T := C.time) hε.1 hε.2 hρ.1).1.le⟩).1)
  have hnewstart : Z.kernelStart ≤ splittingStart Z.time ε 1 := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hstart C.time) hc.le
    have he := splittingStart_rescaled hc C.time C.time ε ρ
    simpa only [sub_self, mul_zero, hscale, ClosedUnitRicciSource.parabolicAtPole,
      Z] using (hh.trans_eq he.symm)
  have hNold : -A' ≤ pointedNashEntropy C.data.S.base.metric C.kernel
      (C.time - ρ ^ 2) C.time C.data.basepoint := by
    apply pointedNashEntropy_ge_of_reference_le C.data.S C.data.isSolution C.isKernel hg le_rfl
      (Ioo_subset_Icc_self.trans hJ) (hJ.trans C.domain.regular_subset) (NeZero.pos _)
      X.kernel_start_before_unit
      (by nlinarith only [hρ.1, hρ.2])
      (sub_lt_self _ (sq_pos_of_pos hρ.1)) C.data.basepoint
    exact (neg_le_neg hAA').trans X.entropy_lower
  have hclock : c * (C.time - ρ ^ 2 - C.time) = -1 := by
    calc
      c * (C.time - ρ ^ 2 - C.time) = -((ρ⁻¹ * ρ) ^ 2) := by dsimp only [c]; ring
      _ = -1 := by rw [inv_mul_cancel₀ hρ.1.ne']; norm_num
  have hN : -A' ≤ Z.entropy := by
    have he := pointedNashEntropy_parabolic_rescale C.isKernel
      (X.kernel_start_before_unit.trans (by nlinarith only [hρ.1, hρ.2]))
      (sub_lt_self _ (sq_pos_of_pos hρ.1)) le_rfl c hc C.time C.data.basepoint
    simp only [hclock, sub_self, mul_zero] at he
    change -A' ≤ pointedNashEntropy (rescaledMetricFamily C.data.S.base.metric c hc C.time)
      (rescaledKernel (Module.finrank ℝ E) C.kernel c C.time) (0 - 1) 0 C.data.basepoint
    rw [zero_sub, he]
    exact hNold
  have hsplit : Z.oneSplit ε := by
    change IsStronglySplit (rescaledMetricFamily C.data.S.base.metric c hc C.time)
      (rescaledKernel (Module.finrank ℝ E) C.kernel c C.time) 0 ε 1 C.data.basepoint 1
    have hh := (X.split.restrict_unit_radius X.positive hρ hbudget).rescaled hc C.time hε hρ.1
    simpa only [C, sub_self, mul_zero, hscale] using hh
  have hstatic : Z.almostStatic ε := by
    change IsAlmostStatic (parabolicSolution C.data.S C.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) C.kernel c C.time) 0 ε 1 C.data.basepoint
    have hh := (X.static.restrict_radius hρ.1 hρ.2
      (by simpa only [one_pow, mul_one] using hbudget) hε.2).rescaled_unit_of_radius_le_one
      hρ.2 C.time hT
    simpa only [c, C, sub_self, mul_zero] using hh
  have hbad : Z.radius < ENNReal.ofReal ε := by
    rw [(C.parabolicAtPoleComparison c hc hT hab hg).radius]
    change ENNReal.ofReal (Real.sqrt c) * C.radius < ENNReal.ofReal ε
    rw [hsqrt]
    have hm : ENNReal.ofReal ρ⁻¹ * C.radius <
        ENNReal.ofReal ρ⁻¹ * ENNReal.ofReal X.tolerance := by
      simpa only [mul_comm] using ENNReal.mul_lt_mul_left
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr hρ.1)).ne' ENNReal.ofReal_ne_top X.bad_radius
    apply hm.trans_le
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hρ.1.le)]
    apply ENNReal.ofReal_le_ofReal
    calc
      ρ⁻¹ * X.tolerance ≤ ρ⁻¹ * (ε * ρ ^ 2) :=
        mul_le_mul_of_nonneg_left hbudget (inv_nonneg.mpr hρ.1.le)
      _ = ε * ρ := by
        calc
          ρ⁻¹ * (ε * ρ ^ 2) = (ε * ρ) * (ρ⁻¹ * ρ) := by ring
          _ = ε * ρ := by rw [inv_mul_cancel₀ hρ.1.ne', mul_one]
      _ ≤ ε := mul_le_of_le_one_right hε.1.le hρ.2
  let Y : UnitOneSplitStaticCounterexample.{u} E A' :=
    ⟨ε, hε.1, hε.2, Z, hnewstart, hN, hsplit, hstatic, hbad⟩
  have hssnew : IsAlmostSelfsimilar Z.data.S Z.kernel Z.time ε 1 Z.data.basepoint := by
    change IsAlmostSelfsimilar (parabolicSolution C.data.S C.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) C.kernel c C.time) 0 ε 1 C.data.basepoint
    have hh := hss.rescaled C.isKernel hstart le_rfl hc C.time hT
    simpa only [C, sub_self, mul_zero, hscale] using hh
  exact ⟨⟨Y, rfl, P.parabolicTargetOfScaleOne hP c hc hT hab hg, rfl, ho, hssnew⟩⟩

private theorem exists_normalized_from_oriented_regular_comparisons
    {A B : ℝ} (X₀ : ℕ → UnitOneSplitStaticCounterexample.{u} E A)
    (X : ℕ → UnitOneSplitStaticCounterexample.{u} E B)
    (P : ∀ i, ParabolicCoverComparison (X₀ i).source (X i).source)
    (hP : ∀ i, (P i).scale = 1)
    (ho : ∀ i, ManifoldOrientation 𝓘(ℝ, E) (X i).source.data.M 4)
    (hJ : ∀ i, Icc (X i).source.kernelStart (X i).source.time ⊆ (X i).source.domain.regular)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    Nonempty (NormalizedOneSplitStaticCounterexamples X₀) := by
  classical
  let A' := max B 0
  let ε (i : ℕ) := 1 / ((i : ℝ) + 2)
  have hε (i : ℕ) : ε i ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [ε]
    constructor
    · positivity
    · apply (div_lt_one (by positivity)).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  let L (i : ℕ) := (1 / 2 : ℝ) ^ selfsimilarBadScaleBound (Module.finrank ℝ E) A' (ε i) (1 / 2)
  have hL (i : ℕ) : 0 < L i := pow_pos (by norm_num) _
  obtain ⟨ν, hν, hsmall⟩ := extraction_forall_of_eventually
    (fun i => hlim.eventually_lt_const (mul_pos (hε i).1 (sq_pos_of_pos (hL i))))
  have hscale (i : ℕ) : ∃ ρ : ℝ, ρ ∈ Icc (L i) 1 ∧
      IsAlmostSelfsimilar (X (ν i)).source.data.S (X (ν i)).source.kernel
        (X (ν i)).source.time (ε i) ρ (X (ν i)).source.data.basepoint := by
    let C := (X (ν i)).source
    have hg := C.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (hJ (ν i))
    have hN : -A' ≤ C.entropy := (neg_le_neg (le_max_left B 0)).trans (X (ν i)).entropy_lower
    simpa only [mul_one, L] using exists_selfsimilar_scale_in_uniform_interval
      C.data.S C.data.isSolution C.isKernel hg le_rfl
      (Ioo_subset_Icc_self.trans (hJ (ν i))) ((hJ (ν i)).trans C.domain.regular_subset)
      (by simpa only [one_pow] using (X (ν i)).kernel_start_before_unit)
      (hε i) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) C.data.basepoint
      (by simpa only [ClosedUnitRicciSource.entropy, one_pow] using hN)
  choose ρ hρ hss using hscale
  have hrows (i : ℕ) : Nonempty (RegularOrientedScaleRow (A' := A') (X₀ (ν i)).source (ε i)) := by
    have hr : ρ i ∈ Ioc (0 : ℝ) 1 := ⟨(hL i).trans_le (hρ i).1, (hρ i).2⟩
    have hb : (X (ν i)).tolerance ≤ ε i * (ρ i) ^ 2 :=
      (hsmall i).le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hL i).le (hρ i).1 2) (hε i).1.le)
    exact exists_regular_oriented_scale_row (X₀ (ν i)).source (X (ν i)) (le_max_left B 0)
      (P (ν i)) (hP (ν i)) (ho (ν i))
      (hJ (ν i)) (hε i) hr hb (hss i)
  let Y (i : ℕ) := Classical.choice (hrows i)
  refine ⟨⟨A', le_max_right B 0, fun i => (Y i).row, ν, hν,
    fun i => (Y i).comparison, fun i => (Y i).time_zero,
    fun i => (Y i).orientation, fun i => (Y i).selfsimilar, ?_⟩⟩
  have htolerance : (fun i => (Y i).row.tolerance) = ε :=
    funext (fun i => (Y i).tolerance_eq)
  rw [htolerance]
  exact hεlim


omit [NeZero (Module.finrank ℝ E)] in
/-- Full source normalization for the already oriented, regular-slab case.
All rows and kernels are the actual canonically rescaled selected sources.
Only the original tolerance convergence is needed; no covers, selfsimilar
scales, radius collapse, density identities or normalized rows are inputs. -/
theorem exists_normalized_oriented_counterexamples_on_regular_slabs
    {A : ℝ} (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A)
    (ho : ∀ i, ManifoldOrientation 𝓘(ℝ, E) (X i).source.data.M 4)
    (hJ : ∀ i, Icc (X i).source.kernelStart (X i).source.time ⊆ (X i).source.domain.regular)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    Nonempty (NormalizedOneSplitStaticCounterexamples X) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by have hh := (ho 0).dimension_eq; omega⟩
  exact exists_normalized_from_oriented_regular_comparisons X X
    (fun i => ParabolicCoverComparison.refl (X i).source) (fun _ => rfl) ho hJ hlim

private structure RegularOrientedCoverRow {A : ℝ}
    (X : UnitOneSplitStaticCounterexample.{uE} E A) where
  row : UnitOneSplitStaticCounterexample.{uE} E A
  tolerance_eq : row.tolerance = X.tolerance
  comparison : ParabolicCoverComparison X.source row.source
  scale_one : comparison.scale = 1
  orientation : ManifoldOrientation 𝓘(ℝ, E) row.source.data.M 4
  regular_slab : Icc row.source.kernelStart row.source.time ⊆ row.source.domain.regular

omit [NeZero (Module.finrank ℝ E)] in
/-- Orientation is produced internally on the actual closed rows, followed by
actual scale selection and parabolic normalization. The common-universe and
regular-full-kernel-slab scope are explicit. This supplies EVERY field of the
normalization output with no supplied cover, lifted kernel, splitting-test
transport, entropy comparison or selfsimilar scale. -/
theorem exists_normalized_counterexamples_on_regular_slabs_common_universe
    (hdim : Module.finrank ℝ E = 4)
    {A : ℝ} (X : ℕ → UnitOneSplitStaticCounterexample.{uE} E A)
    (hJ : ∀ i, Icc (X i).source.kernelStart (X i).source.time ⊆ (X i).source.domain.regular)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    Nonempty (NormalizedOneSplitStaticCounterexamples X) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hrows (i : ℕ) : Nonempty (RegularOrientedCoverRow (X i)) := by
    by_cases ho : Nonempty (ManifoldOrientation 𝓘(ℝ, E) (X i).source.data.M 4)
    · exact ⟨⟨X i, rfl, ParabolicCoverComparison.refl (X i).source, rfl, ho.some, hJ i⟩⟩
    · let C := X i
      have hab : C.source.kernelStart < C.source.time :=
        C.kernel_start_before_unit.trans_lt (sub_lt_self _ (by norm_num : (0 : ℝ) < 1))
      exact ⟨⟨C.orientationCoverOnRegularSlab hdim ho (hJ i), rfl,
        C.source.orientationCoverOnRegularSlab_comparison hdim ho hab (hJ i), rfl,
        C.source.orientationCoverOnRegularSlab_orientation hdim ho hab (hJ i), hJ i⟩⟩
  let Y (i : ℕ) := Classical.choice (hrows i)
  have htol : Tendsto (fun i => (Y i).row.tolerance) atTop (𝓝 0) := by
    have heq : (fun i => (Y i).row.tolerance) = (fun i => (X i).tolerance) :=
      funext (fun i => (Y i).tolerance_eq)
    rw [heq]
    exact hlim
  exact exists_normalized_from_oriented_regular_comparisons X (fun i => (Y i).row)
    (fun i => (Y i).comparison) (fun i => (Y i).scale_one)
    (fun i => (Y i).orientation) (fun i => (Y i).regular_slab) htol

end RicciFlow.Bamler.Structure
