/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Bamler.Structure.SelfsimilarScaling
import RicciFlow.Bamler.Structure.UnitEndpointEntropyGap

/-! # Canonical blow-down of the produced outward scale

All three tests transport on the same manifold, with the literal rescaled
supplied kernel and the entire original time carrier. In particular the
normalized scalar test becomes the literal unit test; no unscaled scalar
inequality at the old large radius is asserted. Entropy and the original
two-sided curvature radius have their exact scaling laws.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

/-- The actual simultaneous tests at any positive outward scale produce
literal unit tests on its canonical blow-down, including the SAME supplied
kernel's entropy and the original full-carrier two-sided radius. -/
theorem ClosedUnitRicciSource.parabolicAtPole_two_split_static_selfsimilar
    (X : ClosedUnitRicciSource.{u} E) {η s : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hs : 0 < s) (hT : X.time ∈ X.domain.carrier)
    (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (ha : X.kernelStart ≤ splittingStart X.time η s)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel X.time η s X.data.basepoint y)
    (hst : IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time η s X.data.basepoint)
    (hss : IsAlmostSelfsimilar X.data.S X.kernel X.time η s X.data.basepoint) :
    let c := s⁻¹ ^ 2
    let hc : 0 < c := pow_pos (inv_pos.mpr hs) 2
    let Z := X.parabolicAtPole c hc hT hab hg
    Z.time = 0 ∧
      Z.kernelStart ≤ splittingStart Z.time η 1 ∧
      Icc Z.kernelStart Z.time ⊆ Z.domain.regular ∧
      Z.entropy = pointedNashEntropy X.data.S.base.metric X.kernel
        (X.time - s ^ 2) X.time X.data.basepoint ∧
      Z.radius = ENNReal.ofReal s⁻¹ * X.radius ∧
      IsStrongSplittingMap Z.data.S.base.metric Z.kernel Z.time η 1 Z.data.basepoint
        (rescaledSplittingCoordinates c X.time y) ∧
      Z.almostStatic η ∧
      IsAlmostSelfsimilar Z.data.S Z.kernel Z.time η 1 Z.data.basepoint := by
  dsimp only
  let c := s⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hs) 2
  let Z := X.parabolicAtPole c hc hT hab hg
  have hsqrt : Real.sqrt c = s⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hs.le)
  have hscale : Real.sqrt c * s = 1 := by rw [hsqrt, inv_mul_cancel₀ hs.ne']
  have hnewstart : Z.kernelStart ≤ splittingStart Z.time η 1 := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right ha X.time) hc.le
    have he := splittingStart_rescaled hc X.time X.time η s
    simpa only [sub_self, mul_zero, hscale, ClosedUnitRicciSource.parabolicAtPole,
      Z] using (hh.trans_eq he.symm)
  have hage : X.kernelStart ≤ X.time - s ^ 2 := by
    have hi := (one_le_inv₀ hη.1).mpr hη.2.le
    have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg s)
    dsimp only [splittingStart] at ha
    linarith only [ha, hh]
  have hclock : c * (X.time - s ^ 2 - X.time) = -1 := by
    calc
      c * (X.time - s ^ 2 - X.time) = -((s⁻¹ * s) ^ 2) := by dsimp only [c]; ring
      _ = -1 := by rw [inv_mul_cancel₀ hs.ne']; norm_num
  have hsplit : IsStrongSplittingMap Z.data.S.base.metric Z.kernel Z.time η 1
      Z.data.basepoint (rescaledSplittingCoordinates c X.time y) := by
    change IsStrongSplittingMap (rescaledMetricFamily X.data.S.base.metric c hc X.time)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint _
    convert! hy.rescaled hc X.time hη hs using 1
    simp only [sub_self, mul_zero, hscale]
    rfl
  have hstatic : Z.almostStatic η := by
    change IsAlmostStatic (parabolicSolution X.data.S X.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint
    apply (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp
    simpa only [sub_self, mul_zero, hscale] using hst.rescaled hc X.time hT
  have hssnew : IsAlmostSelfsimilar Z.data.S Z.kernel Z.time η 1 Z.data.basepoint := by
    change IsAlmostSelfsimilar (parabolicSolution X.data.S X.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint
    simpa only [sub_self, mul_zero, hscale] using
      hss.rescaled X.isKernel ha le_rfl hc X.time hT
  refine ⟨rfl, hnewstart, X.parabolicAtPole_regular_slab c hc hT hab hg hJ,
    X.parabolicAtPole_entropy_eq c hc hT hab hg hage
      (sub_lt_self _ (sq_pos_of_pos hs)) hclock, ?_, hsplit, hstatic, hssnew⟩
  rw [(X.parabolicAtPoleComparison c hc hT hab hg).radius]
  change ENNReal.ofReal (Real.sqrt c) * X.radius = _
  rw [hsqrt]

/-- At a normalized picked point with original radius at most one, the
produced condition `η s > 1` makes the actual blow-down radius strictly
smaller than its tolerance. This uses the full original two-sided radius. -/
theorem ClosedUnitRicciSource.parabolicAtPole_radius_lt_of_one_lt_tolerance_mul
    (X : ClosedUnitRicciSource.{u} E) {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hT : X.time ∈ X.domain.carrier) (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    (hR : X.radius ≤ 1) (hbudget : 1 < η * s) :
    (X.parabolicAtPole (s⁻¹ ^ 2) (pow_pos (inv_pos.mpr hs) 2) hT hab hg).radius <
      ENNReal.ofReal η := by
  have hi : s⁻¹ < η := by
    simpa only [one_div] using (div_lt_iff₀ hs).mpr hbudget
  rw [(X.parabolicAtPoleComparison (s⁻¹ ^ 2) (pow_pos (inv_pos.mpr hs) 2)
    hT hab hg).radius]
  change ENNReal.ofReal (Real.sqrt (s⁻¹ ^ 2)) * X.radius < _
  rw [Real.sqrt_sq (inv_nonneg.mpr hs.le)]
  have hm : ENNReal.ofReal s⁻¹ * X.radius ≤ ENNReal.ofReal s⁻¹ := by
    simpa only [mul_one] using mul_le_mul_right hR (ENNReal.ofReal s⁻¹)
  exact hm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hi)

/-- The same original entropy at the outward age has a uniform negative gap
when the normalized original radius is at most one and `η s > 1`. Literal unit
staticity, the rescaled bad radius and the unit entropy admission are derived.
No near-maximal entropy, extra forward slab, splitting or selfsimilarity input
is needed for this negative direction. -/
theorem exists_negative_entropy_gap_on_actual_outward_static_scales
    (hdim : Module.finrank ℝ E = 4) :
    ∃ ε η₀ : ℝ, 0 < ε ∧ 0 < η₀ ∧
      ∀ X : ClosedUnitRicciSource.{u} E, ∀ η ∈ Ioo 0 η₀, ∀ s : ℝ, 0 < s →
        X.time ∈ X.domain.carrier → X.kernelStart < X.time →
        MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time →
        X.kernelStart ≤ splittingStart X.time η s →
        IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time η s X.data.basepoint →
        X.radius ≤ 1 → 1 < η * s →
        pointedNashEntropy X.data.S.base.metric X.kernel
          (X.time - s ^ 2) X.time X.data.basepoint < -ε := by
  obtain ⟨ε, ηgap, hε, hηgap, hgap⟩ :=
    exists_negative_entropy_gap_of_actual_almostStatic_bad_radius.{u} hdim
  refine ⟨ε, min 1 ηgap, hε, lt_min (by norm_num) hηgap, ?_⟩
  intro X η hη s hs hT hab hg ha hst hR hbudget
  have hηunit : η ∈ Ioo (0 : ℝ) 1 :=
    ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩
  let c := s⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hs) 2
  let Z := X.parabolicAtPole c hc hT hab hg
  have hsqrt : Real.sqrt c = s⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hs.le)
  have hscale : Real.sqrt c * s = 1 := by rw [hsqrt, inv_mul_cancel₀ hs.ne']
  have hstart : Z.kernelStart ≤ splittingStart Z.time η 1 := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right ha X.time) hc.le
    have he := splittingStart_rescaled hc X.time X.time η s
    simpa only [sub_self, mul_zero, hscale, ClosedUnitRicciSource.parabolicAtPole,
      Z] using (hh.trans_eq he.symm)
  have hinv : 1 ≤ η⁻¹ := (one_le_inv₀ hηunit.1).mpr hηunit.2.le
  have hstartunit : Z.kernelStart ≤ Z.time - 1 :=
    hstart.trans (by simpa only [splittingStart, one_pow, mul_one] using
      sub_le_sub_left hinv Z.time)
  have hstatic : Z.almostStatic η := by
    change IsAlmostStatic (parabolicSolution X.data.S X.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint
    apply (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp
    simpa only [sub_self, mul_zero, hscale] using hst.rescaled hc X.time hT
  have hbad : Z.radius < ENNReal.ofReal η :=
    X.parabolicAtPole_radius_lt_of_one_lt_tolerance_mul hη.1 hs hT hab hg hR hbudget
  have hnegative := hgap Z η
    ⟨hη.1, hη.2.trans_le (min_le_right _ _)⟩ hstartunit hstatic hbad
  have hage : X.kernelStart ≤ X.time - s ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg s)
    dsimp only [splittingStart] at ha
    linarith only [ha, hh]
  have hclock : c * (X.time - s ^ 2 - X.time) = -1 := by
    calc
      c * (X.time - s ^ 2 - X.time) = -((s⁻¹ * s) ^ 2) := by dsimp only [c]; ring
      _ = -1 := by rw [inv_mul_cancel₀ hs.ne']; norm_num
  have he : Z.entropy = pointedNashEntropy X.data.S.base.metric X.kernel
      (X.time - s ^ 2) X.time X.data.basepoint :=
    X.parabolicAtPole_entropy_eq c hc hT hab hg hage
      (sub_lt_self _ (sq_pos_of_pos hs)) hclock
  rw [he] at hnegative
  exact hnegative

end RicciFlow.Bamler.Structure
