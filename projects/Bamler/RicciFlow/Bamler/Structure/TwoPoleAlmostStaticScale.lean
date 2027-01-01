/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.TwoPoleAlmostStatic
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Bamler.Structure.SelfsimilarScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScaling
import RicciFlow.Analysis.Heat.Evolving.KernelProbabilityScaling

/-! # Two-pole scale-normalized almost-staticity at arbitrary radius

The actual original flow and kernel are canonically rescaled to unit radius.
The existing unit theorem supplies the analytic argument; exact normalized
transport returns the first-pole conclusion at the original radius.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- Two original almost-selfsimilar poles imply scale-normalized almost-staticity
of the first pole. The threshold is the same radius-independent unit threshold;
all rescaled geometry and estimates are constructed from the original inputs. -/
theorem IsAlmostSelfsimilar.isScaleNormalizedAlmostStatic_of_two_poles
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ ε r Y D β w : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hsecond : IsAlmostSelfsimilar S K U δ r q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsep : β * r ^ 2 ≤ U - T) (hgap : U - T ≤ β⁻¹ * r ^ 2)
    (hsmall : δ ≤ twoPoleAlmostStaticThreshold (Module.finrank ℝ E) Y D β ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hw : w ∈ Icc (T - β⁻¹ * r ^ 2) T) :
    let horder : T ≤ U :=
      sub_nonneg.mp ((mul_nonneg hβ.le (sq_nonneg r)).trans hsep)
    let hδβ := (hsmall.trans
      (twoPoleAlmostStaticThreshold_le (Module.finrank ℝ E) Y D β ε).1).trans
        (initialCrossPotentialThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by
        rw [abs_of_nonpos (sub_nonpos.mpr horder)]
        linarith only [hgap])
      (by simpa only [min_eq_left horder] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D * r →
    IsScaleNormalizedAlmostStatic S K T ε r p := by
  dsimp only
  intro hD
  have hr := h.radius_pos
  have hδ := h.epsilon_pos
  have horder : T ≤ U := sub_nonneg.mp ((mul_nonneg hβ.le (sq_nonneg r)).trans hsep)
  have hs : splittingStart T δ r < T :=
    sub_lt_self _ (mul_pos (inv_pos.mpr hδ) (sq_pos_of_pos hr))
  have hab : a < b := (ha.trans_lt hs).trans_le hTb
  have hT : T ∈ J.carrier := h.time_domain ⟨hs.le, le_rfl⟩
  have haU : a ≤ splittingStart U δ r :=
    ha.trans (sub_le_sub_right horder (δ⁻¹ * r ^ 2))
  let c : ℝ := r⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hr) 2
  have hscale : Real.sqrt c * r = 1 := by
    dsimp only [c]
    rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hcR : c * r ^ 2 = 1 := by
    dsimp only [c]
    field_simp [hr.ne']
  let S' := parabolicSolution S T c hc hT
  let K' := rescaledKernel (Module.finrank ℝ E) K c T
  have hS' : IsSolutionOn S' := parabolicSolution_isSolutionOn S hS T c hc hT
  have hK' : IsEvolvingHeatKernel S'.base.metric (c * (a - T)) (c * (b - T)) K' :=
    hK.rescaled hab hg hc T
  have hg' : MetricFamilyLocallySmoothOn S'.base.metric (c * (a - T)) (c * (b - T)) :=
    hg.rescaled hc T
  have hflow' : Ioo (c * (a - T)) (c * (b - T)) ⊆
      (parabolicInterval J T c hT).regular := by
    intro t ht
    change T + t / c ∈ J.regular
    apply hflow
    have hl := div_lt_div_of_pos_right ht.1 hc
    have hu := div_lt_div_of_pos_right ht.2 hc
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl hu
    constructor <;> linarith only [hl, hu]
  have hcarrier' : Icc (c * (a - T)) (c * (b - T)) ⊆
      (parabolicInterval J T c hT).carrier := by
    intro t ht
    change T + t / c ∈ J.carrier
    apply hcarrier
    have hl := div_le_div_of_nonneg_right ht.1 hc.le
    have hu := div_le_div_of_nonneg_right ht.2 hc.le
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl hu
    constructor <;> linarith only [hl, hu]
  have h' : IsAlmostSelfsimilar S' K' (c * (T - T)) δ 1 p := by
    simpa only [hscale] using h.rescaled hK ha hTb hc T hT
  have hsecond' : IsAlmostSelfsimilar S' K' (c * (U - T)) δ 1 q := by
    simpa only [hscale] using hsecond.rescaled hK haU hUb hc T hT
  have ha' : c * (a - T) ≤ splittingStart (c * (T - T)) δ 1 := by
    have hh := splittingStart_rescaled hc T T δ r
    rw [hscale] at hh
    rw [hh]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ha T) hc.le
  have hTb' : c * (T - T) ≤ c * (b - T) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hTb T) hc.le
  have hUb' : c * (U - T) ≤ c * (b - T) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hUb T) hc.le
  have hsep' : β ≤ c * (U - T) - c * (T - T) := by
    simp only [sub_self, mul_zero, sub_zero]
    calc
      β = c * (β * r ^ 2) := by rw [mul_left_comm, hcR, mul_one]
      _ ≤ c * (U - T) := mul_le_mul_of_nonneg_left hsep hc.le
  have hgap' : c * (U - T) - c * (T - T) ≤ β⁻¹ := by
    simp only [sub_self, mul_zero, sub_zero]
    calc
      c * (U - T) ≤ c * (β⁻¹ * r ^ 2) := mul_le_mul_of_nonneg_left hgap hc.le
      _ = β⁻¹ := by rw [mul_left_comm, hcR, mul_one]
  have hanchor' : -Y ≤ pointedNashEntropy S'.base.metric K'
      (c * (T - T) - 1) (c * (T - T)) p := by
    have hi := (one_le_inv₀ hδ).mpr h.epsilon_lt_one.le
    have hm := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
    have has := ha
    dsimp only [splittingStart] at has
    have har : a ≤ T - r ^ 2 := by linarith only [has, hm]
    have ht : c * (T - T) - 1 = c * (T - r ^ 2 - T) := by
      rw [← hcR]
      ring
    change -Y ≤ pointedNashEntropy (rescaledMetricFamily S.base.metric c hc T) K'
      (c * (T - T) - 1) (c * (T - T)) p
    rw [ht, pointedNashEntropy_rescaled hK har
      (sub_lt_self _ (sq_pos_of_pos hr)) hTb hc T]
    exact hanchor
  have hwscaled : c * (w - T) ∈ Icc (c * (T - T) - β⁻¹) (c * (T - T)) := by
    have hl := mul_le_mul_of_nonneg_left (sub_le_sub_right hw.1 T) hc.le
    have hu := mul_le_mul_of_nonneg_left (sub_le_sub_right hw.2 T) hc.le
    have he : c * (T - β⁻¹ * r ^ 2 - T) = c * (T - T) - β⁻¹ := by
      calc
        _ = c * (T - T) - β⁻¹ * (c * r ^ 2) := by ring
        _ = _ := by rw [hcR, mul_one]
    rw [he] at hl
    exact ⟨hl, hu⟩
  have hδβ := (hsmall.trans
    (twoPoleAlmostStaticThreshold_le (Module.finrank ℝ E) Y D β ε).1).trans
      (initialCrossPotentialThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
  have hwvalid := distanceExpansion_initial_time_valid hβ hδ hδβ ha
    (by rw [abs_of_nonpos (sub_nonpos.mpr horder)]; linarith only [hgap])
    (by simpa only [min_eq_left horder] using hw)
  let μ := conjugateKernelProbability S.base.metric K hK hwvalid.1 hwvalid.2.1 hTb p
  let ν := conjugateKernelProbability S.base.metric K hK hwvalid.1 hwvalid.2.2 hUb q
  have hfinite : riemannianWassersteinOne (S.base.metric w) μ ν ≠ ⊤ :=
    riemannianWassersteinOne_ne_top _ _ _
  have hD₀ : 0 ≤ D * r := ENNReal.toReal_nonneg.trans hD
  have hDn : 0 ≤ D := (mul_nonneg_iff_of_pos_right hr).mp hD₀
  have hDext : riemannianWassersteinOne (S.base.metric w) μ ν ≤ ENNReal.ofReal (D * r) := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact ENNReal.ofReal_le_ofReal hD
  have hW := conjugateKernel_wassersteinOne_rescaled hK hc T hK'
    hwvalid.1 hwvalid.2.1 hTb hwvalid.2.2 hUb p q
  have hscaled := mul_le_mul' (le_refl (ENNReal.ofReal (Real.sqrt c))) hDext
  have hcost : ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (D * r) =
      ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    calc
      Real.sqrt c * (D * r) = D * (Real.sqrt c * r) := by ring
      _ = D := by rw [hscale, mul_one]
  rw [hcost] at hscaled
  have hstatic : IsAlmostStatic S' K' (c * (T - T)) ε 1 p := by
    apply h'.isAlmostStatic_unit_of_two_poles hsecond' hS' hK' hg' hflow' hcarrier'
      ha' hTb' hUb' hβ hε hsep' hgap' hsmall hanchor' hwscaled
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hscaled
    rw [ENNReal.toReal_ofReal hDn] at hh
    exact (congrArg ENNReal.toReal hW).le.trans hh
  apply (isScaleNormalizedAlmostStatic_rescaled_iff S K T ε r p hc T hT).mp
  rw [hscale]
  exact (isScaleNormalizedAlmostStatic_one_iff S' K' (c * (T - T)) ε p).mpr hstatic

end RicciFlow.Bamler.Structure
