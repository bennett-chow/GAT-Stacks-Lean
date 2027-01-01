/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarDefectL1Transport
import RicciFlow.Bamler.Structure.ScalarDefectGoodTime

/-! # The scalar almost-soliton identity in L1

Bamler III `Lem_integral_soliton_id`, with an explicit error tending to
zero, arbitrary base time and scale, and the actual conjugate kernel.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- An explicit modulus for the scalar almost-soliton identity. -/
def scalarSolitonL1Error (n : ℕ) (Y δ : ℝ) : ℝ :=
  3 * δ + 2 * Real.sqrt δ * Real.sqrt (scalarDefectSquareTimeConstant n Y + 2 * Y ^ 2)

theorem tendsto_scalarSolitonL1Error_zero (n : ℕ) (Y : ℝ) :
    Tendsto (scalarSolitonL1Error n Y) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (scalarSolitonL1Error n Y) := by
    unfold scalarSolitonL1Error
    fun_prop
  simpa only [scalarSolitonL1Error, mul_zero, Real.sqrt_zero, zero_mul, add_zero] using hc.tendsto 0

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Nearly constant pointed W entropy implies the scalar L1 soliton
identity at the outer time. The error is uniform in the flow, scale and basepoint. -/
theorem integral_abs_scalar_defect_le_of_W_near_constant
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T τ₀ Y W δ : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - τ₀) (hτ₀ : 0 < τ₀) (hTb : T ≤ b) (p : M)
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4)) (hW : W ∈ Icc (-Y) 0)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p)
    (hnear : ∀ τ ∈ Icc (δ * τ₀) τ₀,
      |densityWEntropy (S.base.metric (T - τ)) τ (fun x => K p T x (T - τ)) - W| ≤ δ) :
    (∫ x, |perelmanDifferentialBracket (S.base.metric (T - τ₀)) τ₀
      (kernelPotential S.base.metric K (T - τ₀) T p) x - W|
      ∂conjugateKernelMeasure S.base.metric K T p (T - τ₀)) ≤
        scalarSolitonL1Error (Module.finrank ℝ E) Y δ := by
  let r := Real.sqrt (2 * δ * τ₀)
  let C := scalarDefectSquareTimeConstant (Module.finrank ℝ E) Y + 2 * Y ^ 2
  have hδpos := hδ.1
  have hδτ : 0 < δ * τ₀ := mul_pos hδpos hτ₀
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 2 * δ * τ₀ := Real.sq_sqrt (by positivity)
  have hsmall : 4 * δ * τ₀ ≤ τ₀ := by
    nlinarith only [mul_le_mul_of_nonneg_right hδ.2 hτ₀.le]
  have har : a ≤ T - 2 * r ^ 2 := by rw [hr2]; linarith only [ha, hsmall]
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hmono : AntitoneOn
      (fun τ => pointedNashEntropy S.base.metric K (T - τ) T p) (Ioc 0 (T - a)) := by
    simpa only [SolutionOn.family_metric] using
      pointedNashEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier hn p
  have hNr : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p := by
    apply hN.trans
    apply hmono
    · refine ⟨by positivity, ?_⟩
      rw [hr2]
      linarith only [ha, hsmall]
    · exact ⟨hτ₀, by linarith only [ha]⟩
    · rw [hr2]
      linarith only [hsmall]
  obtain ⟨t, ht, hbound⟩ := exists_time_integral_scalar_defect_sq_le
    S hS hflow hcarrier hg hK har hr hTb p W hNr
  have htime : δ * τ₀ ≤ T - t ∧ T - t ≤ 2 * δ * τ₀ := by
    have hl := ht.1
    have hu := ht.2
    rw [hr2] at hl hu
    constructor <;> linarith only [hl, hu]
  have htT : t < T := by linarith only [htime.1, hδτ]
  have helapsed : τ₀ / 2 ≤ t - (T - τ₀) := by linarith only [htime.2, hsmall]
  have hst : T - τ₀ < t := by linarith only [helapsed, hτ₀]
  have hY : 0 ≤ Y := by linarith only [hW.1, hW.2]
  have hWsq : W ^ 2 ≤ Y ^ 2 := by
    have habs : |W| ≤ Y := by rw [abs_of_nonpos hW.2]; linarith only [hW.1]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg W) hY).mpr habs
  have hsquare : (∫ x, (perelmanDifferentialBracket (S.base.metric t) (T - t)
      (kernelPotential S.base.metric K t T p) x - W) ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ C := by
    dsimp only [C]
    linarith only [hbound, hWsq]
  have hEs : |densityWEntropy (S.base.metric (T - τ₀)) (T - (T - τ₀))
      (fun x => K p T x (T - τ₀)) - W| ≤ δ := by
    simpa only [sub_sub_cancel] using hnear τ₀ ⟨by linarith only [hsmall, hδτ], le_rfl⟩
  have hEt : |densityWEntropy (S.base.metric t) (T - t) (fun x => K p T x t) - W| ≤ δ := by
    simpa only [sub_sub_cancel] using
      hnear (T - t) ⟨htime.1, by linarith only [htime.2, hsmall, hδτ]⟩
  have hL1 := integral_abs_scalar_defect_le_of_later_square_bound
    S hS hflow hg hK hTb ha hst htT p hEs hEt hsquare
  have hratio : (T - t) / (t - (T - τ₀)) ≤ 4 * δ := by
    apply (div_le_iff₀ (sub_pos.mpr hst)).mpr
    have hh := mul_le_mul_of_nonneg_left helapsed (show 0 ≤ 4 * δ by positivity)
    nlinarith only [hh, htime.2]
  have hsqrt : Real.sqrt ((T - t) / (t - (T - τ₀))) ≤ 2 * Real.sqrt δ := by
    have hh := Real.sqrt_le_sqrt hratio
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
    norm_num at hh ⊢
    exact hh
  have he := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg C)
  simp only [sub_sub_cancel] at hL1
  dsimp only [scalarSolitonL1Error]
  linarith only [hL1, he]

end RicciFlow.Bamler.Structure
