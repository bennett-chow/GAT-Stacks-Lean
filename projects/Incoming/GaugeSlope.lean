/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the affine reference gauge.
-/
import GaugeRatio

/-! # Transform the actual log density of the adapted measure

The gauge adds b/2 to the log density and ddᶜ b to the slope.
Everything is differentiated in one fixed preferred chart.
-/

noncomputable section
open Set Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "J" => canonicalRealTangentJ (E := F) (M := V)

private theorem gauge_model_add {P Q : F → ℝ} {z : F}
    (hP : ContDiffAt ℝ ∞ P z) (hQ : ContDiffAt ℝ ∞ Q z) (u w : F) :
    modelDdc (fun y => P y + Q y) z u w = modelDdc P z u w + modelDdc Q z u w := by
  have h₁ : fderiv ℝ (fun y => P y + Q y) =ᶠ[𝓝 z]
      fun y => fderiv ℝ P y + fderiv ℝ Q y := by
    filter_upwards [(hP.of_le (m := 1) (by simp)).eventually (by simp),
      (hQ.of_le (m := 1) (by simp)).eventually (by simp)] with y hp hq
    exact fderiv_fun_add (hp.differentiableAt one_ne_zero) (hq.differentiableAt one_ne_zero)
  have hp : DifferentiableAt ℝ (fderiv ℝ P) z :=
    (hP.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hq : DifferentiableAt ℝ (fderiv ℝ Q) z :=
    (hQ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  unfold modelDdc
  rw [h₁.fderiv_eq, fderiv_fun_add hp hq]
  simp only [_root_.add_apply]
  ring

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- Recover the transformed log density on a full neighborhood from
the locally prescribed measure and the continuous reference ratio. -/
theorem gauge_log_germ (E : Module.Basis Iₙ ℂ F) (h : SmoothRiemannianMetric II V)
    {R : V → ℝ} (hc : Continuous R) (hp : ∀ y, 0 < R y)
    (b : C^∞⟮II, V; ℝ⟯) (v : V) (P : F → ℝ) (hP : ContDiffAt ℝ ∞ P (chartAt F v v))
    (he : HasVolumeGerm (adaptedVolume h R) E v (Real.exp ∘ P)) :
    HasVolumeGerm (gaugeVolume (adaptedVolume h R) b) E v
      (Real.exp ∘ (fun y => P y + (1/2 : ℝ) * b ((chartAt F v).symm y))) := by
  let c := chartAt F v
  let D := adaptedDensity E h R v
  let R' := fun y => Real.exp (b y / 2) * R y
  have hg := log_density_germ E h hc v P hP he
  have hd : ContinuousAt D (c v) := by
    have ht := c.map_source (mem_chart_source F v)
    exact (hc.continuousAt.comp (c.continuousAt_symm ht)).mul
      (continuousAt_const.mul ((MixedTrace.chartGramDensity_continuousOn h c
        (IsManifold.chart_mem_maximalAtlas v) (complexRealBasis (E := F) E)).continuousAt
          (c.open_target.mem_nhds ht)))
  have hv : 0 < D (c v) := by
    unfold D c
    rw [adapted_density_center]
    exact mul_pos (hp v) (klt_coefficient_pos E h v)
  have hi : adaptedDensity E h R' v =ᶠ[𝓝 (c v)]
      Real.exp ∘ (fun y => P y + (1/2 : ℝ) * b (c.symm y)) := by
    filter_upwards [hg, hd.eventually (lt_mem_nhds hv)] with y hy hpos
    change Real.exp (b (c.symm y) / 2) * R (c.symm y) * _ =
      Real.exp (P y + (1/2 : ℝ) * b (c.symm y))
    rw [mul_assoc, show P y = Real.log (D y) from hy, Real.exp_add,
      Real.exp_log (show 0 < D y from hpos), mul_comm,
      show (1/2 : ℝ) * b (c.symm y) = b (c.symm y) / 2 by ring]
    rfl
  obtain ⟨s, hsub, ho, hvs⟩ := mem_nhds_iff.mp hi.eventually
  refine ⟨s, ho, hvs, ?_⟩
  have hc' : Continuous R' :=
    (Real.continuous_exp.comp (b.contMDiff.continuous.div_const 2)).mul hc
  have hmap := map_adapted_density E h hc' v
  dsimp only at hmap
  rw [gauge_volume h hc b.contMDiff.continuous]
  change (Measure.map (chartAt F v)
    ((adaptedVolume h R').restrict (chartAt F v).source)).restrict s = _
  rw [hmap, restrict_withDensity ho.measurableSet, restrict_withDensity ho.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  exact congrArg ENNReal.ofReal (hsub hz)

/-- A Bott–Chern correction of the slope gives precisely the new
affine curvature equation for the rescaled Borel measure. -/
theorem gauge_slope (E : Module.Basis Iₙ ℂ F) (h : SmoothRiemannianMetric II V)
    {R : V → ℝ} (hc : Continuous R) (hp : ∀ y, 0 < R y)
    (b : C^∞⟮II, V; ℝ⟯) (χ χ' : Form F V 2)
    (hχ : χ = χ' + manifoldDdc J b b.contMDiff)
    (hold : ∀ v : V, ∃ P : F → ℝ, ContDiffAt ℝ ∞ P (chartAt F v v) ∧
      HasVolumeGerm (adaptedVolume h R) E v (Real.exp ∘ P) ∧
      ∀ u w : TangentSpace II v, χ' v ![u, w] = 2 * modelDdc P (chartAt F v v) u w) :
    ∀ v : V, ∃ P : F → ℝ, ContDiffAt ℝ ∞ P (chartAt F v v) ∧
      HasVolumeGerm (gaugeVolume (adaptedVolume h R) b) E v (Real.exp ∘ P) ∧
      ∀ u w : TangentSpace II v, χ v ![u, w] = 2 * modelDdc P (chartAt F v v) u w := by
  intro v
  let c := chartAt F v
  let Q := fun y => (1/2 : ℝ) * b (c.symm y)
  obtain ⟨P, hP, he, hval⟩ := hold v
  have hc' := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := II) (n := ∞) v)
    (c.map_source (mem_chart_source F v))
  have hQ : ContDiffAt ℝ ∞ Q (c v) :=
    contDiffAt_const.mul ((b.contMDiff _).comp (c v) hc').contDiffAt
  refine ⟨fun y => P y + Q y, hP.add hQ, gauge_log_germ E h hc hp b v P hP he, ?_⟩
  intro u w
  have hloc : localDdc (fun y => (1/2 : ℝ) * b y) v u w = modelDdc Q (c v) u w :=
    localDdc_eq_modelDdc _ v u w
  rw [localDdc_const_mul] at hloc
  rw [hχ]
  erw [gauge_model_add hP hQ u w]
  change χ' v ![u, w] + manifoldDdc J b b.contMDiff v ![u, w] =
    2 * (modelDdc P (c v) u w + modelDdc Q (c v) u w)
  rw [hval, manifoldDdc_eq_localDdc, ← hloc]
  unfold c
  ring

end MMPCheck
end
