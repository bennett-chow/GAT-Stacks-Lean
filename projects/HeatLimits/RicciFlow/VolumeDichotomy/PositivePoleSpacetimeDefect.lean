/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PositivePoleUniformEstimates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod

/-! # Spacetime gradient error at the positive pole of the closed diagonal -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem affine_time_nonsingular (a q : ℝ) (hq : 0 < q) :
    Measure.QuasiMeasurePreserving (fun t : ℝ => (t-a)/q) volume volume := by
  have ht := quasiMeasurePreserving_add_right (volume : Measure ℝ) (-a)
  have hd := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hq.ne')
  simpa only [Function.comp_def, smul_eq_mul, sub_eq_add_neg, div_eq_inv_mul] using hd.comp ht

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Reparametrizing the original measurable kernel on any compact slab below
the pole preserves measurability of the original squared-gradient defect. -/
theorem transportedKernelDefect_measurable (hn : normalizedGradientRicciSoliton g f)
    (μ : M → ℝ → Measure M) (hk : FixedModelKernelInputs hn μ)
    {Q a l u : ℝ} (hQ : 0 < Q) (ha : a < Q) (hlu : l ≤ u) (hu : u < a) (x : M)
    (hf : 0 < f x) (hF : 0 < scalarCanonicalPotential hn (a / Q) x) :
    AEStronglyMeasurable (transportedKernelDefect hn μ hQ a x) (volume.restrict (Icc l u)) := by
  let d := scalarCanonicalPotential hn (a / Q) x / f x
  let φ := canonicalPoleDiffeomorph hn (a / Q)
  let p := φ x
  let q := Q-a
  let t := fun s : ℝ => (s-a)/q
  have hq : 0 < q := sub_pos.mpr ha
  have hd : 0 < d := div_pos hF hf
  have hp : 0 < f p := by
    change 0 < (1 - a / Q) * f p at hF
    exact pos_of_mul_pos_right hF (sub_pos.mpr ((div_lt_one hQ).mpr ha)).le
  have hmono : Monotone t := fun _ _ huv => div_le_div_of_nonneg_right (by gcongr) hq.le
  have hneg : t u < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hu) hq
  have ht := (affine_time_nonsingular a q hq).restrict
    (show MapsTo t (Icc l u) (Icc (t l) (t u)) from hmono.mapsTo_Icc)
  have hmeas := hk.defect_time_measurable p (f p / d) (t l) (t u) (div_pos hp hd)
    (hmono hlu) hneg
  apply (hmeas.comp_quasiMeasurePreserving ht).congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hsa := hs.2.trans_lt hu
  have he : MeasurableEmbedding (φ.symm : M → M) := φ.symm.toHomeomorph.measurableEmbedding
  change _ = ∫ y, _ ∂(μ p (t s)).map φ.symm
  rw [he.integral_map]
  apply integral_congr_ae
  filter_upwards with y
  have hgrad := centered_gradient_rebase_at_pole hn hQ ha (hsa.trans ha) x (φ.symm y) hf hF
  change _ = d * normGradSqFun _ _ (φ (φ.symm y)) at hgrad
  rw [φ.apply_symm_apply] at hgrad
  rw [hgrad, rescaled_centered_gradient_eq hn hq (by linarith : s-a < q) p y hp]
  field_simp [hd.ne', hp.ne']
end

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace CenteredSmoothFlowChart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
  {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The uncut caloric coordinate on an actual escaping sequence has vanishing
integrated gradient error on every fixed slab strictly below the positive pole. -/
theorem transported_spacetime_defect_zero (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (μ : M → ℝ → Measure M) (hk : FixedModelKernelInputs hn μ)
    {x : ℕ → M} {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
    (hh : 0 < h) (hsmall : h < m / 4)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
      (-h) h (by linarith) r R)
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    {l u a : ℝ} (ha : a ∈ Icc 0 (h / 2)) (hlu : l ≤ u) (hu : u < a) :
    let D := fun n => transportedKernelDefect hn μ (hm.trans_le (hfloor (c.seq n))) a (x (c.seq n))
    (∀ᶠ n in atTop, IntegrableOn (D n) (Icc l u)) ∧
      Tendsto (fun n => ∫ s in Icc l u, D n s) atTop (𝓝 0) := by
  intro D
  obtain ⟨hd,_,_⟩ := c.shifted_pole_parameters hn hm hfloor hh hsmall hf hq
    (fun _ => a) (fun _ => ha)
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (D n) (volume.restrict (Icc l u)) := by
    filter_upwards [hd.eventually_const_lt (by norm_num : (0 : ℝ) < 1),
      (hf.comp c.seq_strict.tendsto_atTop).eventually_gt_atTop 0] with n hd₀ hf₀
    exact transportedKernelDefect_measurable hn μ hk _ (by linarith [ha.2,hfloor (c.seq n)])
      hlu hu _ hf₀ ((div_pos_iff_of_pos_right hf₀).1 hd₀)
  have hbound (b : ℝ) (hb : 0 < b) : ∀ᶠ n in atTop, ∀ s ∈ Icc l u, D n s ≤ b := by
    have hw := c.transported_defect_uniform_on_window hn hdim μ hk hm hfloor hh hsmall hf hq ha
      (show 0 ≤ a-l by linarith) hb
    filter_upwards [hw] with n hn'
    intro s hs
    exact hn' s ⟨by linarith [hs.1],hs.2.trans_lt hu⟩
  have hnn (n : ℕ) (s : ℝ) : 0 ≤ D n s := integral_nonneg (fun _ => abs_nonneg _)
  have hi : ∀ᶠ n in atTop, IntegrableOn (D n) (Icc l u) := by
    filter_upwards [hmeas,hbound 1 zero_lt_one] with n hn' hb
    apply (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono' hn'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Real.norm_of_nonneg (hnn n s)] using hb s hs
  refine ⟨hi,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (integral_nonneg (hnn n))
  · intro b hb
    let δ := b / (u-l+1)
    have hpos : 0 < u-l+1 := by linarith
    have hδ : 0 < δ := div_pos hb hpos
    filter_upwards [hi,hbound δ hδ] with n hi' hδ'
    have hle := setIntegral_mono_on hi' (integrableOn_const (C := δ) measure_Icc_lt_top.ne)
      measurableSet_Icc hδ'
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hlu] at hle
    have he : (u-l+1)*δ = b := by dsimp only [δ]; field_simp
    linarith

end CenteredSmoothFlowChart
end RicciFlow.VolumeDichotomy
