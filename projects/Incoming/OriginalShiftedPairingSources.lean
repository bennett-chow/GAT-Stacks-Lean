/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedPairing
import OriginalPointwiseRowLowerSources

/-! # Fixed-test differentiation of the moving generator -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- D r t is the generator at time r applied to the fixed forward slice
at t. The diagonal need only exist on the good set, including the two
chosen endpoints. No differentiation of the reverse path in H is required. -/
def nativeWeakGeneratorPairingContract : Prop :=
  ∀ (s b c : ℝ) (J : Set ℝ), s < b → b < c → s ∈ J → b ∈ J →
    ∀ (p : ℝ → H →L[ℝ] ℝ) (u : ℝ → H) (D : ℝ → ℝ → H) (W : ℝ → H) (G : ℝ → ℝ),
      ContinuousOn p (Icc s c) → AbsolutelyContinuousOnInterval u s b →
      (∀ t ∈ Icc s b, p t (u t) = p s (u s)) →
      IntegrableOn G (Ioo s b) →
      (∀ᵐ t ∂volume.restrict (Ioo s b), t ∈ J ∧ HasDerivAt u (D t t) t ∧
        ∀ r ∈ Icc t c, ‖D r t - D t t‖ ≤ G t * (r - t)) →
      (∀ t ∈ J, t ∈ Icc s b → ContinuousOn (fun r => D r t) (Icc t c) ∧
        Tendsto (fun r => (r - t)⁻¹ • (D r t - D t t)) (𝓝[>] t) (𝓝 (W t)) ∧
        ∀ y ∈ Icc t c, p t (u t) - p y (u t) = ∫ r in t..y, p r (D r t)) →
      IntegrableOn (fun t => p t (W t)) (Ioo s b) ∧
        p b (D b b) - p s (D s s) = ∫ t in Ioo s b, p t (W t)

/-- Differentiate the pairing using the variation of the generator on
each fixed slice. The time derivative of the forward path is used almost
everywhere, separately from the endpoint values of the generator. -/
theorem native_weak_generator_pairing (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    nativeWeakGeneratorPairingContract H := by
  intro s b c J hs hb hjs hjb p u D W G hp hu he hg hd hw
  have hsc := (hs.trans hb).le
  let q := fun r => p (projIcc s c hsc r)
  have hq : Continuous q := hp.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun r => (projIcc s c hsc r).2
  have heq (r : ℝ) (hr : r ∈ Icc s c) : q r = p r := by
    simp only [q, projIcc_of_mem _ hr]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := s) (b := c)).exists_bound_of_continuousOn hp
  let R := fun t r => q r (D r t - D t t)
  rw [← heq b ⟨hs.le, hb.le⟩, ← heq s ⟨le_rfl, hsc⟩]
  refine native_shifted_pairing H s b c J hs hb hjs hjb q u (fun t => D t t)
    (fun t => p t (W t)) (fun t => K * G t) R hq hu ?_
    ((show Integrable G (volume.restrict (Ioo s b)) from hg).const_mul K) ?_ ?_
  · intro t ht
    rw [heq t ⟨ht.1, ht.2.trans hb.le⟩, heq s ⟨le_rfl, hsc⟩]
    exact he t ht
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t h ht
    refine ⟨h.1, h.2.1, ?_⟩
    intro r hr
    have hrc : r ∈ Icc s c := ⟨ht.1.le.trans hr.1, hr.2⟩
    unfold R
    rw [heq r hrc, ← Real.norm_eq_abs, mul_assoc]
    exact ((p r).le_opNorm _).trans (mul_le_mul (hK r hrc) (h.2.2 r hr)
      (norm_nonneg _) ((norm_nonneg _).trans (hK r hrc)))
  intro t hj ht
  obtain ⟨hc, hl, hf⟩ := hw t hj ht
  have htc : t ∈ Icc s c := ⟨ht.1, ht.2.trans hb.le⟩
  refine ⟨hq.continuousOn.clm_apply (hc.sub continuousOn_const), ?_, ?_⟩
  · rw [← heq t htc]
    have hpair : Continuous (fun y : ℝ × H => q y.1 y.2) :=
      (hq.comp continuous_fst).clm_apply continuous_snd
    have hm := (hpair.tendsto (t, W t)).comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hl)
    simpa only [R, Function.comp_def, id_eq, map_smul, smul_eq_mul, div_eq_inv_mul] using hm
  intro y hy
  rw [heq t htc, heq y ⟨ht.1.trans hy.1, hy.2⟩, hf y hy]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hy.1]
  intro r hr
  simp only [R]
  rw [heq r ⟨ht.1.trans hr.1, hr.2.trans hy.2⟩, map_sub]
  abel

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_weak_generator_pairing))

end DifferentialGeometry.PDE.RicciFlow
end
