/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMetric

/-! # Real variations of a moving disc -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- All radii and angles share a parameter neighborhood.
The first and second tests include both slots of the velocity. -/
def nativeDiscMotionContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (f : E → ℝ) (p v : ℂ → E), IsOpen U → ContDiffOn ℝ 2 f U →
    Continuous p → Continuous v → MapsTo p (closedBall 0 1) U →
    let P := fun (t : ℝ) z => p z + t • v z
    let F := fun t z => f (P t z)
    let D := fun t z => fderiv ℝ f (P t z) (v z)
    let H := fun t z => fderiv ℝ (fderiv ℝ f) (P t z) (v z) (v z)
    ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧
      ContinuousOn (Function.uncurry F) (I ×ˢ closedBall 0 1) ∧
      ContinuousOn (Function.uncurry D) (I ×ˢ closedBall 0 1) ∧
      ContinuousOn (Function.uncurry H) (I ×ˢ closedBall 0 1) ∧
      ∀ t ∈ I, ∀ z ∈ closedBall (0 : ℂ) 1,
        HasDerivAt (fun s => F s z) (D t z) t ∧ HasDerivAt (fun s => D s z) (H t z) t

/-- Pull the open domain back to the parameter product. Compactness
of the closed disc gives a common time interval for the derivatives. -/
theorem native_disc_motion : nativeDiscMotionContract := by
  intro E _ _ U f p v ho hf hp hv hm P F D H
  let K := closedBall (0 : ℂ) 1
  have hc : Continuous (Function.uncurry P) :=
    (hp.comp continuous_snd).add (continuous_fst.smul (hv.comp continuous_snd))
  have hs : {(0 : ℝ)} ×ˢ K ⊆ (Function.uncurry P) ⁻¹' U := by
    rintro ⟨s, z⟩ ⟨ht, hz⟩
    change s = 0 at ht
    change p z + s • v z ∈ U
    rw [ht, zero_smul, add_zero]
    exact hm hz
  obtain ⟨I, _, hi, _, hx, hy, h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (ho.preimage hc) hs
  have ht : MapsTo (Function.uncurry P) (I ×ˢ K) U :=
    fun q hq => h ⟨hq.1, hy hq.2⟩
  have hg : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen ho (by decide)
  have hd := hg.continuousOn.comp hc.continuousOn ht
  have he := (hg.continuousOn_fderiv_of_isOpen ho le_rfl).comp hc.continuousOn ht
  have hw : ContinuousOn (fun q : ℝ × ℂ => v q.2) (I ×ˢ K) :=
    (hv.comp continuous_snd).continuousOn
  refine ⟨I, hi, hx (mem_singleton 0), hf.continuousOn.comp hc.continuousOn ht,
    hd.clm_apply hw, (he.clm_apply hw).clm_apply hw, ?_⟩
  intro t ht' z hz
  have hn : U ∈ 𝓝 (P t z) := ho.mem_nhds (ht (show (t, z) ∈ I ×ˢ K from ⟨ht', hz⟩))
  have hP : HasDerivAt (fun s : ℝ => P s z) (v z) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (v z)).const_add (p z)
  have hD := ((hg.contDiffAt hn).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hP
  refine ⟨((hf.contDiffAt hn).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hP,
    ?_⟩
  exact (hD.clm_apply (hasDerivAt_const t (v z))).congr_deriv (by rw [map_zero, add_zero])

end DifferentialGeometry.PDE.RicciFlow
end
