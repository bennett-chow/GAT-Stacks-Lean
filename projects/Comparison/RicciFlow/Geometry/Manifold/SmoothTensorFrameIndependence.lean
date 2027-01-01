/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorTopology
import RicciFlow.Analysis.Calculus.SmoothProductJetContinuity

/-!
# Independence of smooth tensor charts and frames

The smooth topology is detected in any covering family of genuine smooth
chart/frame pairs. Both the base charts and the local tensor frames may change.
Smooth frame-change coefficients are differentiated in every order.
-/

noncomputable section

open Bundle Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor0SBundle

namespace SmoothTensorTopology

variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace P]

/-- An arbitrary smooth local frame and chart give a chart/frame pair on their
open overlap, without requiring the frame domain to be a chart source. -/
def ChartFrame.ofLocalFrame (e : SmoothMapTopology.Chart E M) {U : Set M}
    (hU : IsOpen U)
    (s : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E)) →
      (x : M) → Tensor0SSpace 2 𝓘(ℝ, E) x)
    (hs : IsLocalFrameOn 𝓘(ℝ, E) (Tensor0SModel 2 ℝ E) ∞ s U) :
    ChartFrame E M where
  chart := ⟨e.val.restr U, restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E)) e.prop hU⟩
  frame := s
  isFrame := hs.mono (by
    intro x hx
    exact interior_subset hx.2)

/-- The overlap construction uses exactly the chart/frame domain intersection. -/
@[simp]
theorem ChartFrame.ofLocalFrame_source (e : SmoothMapTopology.Chart E M) {U : Set M}
    (hU : IsOpen U)
    (s : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E)) →
      (x : M) → Tensor0SSpace 2 𝓘(ℝ, E) x)
    (hs : IsLocalFrameOn 𝓘(ℝ, E) (Tensor0SModel 2 ℝ E) ∞ s U) :
    (ChartFrame.ofLocalFrame e hU s hs).chart.val.source = e.val.source ∩ U := by
  simp [ChartFrame.ofLocalFrame, hU.interior_eq]

private theorem continuous_joint_componentJet_of_cover
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (B : Set (ChartFrame E M))
    (hcover : ∀ x : M, ∃ b ∈ B, x ∈ b.chart.val.source)
    (hjet : ∀ b ∈ B, ∀ i j, Continuous fun z : P × b.chart.val.target =>
      componentJet b i j (A z.1) z.2)
    (a : ChartFrame E M) (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (n : ℕ) :
    Continuous fun z : P × a.chart.val.target => componentJet a i n (A z.1) z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨b, hbB, hb⟩ := hcover (a.chart.val.symm z.2)
  let U : Set E := a.chart.val.target ∩ a.chart.val.symm ⁻¹' b.chart.val.source
  have hU : IsOpen U := a.chart.val.symm.continuousOn.isOpen_inter_preimage
    a.chart.val.open_target b.chart.val.open_source
  have hzU : (z.2 : E) ∈ U := ⟨z.2.prop, hb⟩
  let φ : E → E := b.chart.val ∘ a.chart.val.symm
  have hφ : ContDiffOn ℝ ∞ φ U :=
    ((contMDiffOn_of_mem_maximalAtlas b.chart.prop).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas a.chart.prop).mono inter_subset_left)
      fun _ hx => hx.2).contDiffOn
  have hφmap : MapsTo φ U b.chart.val.target := fun _ hx => b.chart.val.map_source hx.2
  let f := fun j p => (component b j (A p) ∘ b.chart.val.symm) ∘ φ
  let g := fun j x => a.isFrame.coeff i (a.chart.val.symm x)
    (b.frame j (a.chart.val.symm x))
  have hf (j) (p) : ContDiffOn ℝ ∞ (f j p) U :=
    (contDiffOn_component b j (A p)).comp hφ hφmap
  have hfj (j) (k : ℕ) : Continuous fun q : P × U =>
      iteratedFDerivWithin ℝ k (f j q.1) U q.2 :=
    continuous_iteratedFDerivWithin_comp_right hU b.chart.val.open_target hφ hφmap
      (fun p => contDiffOn_component b j (A p)) (fun k => hjet b hbB j k) k
  have hg (j) : ContDiffOn ℝ ∞ (g j) U := by
    have hc := a.isFrame.contMDiffOn_coeff_of_subset
      (a.chart.val.open_source.inter b.chart.val.open_source) inter_subset_left
      (b.frame j) ((b.isFrame.contMDiffOn j).mono inter_subset_right) i
    exact (hc.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas a.chart.prop).mono inter_subset_left)
      (fun x hx => ⟨a.chart.val.map_target hx.1, hx.2⟩)).contDiffOn
  have hgj (j) (k : ℕ) : Continuous fun q : P × U =>
      iteratedFDerivWithin ℝ k (g j) U q.2 :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((hg j).continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn)).comp continuous_snd
  have hprod (j) (k : ℕ) : Continuous fun q : P × U =>
      iteratedFDerivWithin ℝ k (fun x => f j q.1 x * g j x) U q.2 :=
    continuous_iteratedFDerivWithin_mul hU (hf j) (fun _ => hg j) (hfj j) (hgj j) k
  have hsum : Continuous fun q : P × U =>
      iteratedFDerivWithin ℝ n (fun x => ∑ j, f j q.1 x * g j x) U q.2 :=
    continuous_iteratedFDerivWithin_finsetSum hU Finset.univ
      (fun j _ p => (hf j p).mul (hg j)) (fun j _ k => hprod j k) n
  have heq (p : P) (x : E) (hx : x ∈ U) :
      iteratedFDerivWithin ℝ n (fun y => ∑ j, f j p y * g j y) U x =
        componentJet a i n (A p) ⟨x, hx.1⟩ := by
    have hgerm : (fun y => ∑ j, f j p y * g j y) =ᶠ[𝓝 x]
        (component a i (A p) ∘ a.chart.val.symm) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have h := congrArg (a.isFrame.coeff i (a.chart.val.symm y))
        (b.isFrame.coeff_sum_eq (fun x => A p x) hy.2)
      simp only [f, g, φ, Function.comp_apply,
        component, map_sum, map_smul, smul_eq_mul] at h ⊢
      rw [b.chart.val.left_inv hy.2]
      exact h.symm
    rw [iteratedFDerivWithin_of_isOpen n hU hx, componentJet_apply,
      iteratedFDerivWithin_of_isOpen n a.chart.val.open_target hx.1]
    exact (hgerm.iteratedFDeriv ℝ n).eq_of_nhds
  let S : Set (P × a.chart.val.target) := {q | (q.2 : E) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_subtype_val.comp continuous_snd)
  have hcont : ContinuousOn
      (fun q : P × a.chart.val.target => componentJet a i n (A q.1) q.2) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun q : S => ((q.val.1, ⟨q.val.2, q.prop⟩) : P × U)) :=
      continuous_subtype_val.fst.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val.snd).subtype_mk _)
    exact (hsum.comp hmap).congr fun q => heq q.val.1 q.val.2 q.prop
  exact hcont.continuousAt (hS.mem_nhds hzU)

/-- Any covering family of smooth charts and genuine smooth local tensor frames
detects continuity through joint continuity of all its component derivatives. -/
theorem continuous_iff_joint_componentJet_of_cover
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (B : Set (ChartFrame E M))
    (hcover : ∀ x : M, ∃ b ∈ B, x ∈ b.chart.val.source) :
    Continuous A ↔ ∀ b ∈ B, ∀ i j,
      Continuous fun z : P × b.chart.val.target => componentJet b i j (A z.1) z.2 := by
  constructor
  · intro h b _ i j
    exact (continuous_iff_joint_componentJet A).mp h b i j
  · intro h
    exact (continuous_iff_joint_componentJet A).mpr
      (continuous_joint_componentJet_of_cover A B hcover h)

/-- Replacing all smooth charts and frames by any covering collection leaves
the actual smooth tensor topology unchanged. -/
theorem topology_eq_iInf_of_cover (B : Set (ChartFrame E M))
    (hcover : ∀ x : M, ∃ b ∈ B, x ∈ b.chart.val.source) :
    (instTopologicalSpace :
      TopologicalSpace (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))) =
      ⨅ (b : ChartFrame E M) (_ : b ∈ B)
        (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ),
        TopologicalSpace.induced (componentJet b i j) inferInstance := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun b => le_iInf fun _ => le_iInf fun i => le_iInf fun j =>
      iInf_le_of_le b (iInf_le_of_le i (iInf_le _ j))
  · let tB : TopologicalSpace (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :=
      ⨅ (b : ChartFrame E M) (_ : b ∈ B)
        (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ),
        TopologicalSpace.induced (componentJet b i j) inferInstance
    have hid : Continuous[tB, instTopologicalSpace] (id :
        Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) →
          Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) := by
      let : TopologicalSpace (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) := tB
      apply (continuous_iff_joint_componentJet_of_cover id B hcover).mpr
      intro b hb i j
      let : LocallyCompactSpace b.chart.val.target :=
        b.chart.val.open_target.isOpenEmbedding_subtypeVal.locallyCompactSpace
      have hj : Continuous (componentJet b i j) :=
        continuous_iff_le_induced.mpr
          (iInf_le_of_le b (iInf_le_of_le hb (iInf_le_of_le i (iInf_le _ j))))
      exact (hj.comp continuous_fst).eval continuous_snd
    exact continuous_id_iff_le.mp hid

end SmoothTensorTopology
