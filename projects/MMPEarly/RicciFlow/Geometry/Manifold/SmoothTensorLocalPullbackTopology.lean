/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Tensor.SmoothTensorLocalPullback
import RicciFlow.Geometry.Manifold.SmoothTensorPullbackTopology
import DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization

/-!
# Actual tensor pullback and descent in the full smooth topology

Fixed local coordinate maps and all spatial component jets prove continuity
for arbitrary smooth pullback maps. Actual local inverse germs recover every
component jet of a family along a surjective local diffeomorphism. Tensors are
not assumed symmetric or positive, and parameters need no countability.
-/

noncomputable section
open Bundle Set Topology Filter ChartedSpace IsManifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

namespace SmoothTensorTopology

variable {E M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)

private theorem continuousAt_joint_componentJet_of_localPullback
    {P : Type*} [TopologicalSpace P]
    (D : Set M) (hD : IsOpen D) (f : M → N)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f D)
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) (hA : Continuous A)
    (B : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))
    (hB : ∀ p x, x ∈ D → ∀ v : Fin 2 → TangentSpace 𝓘(ℝ, E) x,
      B p x v = A p (f x) (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (v j)))
    (a : ChartFrame E M) (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (n : ℕ)
    (z : P × a.chart.val.target) (hz : a.chart.val.symm z.2 ∈ D) :
    ContinuousAt (fun q : P × a.chart.val.target => componentJet a i n (B q.1) q.2) z := by
  classical
  obtain ⟨b, hb⟩ := exists_chartFrame (E := E) (f (a.chart.val.symm z.2))
  obtain ⟨V, hV⟩ := b.isFrame.exists_contMDiffSection_eqOn_nhd b.chart.val.open_source hb
  obtain ⟨W, hWV, hW, hzW⟩ := mem_nhds_iff.mp hV
  let U₀ : Set E := a.chart.val.target ∩ a.chart.val.symm ⁻¹' D
  have hU₀ : IsOpen U₀ := a.chart.val.continuousOn_symm.isOpen_inter_preimage
    a.chart.val.open_target hD
  have hbase : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f ∘ a.chart.val.symm) U₀ :=
    hf.comp ((contMDiffOn_symm_of_mem_maximalAtlas a.chart.prop).mono inter_subset_left)
      fun _ hx => hx.2
  let U : Set E := U₀ ∩ (f ∘ a.chart.val.symm) ⁻¹' (b.chart.val.source ∩ W)
  have hU : IsOpen U := hbase.continuousOn.isOpen_inter_preimage hU₀
    (b.chart.val.open_source.inter hW)
  have hzU : (z.2 : E) ∈ U := ⟨⟨z.2.prop, hz⟩, hb, hzW⟩
  let φ : E → E := b.chart.val ∘ f ∘ a.chart.val.symm
  have hφ : ContDiffOn ℝ ∞ φ U :=
    ((contMDiffOn_of_mem_maximalAtlas b.chart.prop).comp
      (hbase.mono inter_subset_left) fun _ hx => hx.2.1).contDiffOn
  have hφmap : MapsTo φ U b.chart.val.target := fun _ hx => b.chart.val.map_source hx.2.1
  let F := fun j p => (component b j (A p) ∘ b.chart.val.symm) ∘ φ
  let G := fun j x => a.isFrame.coeff i (a.chart.val.symm x)
    (localPullbackValue f (a.chart.val.symm x) (V j (f (a.chart.val.symm x))))
  have hF (j) (p) : ContDiffOn ℝ ∞ (F j p) U :=
    (contDiffOn_component b j (A p)).comp hφ hφmap
  have hFj (j) (k : ℕ) : Continuous fun q : P × U =>
      iteratedFDerivWithin ℝ k (F j q.1) U q.2 :=
    continuous_iteratedFDerivWithin_comp_right hU b.chart.val.open_target hφ hφmap
      (fun p => contDiffOn_component b j (A p))
      (fun k => (SmoothTensorTopology.continuous_iff_joint_componentJet A).mp hA b j k) k
  have hG (j) : ContDiffOn ℝ ∞ (G j) U := by
    have hs : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun x => TotalSpace.mk' (Tensor0SModel 2 ℝ E) x
          (localPullbackValue f x (V j (f x)))) (a.chart.val.source ∩ D) := by
      intro x hx
      exact (contMDiffAt_localPullbackValue f (V j) x
        (hf.contMDiffAt (hD.mem_nhds hx.2))).contMDiffWithinAt
    have hc := a.isFrame.contMDiffOn_coeff_of_subset
      (a.chart.val.open_source.inter hD) inter_subset_left
      (fun x => localPullbackValue f x (V j (f x))) hs i
    exact (hc.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas a.chart.prop).mono
        (inter_subset_left.trans inter_subset_left))
      (fun x hx => ⟨a.chart.val.map_target hx.1.1, hx.1.2⟩)).contDiffOn
  have hGj (j) (k : ℕ) : Continuous fun q : P × U =>
      iteratedFDerivWithin ℝ k (G j) U q.2 :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((hG j).continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn)).comp continuous_snd
  have hprod (j) (k : ℕ) : Continuous fun q : P × U =>
      iteratedFDerivWithin ℝ k (fun x => F j q.1 x * G j x) U q.2 :=
    continuous_iteratedFDerivWithin_mul hU (hF j) (fun _ => hG j) (hFj j) (hGj j) k
  have hsum : Continuous fun q : P × U =>
      iteratedFDerivWithin ℝ n (fun x => ∑ j, F j q.1 x * G j x) U q.2 :=
    continuous_iteratedFDerivWithin_finsetSum hU Finset.univ
      (fun j _ p => (hF j p).mul (hG j)) (fun j _ k => hprod j k) n
  have heq (p : P) (x : E) (hx : x ∈ U) :
      iteratedFDerivWithin ℝ n (fun y => ∑ j, F j p y * G j y) U x =
        componentJet a i n (B p) ⟨x, hx.1.1⟩ := by
    have hgerm : (fun y => ∑ j, F j p y * G j y) =ᶠ[𝓝 x]
        (component a i (B p) ∘ a.chart.val.symm) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hv (j) : V j (f (a.chart.val.symm y)) =
          b.frame j (f (a.chart.val.symm y)) := hWV hy.2.2 j
      have hyb : f (a.chart.val.symm y) ∈ b.chart.val.source := hy.2.1
      have hfield : B p (a.chart.val.symm y) =
          ∑ j, component b j (A p) (f (a.chart.val.symm y)) •
            localPullbackValue f (a.chart.val.symm y) (V j (f (a.chart.val.symm y))) := by
        apply tensor0SSpace_ext 2 (a.chart.val.symm y)
        intro slots
        rw [hB p _ hy.1.2]
        have hs := congrArg (fun T => T (fun j =>
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (a.chart.val.symm y) (slots j)))
          (b.isFrame.coeff_sum_eq (fun q => A p q) hy.2.1)
        simpa only [Tensor0SSpace.sum_apply, Tensor0SSpace.smul_apply,
          localPullbackValue_apply_slots, hv, component, Function.comp_apply] using hs
      have hc := congrArg (a.isFrame.coeff i (a.chart.val.symm y)) hfield
      simp only [map_sum, map_smul, smul_eq_mul] at hc
      simp only [F, G, φ, Function.comp_apply, component]
      rw [b.chart.val.left_inv hyb]
      exact hc.symm
    rw [iteratedFDerivWithin_of_isOpen n hU hx, componentJet_apply,
      iteratedFDerivWithin_of_isOpen n a.chart.val.open_target hx.1.1]
    exact (hgerm.iteratedFDeriv ℝ n).eq_of_nhds
  let S : Set (P × a.chart.val.target) := {q | (q.2 : E) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_subtype_val.comp continuous_snd)
  have hcont : ContinuousOn
      (fun q : P × a.chart.val.target => componentJet a i n (B q.1) q.2) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun q : S => ((q.val.1, ⟨q.val.2, q.prop⟩) : P × U)) :=
      continuous_subtype_val.fst.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val.snd).subtype_mk _)
    exact (hsum.comp hmap).congr fun q => heq q.val.1 q.val.2 q.prop
  exact hcont.continuousAt (hS.mem_nhds hzU)


/-- Actual tensor pullback by a fixed smooth map is continuous in every spatial jet. -/
theorem continuous_localPullbackLM
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯) :
    Continuous (localPullbackLM π₀) := by
  apply (continuous_iff_joint_componentJet _).mpr
  intro a i n
  rw [continuous_iff_continuousAt]
  intro z
  apply continuousAt_joint_componentJet_of_localPullback univ isOpen_univ π₀
    π₀.contMDiff.contMDiffOn id continuous_id (localPullbackLM π₀) _ a i n z (mem_univ _)
  intro A x _ v
  exact localPullbackLM_apply_slots π₀ A x v

/-- The existing actual linear pullback, now bundled with its proved smooth-topology continuity. -/
def localPullbackCLM (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N) →L[ℝ]
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) where
  toLinearMap := localPullbackLM π₀
  cont := continuous_localPullbackLM π₀

/-- Bundling continuity leaves the actual tensor section unchanged. -/
theorem localPullbackCLM_apply (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    localPullbackCLM π₀ A = localPullbackLM π₀ A := rfl

/-- A surjective local diffeomorphism reflects all-order continuity of arbitrary tensor families. -/
theorem continuous_localPullbackLM_iff
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    {P : Type*} [tP : TopologicalSpace P]
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    Continuous (fun p => localPullbackLM π₀ (A p)) ↔ Continuous A := by
  constructor
  · intro hA
    apply (continuous_iff_joint_componentJet A).mpr
    intro a i n
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨x, hx⟩ := hsurj (a.chart.val.symm z.2)
    let v := (hπ₀ x).localInverse
    have hz : a.chart.val.symm z.2 ∈ v.source := by
      rw [← hx]
      exact (hπ₀ x).localInverse_mem_source
    apply continuousAt_joint_componentJet_of_localPullback v.source v.open_source v
      (hπ₀ x).contMDiffOn_localInverse (fun p => localPullbackLM π₀ (A p)) hA A _ a i n z hz
    intro p y hy slots
    have hid : (π₀ ∘ v : N → N) =ᶠ[𝓝 y] id := by
      filter_upwards [v.open_source.mem_nhds hy] with t ht
      exact (hπ₀ x).localInverse_right_inv ht
    have hd := hid.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    rw [mfderiv_comp y (π₀.contMDiff.mdifferentiableAt (by simp))
      (((hπ₀ x).contMDiffOn_localInverse.contMDiffAt
        (v.open_source.mem_nhds hy)).mdifferentiableAt (by simp)), mfderiv_id] at hd
    have hslot (j) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ (v y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) v y (slots j)) = slots j :=
      congrArg (fun L : E →L[ℝ] E => L (slots j)) hd
    rw [localPullbackLM_apply_slots]
    change A p y slots = A p (π₀ (v y))
      (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π₀ (v y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) v y (slots j)))
    simp only [hslot]
    rw [(hπ₀ x).localInverse_right_inv hy]
  · exact fun hA => (continuous_localPullbackLM π₀).comp hA

/-- The given smooth tensor topology is exactly induced by surjective local pullback. -/
theorem isInducing_localPullbackLM
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) : Topology.IsInducing (localPullbackLM π₀) := by
  refine ⟨le_antisymm (continuous_localPullbackLM π₀).le_induced ?_⟩
  let τ := TopologicalSpace.induced (localPullbackLM π₀) inferInstance
  have h : Continuous[τ, instTopologicalSpace]
      (id : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N) → _) :=
    (continuous_localPullbackLM_iff π₀ hπ₀ hsurj (tP := τ) id).mp continuous_induced_dom
  simpa only [induced_id] using h.le_induced

/-- Surjective local pullback is an embedding of the full tensor section spaces. -/
theorem isEmbedding_localPullbackLM
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) : Topology.IsEmbedding (localPullbackLM π₀) :=
  ⟨isInducing_localPullbackLM π₀ hπ₀ hsurj, localPullbackLM_injective π₀ hπ₀ hsurj⟩

/-- Every filter detects tensor convergence through the same actual surjective local pullback. -/
theorem tendsto_localPullbackLM_iff
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    {P : Type*} (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) (l : Filter P)
    (B : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    Tendsto (fun p => localPullbackLM π₀ (A p)) l (𝓝 (localPullbackLM π₀ B)) ↔
      Tendsto A l (𝓝 B) :=
  (isInducing_localPullbackLM π₀ hπ₀ hsurj).tendsto_nhds_iff.symm

end SmoothTensorTopology
