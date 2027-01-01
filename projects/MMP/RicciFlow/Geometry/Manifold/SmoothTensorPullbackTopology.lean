/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorFrameIndependence
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback

/-!
# Fixed diffeomorphism pullback in the smooth tensor topology

The underlying map is the existing geometric pullback of covariant two-tensors.
Its continuity is proved in local smooth frames, without a reference metric.
-/

noncomputable section

open Bundle Set Topology ChartedSpace IsManifold Filter
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

namespace SmoothTensorTopology

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : CompleteSpace F := FiniteDimensional.complete ℝ F

/-- The actual geometric pullback, bundled as a linear map on smooth two-tensors. -/
def pullbackLM (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N) →ₗ[ℝ]
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) where
  toFun := pullbackTensor02FieldCross Φ
  map_add' A B := by
    apply DFunLike.ext
    intro x
    apply tensor0SSpace_ext 2 x
    intro v
    change pullbackTensor02FieldCross Φ (A + B) x v =
      (pullbackTensor02FieldCross Φ A x + pullbackTensor02FieldCross Φ B x) v
    rw [pullbackTensor02FieldCross_apply]
    change (A (Φ x) + B (Φ x)) _ = _
    simp only [Tensor0SSpace.add_apply, pullbackTensor02FieldCross_apply]
  map_smul' c A := by
    apply DFunLike.ext
    intro x
    apply tensor0SSpace_ext 2 x
    intro v
    change pullbackTensor02FieldCross Φ (c • A) x v =
      (c • pullbackTensor02FieldCross Φ A x) v
    rw [pullbackTensor02FieldCross_apply]
    change (c • A (Φ x)) _ = _
    simp only [Tensor0SSpace.smul_apply, pullbackTensor02FieldCross_apply]

/-- The bundled linear map is literally the pinned tensor pullback. -/
theorem pullbackLM_apply (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N)) :
    pullbackLM Φ A = pullbackTensor02FieldCross Φ A := rfl

/-- Every covariant slot is pushed by the differential of the fixed diffeomorphism. -/
theorem pullbackLM_apply_slots (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N))
    (x : M) (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    pullbackLM Φ A x v = A (Φ x) (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ x (v j)) :=
  pullbackTensor02FieldCross_apply Φ A x v

/-- Identity diffeomorphisms induce the identity on actual tensor fields. -/
@[simp]
theorem pullbackLM_refl (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    pullbackLM (Diffeomorph.refl 𝓘(ℝ, E) M ∞) A = A := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  rw [pullbackLM_apply_slots]
  change A x (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x (v j)) = A x v
  rw [mfderiv_id]
  rfl

variable [T2Space N]

/-- Pullback is contravariant under composition of fixed diffeomorphisms. -/
theorem pullbackLM_trans
    {G Q : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace Q] [ChartedSpace G Q] [IsManifold 𝓘(ℝ, G) ∞ Q]
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) (Ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, G)⟯ Q)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, G)) (M := Q)) :
    pullbackLM Φ (pullbackLM Ψ A) = pullbackLM (Φ.trans Ψ) A := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  simp only [pullbackLM_apply_slots]
  change A (Ψ (Φ x)) (fun j =>
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) Ψ (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ x (v j))) =
    A (Ψ (Φ x)) (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) (Ψ ∘ Φ) x (v j))
  rw [mfderiv_comp x (Ψ.mdifferentiable (by simp) (Φ x))
    (Φ.mdifferentiable (by simp) x)]
  rfl

/-- Pullback along the inverse is a left inverse on actual tensor fields. -/
@[simp]
theorem pullbackLM_symm_pullbackLM (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N)) :
    pullbackLM Φ.symm (pullbackLM Φ A) = A := by
  rw [pullbackLM_trans, Φ.symm_trans_self, pullbackLM_refl]

/-- Pullback along the inverse is a right inverse on actual tensor fields. -/
@[simp]
theorem pullbackLM_pullbackLM_symm (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    pullbackLM Φ (pullbackLM Φ.symm A) = A := by
  rw [pullbackLM_trans, Φ.self_trans_symm, pullbackLM_refl]


private theorem continuous_joint_pullback
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    {P : Type*} [TopologicalSpace P]
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N)) (hA : Continuous A)
    (a : ChartFrame E M) (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (n : ℕ) :
    Continuous fun z : P × a.chart.val.target =>
      componentJet a i n (pullbackLM Φ (A z.1)) z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨b, hb⟩ := exists_chartFrame (E := F) (Φ (a.chart.val.symm z.2))
  obtain ⟨V, hV⟩ := b.isFrame.exists_contMDiffSection_eqOn_nhd b.chart.val.open_source hb
  obtain ⟨W, hWV, hW, hzW⟩ := mem_nhds_iff.mp hV
  let U : Set E := a.chart.val.target ∩
    (Φ ∘ a.chart.val.symm) ⁻¹' (b.chart.val.source ∩ W)
  have hbase : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞
      (Φ ∘ a.chart.val.symm) a.chart.val.target :=
    Φ.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas a.chart.prop)
  have hU : IsOpen U := hbase.continuousOn.isOpen_inter_preimage
    a.chart.val.open_target (b.chart.val.open_source.inter hW)
  have hzU : (z.2 : E) ∈ U := ⟨z.2.prop, hb, hzW⟩
  let φ : E → F := b.chart.val ∘ Φ ∘ a.chart.val.symm
  have hφ : ContDiffOn ℝ ∞ φ U :=
    ((contMDiffOn_of_mem_maximalAtlas b.chart.prop).comp
      (hbase.mono inter_subset_left) fun _ hx => hx.2.1).contDiffOn
  have hφmap : MapsTo φ U b.chart.val.target := fun _ hx => b.chart.val.map_source hx.2.1
  let f := fun j p => (component b j (A p) ∘ b.chart.val.symm) ∘ φ
  let g := fun j => component a i (pullbackLM Φ (V j)) ∘ a.chart.val.symm
  have hf (j) (p) : ContDiffOn ℝ ∞ (f j p) U :=
    (contDiffOn_component b j (A p)).comp hφ hφmap
  have hfj (j) (k : ℕ) : Continuous fun q : P × U =>
      iteratedFDerivWithin ℝ k (f j q.1) U q.2 :=
    continuous_iteratedFDerivWithin_comp_right hU b.chart.val.open_target hφ hφmap
      (fun p => contDiffOn_component b j (A p))
      (fun k => (continuous_iff_joint_componentJet A).mp hA b j k) k
  have hg (j) : ContDiffOn ℝ ∞ (g j) U :=
    (contDiffOn_component a i (pullbackLM Φ (V j))).mono inter_subset_left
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
        componentJet a i n (pullbackLM Φ (A p)) ⟨x, hx.1⟩ := by
    have hgerm : (fun y => ∑ j, f j p y * g j y) =ᶠ[𝓝 x]
        (component a i (pullbackLM Φ (A p)) ∘ a.chart.val.symm) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hv (j) : V j (Φ (a.chart.val.symm y)) =
          b.frame j (Φ (a.chart.val.symm y)) := hWV hy.2.2 j
      have hyb : Φ (a.chart.val.symm y) ∈ b.chart.val.source := hy.2.1
      have hfield : pullbackLM Φ (A p) (a.chart.val.symm y) =
          ∑ j, component b j (A p) (Φ (a.chart.val.symm y)) •
            pullbackLM Φ (V j) (a.chart.val.symm y) := by
        apply tensor0SSpace_ext 2 (a.chart.val.symm y)
        intro slots
        rw [pullbackLM_apply_slots]
        have hs := congrArg (fun T => T (fun j =>
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ (a.chart.val.symm y) (slots j)))
          (b.isFrame.coeff_sum_eq (fun q => A p q) hy.2.1)
        simpa only [Tensor0SSpace.sum_apply, Tensor0SSpace.smul_apply,
          pullbackLM_apply_slots, hv, component, Function.comp_apply] using hs
      have hc := congrArg (a.isFrame.coeff i (a.chart.val.symm y)) hfield
      simp only [map_sum, map_smul, smul_eq_mul] at hc
      simp only [f, g, φ, Function.comp_apply, component]
      rw [b.chart.val.left_inv hyb]
      exact hc.symm
    rw [iteratedFDerivWithin_of_isOpen n hU hx, componentJet_apply,
      iteratedFDerivWithin_of_isOpen n a.chart.val.open_target hx.1]
    exact (hgerm.iteratedFDeriv ℝ n).eq_of_nhds
  let S : Set (P × a.chart.val.target) := {q | (q.2 : E) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_subtype_val.comp continuous_snd)
  have hcont : ContinuousOn
      (fun q : P × a.chart.val.target => componentJet a i n (pullbackLM Φ (A q.1)) q.2) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun q : S => ((q.val.1, ⟨q.val.2, q.prop⟩) : P × U)) :=
      continuous_subtype_val.fst.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val.snd).subtype_mk _)
    exact (hsum.comp hmap).congr fun q => heq q.val.1 q.val.2 q.prop
  exact hcont.continuousAt (hS.mem_nhds hzU)

/-- Pullback by a fixed smooth diffeomorphism is continuous in the actual chart topology. -/
theorem continuous_pullbackLM (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    Continuous (pullbackLM Φ) :=
  (continuous_iff_joint_componentJet _).mpr
    (continuous_joint_pullback Φ id continuous_id)

/-- The existing geometric pullback as a continuous linear map. -/
def pullbackCLM (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N) →L[ℝ]
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) :=
  ⟨pullbackLM Φ, continuous_pullbackLM Φ⟩

/-- The continuous linear map retains the actual pinned tensor pullback. -/
@[simp]
theorem pullbackCLM_apply (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N)) :
    pullbackCLM Φ A = pullbackTensor02FieldCross Φ A := rfl

/-- Fixed diffeomorphisms induce a continuous linear equivalence on actual smooth tensors. -/
def pullbackContinuousLinearEquiv (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N) ≃L[ℝ]
      Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) where
  toLinearMap := pullbackLM Φ
  invFun := pullbackLM Φ.symm
  left_inv := pullbackLM_symm_pullbackLM Φ
  right_inv := pullbackLM_pullbackLM_symm Φ
  continuous_toFun := continuous_pullbackLM Φ
  continuous_invFun := continuous_pullbackLM Φ.symm

/-- The equivalence is the pinned geometric pullback, not just an abstract equivalence. -/
@[simp]
theorem pullbackContinuousLinearEquiv_apply (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N)) :
    pullbackContinuousLinearEquiv Φ A = pullbackTensor02FieldCross Φ A := rfl

/-- The inverse equivalence is the actual pullback by the inverse diffeomorphism. -/
@[simp]
theorem pullbackContinuousLinearEquiv_symm_apply (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M)) :
    (pullbackContinuousLinearEquiv Φ).symm A = pullbackTensor02FieldCross Φ.symm A := rfl

/-- Fixed pullback preserves and reflects continuity of arbitrary parameter families. -/
theorem continuous_pullback_iff (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    {P : Type*} [TopologicalSpace P]
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N)) :
    Continuous (fun p => pullbackTensor02FieldCross Φ (A p)) ↔ Continuous A :=
  (pullbackContinuousLinearEquiv Φ).comp_continuous_iff

/-- Fixed pullback preserves and reflects convergence along every filter. -/
theorem tendsto_pullback_iff (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    {P : Type*} (l : Filter P)
    (A : P → Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N))
    (B : Tensor0SField ∞ 2 (I := 𝓘(ℝ, F)) (M := N)) :
    Tendsto (fun p => pullbackTensor02FieldCross Φ (A p)) l
      (𝓝 (pullbackTensor02FieldCross Φ B)) ↔ Tendsto A l (𝓝 B) := by
  constructor
  · intro h
    have ht := (continuous_pullbackLM Φ.symm).continuousAt.tendsto.comp h
    simpa only [Function.comp_def, ← pullbackLM_apply, pullbackLM_symm_pullbackLM] using ht
  · intro h
    exact (continuous_pullbackLM Φ).continuousAt.tendsto.comp h

end SmoothTensorTopology
