/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SmoothMetricPullbackTopology
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization

/-!
# Local diffeomorphism pullback in the full smooth metric topology

All spatial component jets are retained. Fixed local inverse germs recover
continuity of arbitrary metric families along a surjective local diffeomorphism.
The local coordinate domains are independent of the metric and its parameters.
-/

noncomputable section
open Bundle Set Topology Filter ChartedSpace IsManifold
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open SmoothTensorTopology

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)

private def localTensorValue (f : M → N) (x : M)
    (A : Tensor0SSpace 2 𝓘(ℝ, E) (f x)) : Tensor0SSpace 2 𝓘(ℝ, E) x :=
  Tensor0SSpace.ofModel (I := 𝓘(ℝ, E)) (x := x)
    ((Tensor0SSpace.toModel A).compContinuousLinearMap
      (fun _ : Fin 2 => tangentLinearMapToModel (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x)))

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] in
private theorem localTensorValue_apply (f : M → N) (x : M)
    (A : Tensor0SSpace 2 𝓘(ℝ, E) (f x)) (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    localTensorValue f x A v = A (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (v j)) := by
  change Tensor0SSpace.eval (localTensorValue f x A) v = _
  rw [localTensorValue, Tensor0SSpace.eval_ofModel,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [tangentLinearMapToModel_apply,
    ContinuousLinearEquiv.symm_apply_apply, Tensor0SSpace.toModel_apply_tangent,
    Tensor0SSpace.eval_eq]

omit [T2Space N] in
private theorem contMDiffAt_localTensorValue
    (f : M → N) (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N))
    (x₀ : M) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x₀) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel 2 ℝ E) x (localTensorValue f x (A (f x)))) x₀ := by
  classical
  rw [contMDiffAt_section]
  let coords : M → Tensor0SModel 2 ℝ E := fun x =>
    ((trivializationAt (Tensor0SModel 2 ℝ E)
      (fun x : M => Tensor0SSpace 2 𝓘(ℝ, E) x) x₀)
      ⟨x, localTensorValue f x (A (f x))⟩).2
  let eTan := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x₀
  have hx₀ : x₀ ∈ eTan.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hframe := eTan.isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, E)
    (∞ : WithTop ℕ∞) (chartModelBasis E)
  obtain ⟨V, hV⟩ := hframe.exists_contMDiffSection_eqOn_nhd eTan.open_baseSet hx₀
  have hpush (j) : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := (TangentSpace 𝓘(ℝ, E) : N → Type _))
        (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (V j x))) x₀ :=
    (VectorField.contMDiffAt_tangentMap (p := ⟨x₀, V j x₀⟩) hf (le_refl _)).comp
      x₀ (V j).contMDiff.contMDiffAt
  have hcoords : ∀ σ : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => eval0SCLE (E := E) 2 (coords x) σ) x₀ := by
    intro σ
    have hbil := A.contMDiff_toBilinear.contMDiffAt.comp x₀ hf
    have htotal := ContMDiffAt.clm_bundle_apply₂
      (E₁ := fun y : N => TangentSpace 𝓘(ℝ, E) y)
      (E₂ := fun y : N => TangentSpace 𝓘(ℝ, E) y)
      (E₃ := fun _ : N => ℝ) (b := f)
      (ψ := fun x => (A (f x)).toBilinear)
      (v := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (V (σ 0) x))
      (w := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x (V (σ 1) x))
      hbil (hpush (σ 0)) (hpush (σ 1))
    have hsmooth := (contMDiffAt_totalSpace.mp htotal).2
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [eTan.open_baseSet.mem_nhds hx₀, hV] with x hx hVx
    rw [eval0SCLE_apply]
    dsimp only [coords]
    rw [Tensor0SSpace.trivializationAt_apply, localTensorValue_apply]
    change A (f x) (fun j => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
      (eTan.symmL ℝ x (chartModelBasis E (σ j)))) = _
    rw [Tensor0SSpace.toBilinear_apply]
    apply congrArg (fun slots => A (f x) slots)
    funext j
    have hv : eTan.symmL ℝ x (chartModelBasis E (σ j)) = V (σ j) x := by
      rw [hVx (σ j), Bundle.Trivialization.localFrame_apply_of_mem_baseSet (hx := hx)]
      exact eTan.symmL_apply hx _
    fin_cases j <;> rw [hv] <;> rfl
  have hPi := contMDiffAt_pi_space.mpr hcoords
  have hresult := (eval0SCLE (E := E) 2).symm.toContinuousLinearMap.contMDiffAt.comp x₀ hPi
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using hresult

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
    (localTensorValue f (a.chart.val.symm x) (V j (f (a.chart.val.symm x))))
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
          (localTensorValue f x (V j (f x)))) (a.chart.val.source ∩ D) := by
      intro x hx
      exact (contMDiffAt_localTensorValue f (V j) x
        (hf.contMDiffAt (hD.mem_nhds hx.2))).contMDiffWithinAt
    have hc := a.isFrame.contMDiffOn_coeff_of_subset
      (a.chart.val.open_source.inter hD) inter_subset_left
      (fun x => localTensorValue f x (V j (f x))) hs i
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
            localTensorValue f (a.chart.val.symm y) (V j (f (a.chart.val.symm y))) := by
        apply tensor0SSpace_ext 2 (a.chart.val.symm y)
        intro slots
        rw [hB p _ hy.1.2]
        have hs := congrArg (fun T => T (fun j =>
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (a.chart.val.symm y) (slots j)))
          (b.isFrame.coeff_sum_eq (fun q => A p q) hy.2.1)
        simpa only [Tensor0SSpace.sum_apply, Tensor0SSpace.smul_apply,
          localTensorValue_apply, hv, component, Function.comp_apply] using hs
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


/-- Pullback by a fixed smooth local diffeomorphism is continuous for the full
smooth metric topology, without compactness or reference-metric assumptions. -/
theorem continuous_localPullMetric
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀) :
    Continuous (fun g : SmoothRiemannianMetric 𝓘(ℝ, E) N => localPullMetric g π₀ hπ₀) := by
  apply (continuous_iff_joint_componentJet _).mpr
  intro a i n
  rw [continuous_iff_continuousAt]
  intro z
  apply continuousAt_joint_componentJet_of_localPullback univ isOpen_univ π₀
    π₀.contMDiff.contMDiffOn metricTensorField continuous_metricTensorField
    (fun g => metricTensorField (localPullMetric g π₀ hπ₀)) _ a i n z (mem_univ _)
  intro g x _ v
  simp only [metricTensorField_apply, localPullMetric_inner]

/-- A surjective smooth local diffeomorphism detects continuity of arbitrary
parameter families, retaining every spatial derivative order. -/
theorem continuous_localPullMetric_iff
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    {P : Type*} [tP : TopologicalSpace P] (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N) :
    Continuous (fun p => localPullMetric (g p) π₀ hπ₀) ↔ Continuous g := by
  constructor
  · intro hg
    apply (continuous_iff_joint_componentJet g).mpr
    intro a i n
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨x, hx⟩ := hsurj (a.chart.val.symm z.2)
    let v := (hπ₀ x).localInverse
    have hz : a.chart.val.symm z.2 ∈ v.source := by
      rw [← hx]
      exact (hπ₀ x).localInverse_mem_source
    apply continuousAt_joint_componentJet_of_localPullback v.source v.open_source v
      (hπ₀ x).contMDiffOn_localInverse (fun p => metricTensorField (localPullMetric (g p) π₀ hπ₀))
      (continuous_metricTensorField.comp hg) (fun p => metricTensorField (g p)) _ a i n z hz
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
    simp only [metricTensorField_apply, localPullMetric_inner, hslot]
    rw [(hπ₀ x).localInverse_right_inv hy]
  · exact fun hg => (continuous_localPullMetric π₀ hπ₀).comp hg


/-- The given pullback induces precisely the original smooth metric topology. -/
theorem isInducing_localPullMetric
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) :
    Topology.IsInducing (fun g : SmoothRiemannianMetric 𝓘(ℝ, E) N =>
      localPullMetric g π₀ hπ₀) := by
  refine ⟨le_antisymm (continuous_localPullMetric π₀ hπ₀).le_induced ?_⟩
  let τ := TopologicalSpace.induced
    (fun g : SmoothRiemannianMetric 𝓘(ℝ, E) N => localPullMetric g π₀ hπ₀) inferInstance
  have h : Continuous[τ, instTopologicalSpace] (id : SmoothRiemannianMetric 𝓘(ℝ, E) N → _) :=
    (continuous_localPullMetric_iff π₀ hπ₀ hsurj (tP := τ) id).mp continuous_induced_dom
  simpa only [induced_id] using h.le_induced

/-- Pullback by a surjective local diffeomorphism is a genuine topological
embedding of the installed smooth metric spaces. -/
theorem isEmbedding_localPullMetric
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) :
    Topology.IsEmbedding (fun g : SmoothRiemannianMetric 𝓘(ℝ, E) N =>
      localPullMetric g π₀ hπ₀) :=
  ⟨isInducing_localPullMetric π₀ hπ₀ hsurj,
    fun _ _ h => localPullMetric_injective_of_surjective π₀ hπ₀ hsurj h⟩

/-- Arbitrary-filter convergence is equivalent before and after fixed local
pullback; neither compactness nor a countable convergence test is required. -/
theorem tendsto_localPullMetric_iff
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    {P : Type*} (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N) (l : Filter P)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) N) :
    Tendsto (fun p => localPullMetric (g p) π₀ hπ₀) l (𝓝 (localPullMetric h π₀ hπ₀)) ↔
      Tendsto g l (𝓝 h) :=
  (isInducing_localPullMetric π₀ hπ₀ hsurj).tendsto_nhds_iff.symm

end DifferentialGeometry.SmoothRiemannianMetric
