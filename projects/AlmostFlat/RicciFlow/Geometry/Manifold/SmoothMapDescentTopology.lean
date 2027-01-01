/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapPullback
import RicciFlow.Geometry.Manifold.SmoothMapDescent

/-!
# Smooth scalar descent in the compact-open smooth topology

Pullback by a surjective local diffeomorphism detects continuity of arbitrary
families of smooth scalar functions. The proof uses actual local smooth inverse
germs and the joint coordinate-derivative characterization of the topology.
-/

noncomputable section
open Set Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace SmoothMapTopology

variable {E N E' M P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace M] [ChartedSpace E' M] [TopologicalSpace P]

private theorem continuous_joint_chartJet_of_precomp [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ N]
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π)
    (F : P → C^∞⟮𝓘(ℝ, E'), M; ℝ⟯)
    (hF : Continuous fun p => (F p).comp π) (a : Chart E' M) (n : ℕ) :
    Continuous fun z : P × a.val.target => chartJet a n (F z.1) z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨x, hx⟩ := hsurj (a.val.symm z.2)
  let v := (hπ x).localInverse
  let b : Chart E N := ⟨chartAt E (v (a.val.symm z.2)),
    chart_mem_maximalAtlas (v (a.val.symm z.2))⟩
  let U : Set E' := a.val.target ∩ a.val.symm ⁻¹' v.source
  have hU : IsOpen U := a.val.continuousOn_symm.isOpen_inter_preimage
    a.val.open_target v.open_source
  have hzU : (z.2 : E') ∈ U := by
    refine ⟨z.2.property, ?_⟩
    change a.val.symm z.2 ∈ v.source
    rw [← hx]
    exact (hπ x).localInverse_mem_source
  have hva : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ (v ∘ a.val.symm) U :=
    (hπ x).contMDiffOn_localInverse.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas a.property).mono inter_subset_left)
      fun _ hy => hy.2
  let W : Set E' := U ∩ (v ∘ a.val.symm) ⁻¹' b.val.source
  have hW : IsOpen W := hva.continuousOn.isOpen_inter_preimage hU b.val.open_source
  have hzW : (z.2 : E') ∈ W := ⟨hzU, mem_chart_source E _⟩
  let φ : E' → E := b.val ∘ v ∘ a.val.symm
  have hφ : ContDiffOn ℝ ∞ φ W :=
    ((contMDiffOn_of_mem_maximalAtlas b.property).comp
      (hva.mono inter_subset_left) fun _ hy => hy.2).contDiffOn
  have hφmap : MapsTo φ W b.val.target := fun y hy => b.val.map_source hy.2
  have hjet (j : ℕ) : Continuous fun q : P × b.val.target =>
      chartJet b j ((F q.1).comp π) q.2 :=
    (continuous_iff_joint_chartJet _).mp hF b j
  have hc := continuous_iteratedFDerivWithin_comp_right hW b.val.open_target hφ hφmap
    (fun p => contDiffOn_chart b ((F p).comp π)) hjet n
  have heq (p : P) (y : E') (hy : y ∈ W) :
      iteratedFDerivWithin ℝ n (((F p).comp π ∘ b.val.symm) ∘ φ) W y =
        chartJet a n (F p) ⟨y, hy.1.1⟩ := by
    have hgerm : ((F p).comp π ∘ b.val.symm) ∘ φ =ᶠ[𝓝 y] F p ∘ a.val.symm := by
      filter_upwards [hW.mem_nhds hy] with t ht
      change F p (π (b.val.symm (b.val (v (a.val.symm t))))) = F p (a.val.symm t)
      have hleft : b.val.symm (b.val (v (a.val.symm t))) = v (a.val.symm t) :=
        b.val.left_inv ht.2
      rw [hleft]
      exact congrArg (F p) ((hπ x).localInverse_right_inv ht.1.2)
    rw [iteratedFDerivWithin_of_isOpen n hW hy, chartJet_apply,
      iteratedFDerivWithin_of_isOpen n a.val.open_target hy.1.1]
    exact (hgerm.iteratedFDeriv ℝ n).eq_of_nhds
  let S : Set (P × a.val.target) := {q | (q.2 : E') ∈ W}
  have hS : IsOpen S := hW.preimage (continuous_subtype_val.comp continuous_snd)
  have hcont : ContinuousOn
      (fun q : P × a.val.target => chartJet a n (F q.1) q.2) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun q : S =>
        ((q.val.1, ⟨q.val.2, q.property⟩) : P × W)) :=
      continuous_subtype_val.fst.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val.snd).subtype_mk _)
    exact (hc.comp hmap).congr fun q => heq q.val.1 q.val.2 q.property
  exact hcont.continuousAt (hS.mem_nhds hzW)

/-- Pullback by a surjective smooth local diffeomorphism detects continuity of
an arbitrary parameter family in the actual scalar smooth topology. -/
theorem continuous_of_continuous_precomp [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E) ∞ N]
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π)
    (F : P → C^∞⟮𝓘(ℝ, E'), M; ℝ⟯)
    (hF : Continuous fun p => (F p).comp π) : Continuous F := by
  apply (continuous_iff_joint_chartJet F).mpr
  exact continuous_joint_chartJet_of_precomp π hπ hsurj F hF

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, E') ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- Pullback into the fiber-constant subspace is continuous for its actual subtype topology. -/
theorem continuous_fiberPullback
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯) : Continuous (fiberPullback π) :=
  (continuous_precomp π).subtype_mk _

omit [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- The actual descent map is continuous, as detected by its pullback identity. -/
theorem continuous_desc
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) : Continuous (desc π hπ hsurj) := by
  apply continuous_of_continuous_precomp π hπ hsurj
  simpa only [desc_comp] using
    (continuous_subtype_val : Continuous (Subtype.val : fiberConstant π → _))

/-- Pullback and actual descent form a continuous linear equivalence with the
fiber-constant subspace of the genuine smooth-function topology. -/
def pullbackContinuousLinearEquiv
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) :
    C^∞⟮𝓘(ℝ, E'), M; ℝ⟯ ≃L[ℝ] fiberConstant π where
  __ := pullbackLinearEquiv π hπ hsurj
  continuous_toFun := continuous_fiberPullback π
  continuous_invFun := continuous_desc π hπ hsurj

/-- The continuous linear equivalence is the canonical pullback at every point. -/
@[simp]
theorem pullbackContinuousLinearEquiv_apply
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (f : C^∞⟮𝓘(ℝ, E'), M; ℝ⟯) (x : N) :
    (pullbackContinuousLinearEquiv π hπ hsurj f).val x = f (π x) := rfl

/-- The inverse continuous linear equivalence descends the actual values at any lift. -/
@[simp]
theorem pullbackContinuousLinearEquiv_symm_apply
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (F : fiberConstant π) (x : N) :
    (pullbackContinuousLinearEquiv π hπ hsurj).symm F (π x) = F.val x :=
  desc_apply π hπ hsurj F x

/-- For any topological parameter space, a scalar smooth family is continuous
if and only if its pullback by a fixed surjective local diffeomorphism is continuous. -/
theorem continuous_iff_precomp
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (F : P → C^∞⟮𝓘(ℝ, E'), M; ℝ⟯) :
    Continuous F ↔ Continuous (fun p => (F p).comp π) :=
  ⟨fun hF => (continuous_precomp π).comp hF,
    continuous_of_continuous_precomp π hπ hsurj F⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, E') ∞ M] in
/-- Forgetting derivatives commutes with smooth descent and continuous pullback. -/
theorem toContinuousMap_desc_comp
    (π : C^∞⟮𝓘(ℝ, E), N; 𝓘(ℝ, E'), M⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ π)
    (hsurj : Function.Surjective π) (F : fiberConstant π) :
    (toContinuousMap (desc π hπ hsurj F)).comp ⟨π, π.contMDiff.continuous⟩ =
      toContinuousMap F.val := by
  ext x
  exact desc_apply π hπ hsurj F x

end SmoothMapTopology
