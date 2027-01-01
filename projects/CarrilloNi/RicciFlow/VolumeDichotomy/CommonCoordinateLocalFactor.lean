/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.ParallelLineSplitting

/-! # Arbitrary-reference local Ricci-flow product from a common parallel normal -/

noncomputable section
open Set Bundle TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A fixed product chart through the original point, with a genuine
three-dimensional Ricci-flow solution on the very same open time interval. -/
theorem exists_threeFactor_patch_of_common_parallel_normal_at
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 4) {α β : ℝ} (t₀ : ℝ) (h₀ : t₀ ∈ Ioo α β)
    (hJ : Ioo α β ⊆ D.regular)
    (x : M) {U : Set M} (hU : IsOpen U) (hx : x ∈ U) (V : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hunit : ∀ y ∈ U, (S.family.metric t₀).inner y (V y) (V y) = 1)
    (hpar : ∀ t ∈ Ioo α β, ∀ y ∈ U, ∀ v : TangentSpace I y,
      (LeviCivita (S.family.metric t)) V y v = 0)
    (hdual : ∀ t ∈ Ioo α β, ∀ y ∈ U, ∀ v : TangentSpace I y,
      (S.family.metric t).inner y (V y) v = (S.family.metric t₀).inner y (V y) v) :
    let P := perpSpace (S.family.metric t₀) x (V x)
    let J := perpModel (S.family.metric t₀) x (V x)
    Module.finrank ℝ P = 3 ∧
    ∃ (K : Opens P) (O : Opens ℝ) (p₀ : K) (z₀ : O)
      (φ : K × O → M) (hφ : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ φ)
      (F : SolutionOn (I := J) (M := K) (RealTimeInterval.openInterval α β t₀ h₀)),
      IsSolutionOn F ∧ φ (p₀, z₀) = x ∧ range φ ⊆ U ∧
      (∀ t ∈ Ioo α β, localPullMetric (S.family.metric t) φ hφ =
        (F.family.metric t).prod ((euclideanMetric (E := ℝ)).restrictOpen O)) ∧
      (∀ k : K, ∀ z : O, mfderiv (J.prod 𝓘(ℝ, ℝ)) I φ (k, z) (0, 1) = V (φ (k,z))) := by
  intro P J
  have hn : V x ≠ 0 := by
    intro hz
    simpa only [hz, map_zero, zero_apply, zero_ne_one] using hunit x hx
  refine ⟨(finrank_perpSpace _ _ _ hn).trans (by rw [hdim]), ?_⟩
  obtain ⟨K,O,φ,hφ,g,hK,hO,_,hsource,hx₀,himage,hprod,_,_,hvert⟩ :=
    exists_local_product_from_common_parallel_unit_section S hS (Ioo α β) t₀ h₀ hJ x hU hx
      V hunit hpar hdual
  let _ : J.Boundaryless := ⟨by ext k; exact ⟨fun _ => trivial, fun _ => ⟨k,rfl⟩⟩⟩
  let φ' := fun q : K × O => φ (q.1.1,q.2.1)
  let F : SolutionOn (I := J) (M := K) (RealTimeInterval.openInterval α β t₀ h₀) :=
    {base.metric := g}
  refine ⟨K, O, ⟨0,hK⟩, ⟨0,hO⟩, φ', hφ, F, ?_, hx₀, ?_, hprod, ?_⟩
  · exact isSolutionOn_fst_of_local_product S hS g _ φ' hφ (⟨0,hO⟩ : O) h₀ hJ hprod
  · rintro _ ⟨⟨k,z⟩,rfl⟩
    exact himage (φ.map_source (hsource ▸ ⟨k.2,z.2⟩))
  · intro k z
    let incl := Prod.map (Subtype.val : K → P) (Subtype.val : O → ℝ)
    have hmem : (k.1,z.1) ∈ φ.source := hsource ▸ ⟨k.2,z.2⟩
    have hdiff := (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hmem)).mdifferentiableAt
      (by simp)
    have hk := (contMDiff_subtype_val (I := J) (U := K) (n := ∞)).mdifferentiable (by simp) k
    have hz := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := O) (n := ∞)).mdifferentiable
      (by simp) z
    change mfderiv _ _ (φ ∘ incl) (k,z) (0,1) = _
    rw [mfderiv_comp (f := incl) (k,z) hdiff (hk.prodMap hz)]
    change mfderiv _ _ φ (k.1,z.1) (mfderiv _ _ (Prod.map _ _) (k,z) (0,1)) = _
    rw [mfderiv_prodMap hk hz]
    change mfderiv (J.prod 𝓘(ℝ, ℝ)) I φ (k.1,z.1)
      (mfderiv J J (Subtype.val : K → P) k 0,
       mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : O → ℝ) z (1 : ℝ)) = _
    rw [map_zero, mfderiv_subtype_val]
    simpa only [φ', ContinuousLinearMap.id_apply, one_smul] using! hvert k.1 k.2 z.1 z.2 1

end RicciFlow.VolumeDichotomy
