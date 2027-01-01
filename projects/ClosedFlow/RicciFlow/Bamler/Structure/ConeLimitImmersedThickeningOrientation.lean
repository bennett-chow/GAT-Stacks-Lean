/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitConeOrientation
import DifferentialGeometry.Topology.Manifold.AmbientSplitOrientation

/-! # Orientation from an immersed thickening

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830): the link of the cone is orientable.

This file proves the child `ImmersedThickeningOrientationStatement` of
`ConeLimitConeOrientation.lean`. Given `g : Link × F → N` smooth near `Link × {v₀}` in link
charts with injective differential along `Link × {v₀}`, put `f x = g (x, v₀)` and let
`ν x = ∂_v g (x, v₀) : F → T_{f x} N`. Then `(u, w) ↦ ν x u + df_x w` is the differential of
`g` at `(x, v₀)` (in a chart), hence bijective by the dimension count, and the orientation of
`N` induces an orientation of `Link` (`ambientSplitSmoothOrientation`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Function Module Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe uL uF uG uN
namespace RicciFlow.Bamler.Structure

section Thickening

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {Link : Type*} [TopologicalSpace Link] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Link]
  [IsManifold (𝓡 m) ∞ Link]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold 𝓘(ℝ, G) ∞ N]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Link] [IsManifold (𝓡 m) ∞ Link]
  [IsManifold 𝓘(ℝ, G) ∞ N] in
/-- The fibre derivative of a thickening map is its chart derivative restricted to `F`. -/
theorem thickening_fibre_mfderiv (g : Link × F → N) (v₀ : F)
    {c : OpenPartialHomeomorph Link (EuclideanSpace ℝ (Fin m))} {x : Link} (hx : x ∈ c.source)
    (hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
      (fun z => g (c.symm z.1, z.2)) (c x, v₀)) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (fun v => g (x, v)) v₀ =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
        (fun z => g (c.symm z.1, z.2)) (c x, v₀)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) F) := by
  have he : (fun v => g (x, v)) =
      (fun z : EuclideanSpace ℝ (Fin m) × F => g (c.symm z.1, z.2)) ∘ fun v : F => (c x, v) := by
    funext v
    simp [c.left_inv hx]
  have hi : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) (fun v : F => (c x, v)) v₀
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) F) :=
    ((hasFDerivAt_const (c x) v₀).prodMk (hasFDerivAt_id v₀)).hasMFDerivAt
  rw [he, mfderiv_comp v₀ hd hi.mdifferentiableAt, hi.mfderiv]
  rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ, G) ∞ N] in
/-- The base derivative of a thickening map along `Link × {v₀}`, through a link chart. -/
theorem thickening_base_mfderiv (g : Link × F → N) (v₀ : F)
    {c : OpenPartialHomeomorph Link (EuclideanSpace ℝ (Fin m))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin m)) Link) {x : Link} (hx : x ∈ c.source)
    (hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
      (fun z => g (c.symm z.1, z.2)) (c x, v₀)) :
    mfderiv (𝓡 m) 𝓘(ℝ, G) (fun y => g (y, v₀)) x =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
        (fun z => g (c.symm z.1, z.2)) (c x, v₀)).comp
        ((mfderiv (𝓡 m) (𝓡 m) c x).prod 0) := by
  have hcd : MDifferentiableAt (𝓡 m) (𝓡 m) c x := mdifferentiableAt_atlas hc hx
  have hφ : HasMFDerivAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) (fun y => (c y, v₀)) x
      ((mfderiv (𝓡 m) (𝓡 m) c x).prod 0) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcd.hasMFDerivAt.prodMk (hasMFDerivAt_const v₀ x)
  have hev : (fun y => g (y, v₀)) =ᶠ[𝓝 x]
      (fun z : EuclideanSpace ℝ (Fin m) × F => g (c.symm z.1, z.2)) ∘ fun y => (c y, v₀) := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    simp [c.left_inv hy]
  rw [hev.mfderiv_eq, mfderiv_comp x hd hφ.mdifferentiableAt, hφ.mfderiv]
  exact ContinuousLinearMap.ext fun _ => rfl

omit [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ, G) ∞ N] in
/-- Tangent vectors with equal base points and the same model vector are equal. -/
theorem tangentBundle_mk_congr {y y' : N} (h : y = y') (w : G) :
    (⟨y, w⟩ : TangentBundle 𝓘(ℝ, G) N) = ⟨y', w⟩ := by
  subst h
  rfl

/-- **Orientation from an immersed thickening**, with the dimension of `N` substituted. -/
theorem immersedThickening_orientation (hdim : m + finrank ℝ F = finrank ℝ G)
    (oN : ManifoldOrientation 𝓘(ℝ, G) N (finrank ℝ G)) (g : Link × F → N) (v₀ : F)
    (hg : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin m)) Link,
      ∃ V : Set (EuclideanSpace ℝ (Fin m) × F), IsOpen V ∧ c.target ×ˢ {v₀} ⊆ V ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G) ∞
          (fun z => g (c.symm z.1, z.2)) V ∧
        ∀ z ∈ c.target, Function.Injective
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
            (fun z => g (c.symm z.1, z.2)) (z, v₀))) :
    Nonempty (ManifoldOrientation (𝓡 m) Link m) := by
  classical
  choose V hVo hVsub hVs hVinj using fun p : Link =>
    hg (chartAt (EuclideanSpace ℝ (Fin m)) p) (chart_mem_atlas _ p)
  have hmem : ∀ p x, x ∈ (chartAt (EuclideanSpace ℝ (Fin m)) p).source →
      ((chartAt (EuclideanSpace ℝ (Fin m)) p) x, v₀) ∈ V p := fun p x hx =>
    hVsub p ⟨(chartAt (EuclideanSpace ℝ (Fin m)) p).map_source hx, rfl⟩
  have hdiff : ∀ p x, x ∈ (chartAt (EuclideanSpace ℝ (Fin m)) p).source →
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
        (fun z => g ((chartAt (EuclideanSpace ℝ (Fin m)) p).symm z.1, z.2))
        ((chartAt (EuclideanSpace ℝ (Fin m)) p) x, v₀) := fun p x hx =>
    ((hVs p).contMDiffAt ((hVo p).mem_nhds (hmem p x hx))).mdifferentiableAt (by simp)
  let f : Link → N := fun x => g (x, v₀)
  let ν : ∀ x, F →L[ℝ] TangentSpace 𝓘(ℝ, G) (f x) := fun x =>
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) (fun v => g (x, v)) v₀
  have hf : ContMDiff (𝓡 m) 𝓘(ℝ, G) 1 f := by
    intro p
    let c := chartAt (EuclideanSpace ℝ (Fin m)) p
    have hp : p ∈ c.source := mem_chart_source _ p
    have hφ : ContMDiffAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 1 (fun y => (c y, v₀)) p :=
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hp)).prodMk_space contMDiffAt_const
    have hG : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G) 1
        (fun z => g (c.symm z.1, z.2)) (c p, v₀) :=
      ((hVs p).contMDiffAt ((hVo p).mem_nhds (hmem p p hp))).of_le (by simp)
    refine (hG.comp p hφ).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hp] with y hy
    simp [f, c.left_inv hy]
  have hν : ∀ a : F, Continuous (fun x => (⟨f x, ν x a⟩ : TangentBundle 𝓘(ℝ, G) N)) := by
    intro a
    refine continuous_iff_continuousAt.2 fun p => ?_
    let c := chartAt (EuclideanSpace ℝ (Fin m)) p
    have hp : p ∈ c.source := mem_chart_source _ p
    let P : Link → TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F)
        (EuclideanSpace ℝ (Fin m) × F) := fun x =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F)).symm
        ((c x, v₀), (0, a))
    have hP : ContinuousAt P p :=
      (tangentBundleModelSpaceHomeomorph _).symm.continuous.continuousAt.comp
        (((c.continuousAt hp).prodMk continuousAt_const).prodMk continuousAt_const)
    have hT := (hVs p).continuousOn_tangentMapWithin (by simp) (hVo p).uniqueMDiffOn
    have hTat : ContinuousAt (tangentMapWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
        (fun z => g (c.symm z.1, z.2)) (V p)) (P p) :=
      hT.continuousAt (((hVo p).preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        (hmem p p hp))
    refine (hTat.comp hP).congr ?_
    filter_upwards [c.open_source.mem_nhds hp] with x hx
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) (V p) (P x).1 :=
      (hVo p).uniqueMDiffWithinAt (hmem p x hx)
    change tangentMapWithin _ _ _ (V p) (P x) = _
    rw [tangentMapWithin_eq_tangentMap hu (hdiff p x hx)]
    have hν' : ν x a = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
        (fun z => g (c.symm z.1, z.2)) (c x, v₀) (0, a) := by
      simp only [ν]
      rw [thickening_fibre_mfderiv g v₀ hx (hdiff p x hx)]
      rfl
    rw [hν']
    refine tangentBundle_mk_congr ?_ _
    change g (c.symm (c x), v₀) = g (x, v₀)
    rw [c.left_inv hx]
  have hbij : ∀ x, Bijective (ambientSplitFrame 𝓘(ℝ, G) (𝓡 m) f ν x) := by
    intro x
    let c := chartAt (EuclideanSpace ℝ (Fin m)) x
    have hx : x ∈ c.source := mem_chart_source _ x
    have hcd : c.MDifferentiable (𝓡 m) (𝓡 m) := mdifferentiable_chart x
    let D := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) 𝓘(ℝ, G)
      (fun z => g (c.symm z.1, z.2)) (c x, v₀)
    have key : ∀ v : F × EuclideanSpace ℝ (Fin m),
        ambientSplitFrame 𝓘(ℝ, G) (𝓡 m) f ν x v = D (mfderiv (𝓡 m) (𝓡 m) c x v.2, v.1) := by
      intro v
      rw [ambientSplitFrame_apply]
      simp only [ν, f]
      rw [thickening_fibre_mfderiv g v₀ hx (hdiff x x hx),
        thickening_base_mfderiv g v₀ (chart_mem_atlas _ x) hx (hdiff x x hx)]
      let w₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) (c x, v₀) := (0, v.1)
      let w₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × F) (c x, v₀) :=
        ((mfderiv (𝓡 m) (𝓡 m) c x v.2 : EuclideanSpace ℝ (Fin m)), (0 : F))
      change D w₁ + D w₂ = _
      refine (D.map_add w₁ w₂).symm.trans (congrArg D ?_)
      exact Prod.ext (zero_add _) (add_zero _)
    have hinj : Injective (ambientSplitFrame 𝓘(ℝ, G) (𝓡 m) f ν x) := by
      intro u w huw
      rw [key, key] at huw
      have h1 := Prod.ext_iff.1 (hVinj x _ (c.map_source hx) huw)
      exact Prod.ext h1.2 (hcd.mfderiv_injective hx h1.1)
    have hrank : finrank ℝ (F × EuclideanSpace ℝ (Fin m)) = finrank ℝ G := by
      rw [finrank_prod, finrank_euclideanSpace_fin]
      omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := (ambientSplitFrame 𝓘(ℝ, G) (𝓡 m) f ν x : _ →ₗ[ℝ] G))).1 hinj⟩
  let oS := smoothOrientationOfManifoldOrientation 𝓘(ℝ, G) oN
  let σ : Fin (finrank ℝ F) ⊕ Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))) ≃ Fin (finrank ℝ G) :=
    finSumFinEquiv.trans (finCongr (by rw [finrank_euclideanSpace_fin]; omega))
  let O := ambientSplitSmoothOrientation 𝓘(ℝ, G) (𝓡 m) (Module.finBasis ℝ F) σ f hf ν hν hbij oS
  obtain ⟨O', -⟩ := exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 m) O
  have hk : ∀ k, finrank ℝ (EuclideanSpace ℝ (Fin m)) = k →
      Nonempty (ManifoldOrientation (𝓡 m) Link k) := by
    rintro k rfl
    exact ⟨O'⟩
  exact hk m finrank_euclideanSpace_fin

end Thickening

/-- **Child 1 of `ConeLimitConeOrientation`, proved.** An immersed thickening of `Link`
into an oriented manifold of the complementary dimension orients `Link`. -/
theorem immersedThickeningOrientation :
    ImmersedThickeningOrientationStatement.{uL, uF, uG, uN} := by
  intro m n F _ _ _ G _ _ _ Link _ _ _ N _ _ _ hdim oN g v₀ hg
  obtain rfl : Module.finrank ℝ G = n := oN.dimension_eq
  exact immersedThickening_orientation hdim oN g v₀ hg

end RicciFlow.Bamler.Structure
