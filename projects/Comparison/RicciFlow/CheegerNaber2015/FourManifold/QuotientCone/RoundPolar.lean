/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Cone.Metric
import DifferentialGeometry.Geometry.Metric.PolarCoordinates
import DifferentialGeometry.Geometry.Metric.Sphere.Round.ProjectedConnection
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! Round polar coordinates identify the entire smooth transverse cone with punctured ℝ⁴. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology InnerProductSpace
namespace Metric.SplitCone
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => sphere (0 : E₄) 1
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "𝓢" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨by simp⟩
variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

/-- The punctured target of the transverse radial map. -/
def puncturedFourSpace : TopologicalSpace.Opens E₄ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- Apply the spherical parametrization to the direction and the original radius to the norm. -/
def roundPolarFour (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ S³) :
    (positiveRadius × Z) ≃ₘ⟮𝓣, 𝓡 4⟯ puncturedFourSpace := by
  let φ := euclideanPolarDiffeomorph (E := E₄) (n := 3)
  let h (q : positiveRadius × Z) : S³ × ℝ := (e q.2, q.1.val)
  have hsrc (q : positiveRadius × Z) : h q ∈ φ.source := q.1.property
  let F (q : positiveRadius × Z) : puncturedFourSpace := ⟨φ (h q), φ.map_source (hsrc q)⟩
  let w (x : puncturedFourSpace) := φ.symm x.val
  have hr (x : puncturedFourSpace) : 0 < (w x).2 := φ.map_target x.property
  let G (x : puncturedFourSpace) : positiveRadius × Z := (⟨(w x).2, hr x⟩, e.symm (w x).1)
  refine ⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩
  · intro q
    have he : w (F q) = h q := φ.left_inv (hsrc q)
    exact Prod.ext (Subtype.ext (congrArg Prod.snd he))
      ((congrArg (fun v : S³ × ℝ => e.symm v.1) he).trans (e.symm_apply_apply _))
  · intro x
    apply Subtype.ext
    have eq : h (G x) = w x := Prod.ext (e.apply_symm_apply _) rfl
    change φ (h (G x)) = x.val
    rw [eq]
    exact φ.right_inv x.property
  · apply (ContMDiff.subtypeVal_comp_iff puncturedFourSpace F).mp
    exact euclideanPolarMap_smooth.comp
      ((e.contMDiff.comp contMDiff_snd).prodMk (contMDiff_subtype_val.comp contMDiff_fst))
  · have hw : ContMDiff (𝓡 4) 𝓢 ∞ w := by
      intro x
      apply contMDiffAt_subtype_iff.mpr
      exact (φ.contMDiffOn_invFun x.val x.property).contMDiffAt (φ.open_target.mem_nhds x.property)
    apply ContMDiff.prodMk _ (e.symm.contMDiff.comp (contMDiff_fst.comp hw))
    exact (ContMDiff.subtypeVal_comp_iff positiveRadius _).mp (contMDiff_snd.comp hw)

@[simp] theorem roundPolarFour_val (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ S³) (p : positiveRadius × Z) :
    (roundPolarFour e p).val = p.1.val • ((e p.2 : S³) : E₄) := rfl

private theorem polarFour_mfderiv (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ S³)
    (p : positiveRadius × Z) (v : TangentSpace 𝓣 p) :
    mfderiv 𝓣 (𝓡 4) (roundPolarFour e) p v = v.1 • ((e p.2 : S³) : E₄) +
      p.1.val • dIncl (n := 3) (e p.2) (mfderiv (𝓡 3) (𝓡 3) e p.2 v.2) := by
  let f (p : positiveRadius × Z) : S³ × ℝ := (e p.2, p.1.val)
  have ha := (e.mdifferentiable (by simp)).mdifferentiableAt.comp p
    (mdifferentiableAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 3))
  have hb := ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := positiveRadius) (n := ∞)).mdifferentiable
    (by simp)).mdifferentiableAt.comp p (mdifferentiableAt_fst (I := 𝓘(ℝ)) (I' := 𝓡 3))
  have hf : MDifferentiableAt 𝓣 𝓢 f p := ha.prodMk hb
  have hdf : mfderiv 𝓣 𝓢 f p v = (mfderiv (𝓡 3) (𝓡 3) e p.2 v.2, v.1) := by
    have h := DFunLike.congr_fun (mfderiv_prodMk ha hb) v
    rw [mfderiv_comp p (e.mdifferentiable (by simp)).mdifferentiableAt mdifferentiableAt_snd,
      mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        mdifferentiableAt_fst,
      mfderiv_fst, mfderiv_snd, mfderiv_subtype_val] at h
    exact h
  have hd := ((roundPolarFour e).mdifferentiable (by simp)).mdifferentiableAt (x := p)
  have hval := (contMDiff_subtype_val (I := 𝓡 4) (U := puncturedFourSpace)
    (n := ∞)).mdifferentiableAt (by simp) (x := roundPolarFour e p)
  have he := mfderiv_comp_apply p hval hd v
  rw [mfderiv_subtype_val_apply] at he
  rw [← he]
  change mfderiv 𝓣 (𝓡 4) (euclideanPolarMap ∘ f) p v = _
  rw [mfderiv_comp_apply p (euclideanPolarMap_smooth.mdifferentiableAt (by simp)) hf,
    euclideanPolarMap_mfderiv, hdf]

variable [IsManifold (𝓡 3) ∞ Z] [T2Space Z]

/-- Smooth Euclidean polar coordinates preserve the metric dr² + r²h. -/
theorem pullback_roundPolarFour (g : SmoothRiemannianMetric (𝓡 3) Z)
    (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ S³) (he : ∀ z v w, (roundMetric (E := E₄) (n := 3)).inner (e z)
      (mfderiv (𝓡 3) (𝓡 3) e z v) (mfderiv (𝓡 3) (𝓡 3) e z w) = g.inner z v w) :
    Diffeomorph.pullbackMetricCross ((euclideanMetric (E := E₄)).restrictOpen puncturedFourSpace)
      (roundPolarFour e) = FourManifold.smoothConeMetric g := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  change @inner ℝ E₄ _ (mfderiv 𝓣 (𝓡 4) (roundPolarFour e) p v)
    (mfderiv 𝓣 (𝓡 4) (roundPolarFour e) p w) = _
  rw [polarFour_mfderiv, polarFour_mfderiv, FourManifold.smoothConeMetric_inner]
  let z := e p.2
  have hort (u : TangentSpace (𝓡 3) z) : ⟪(z : E₄), dIncl (n := 3) z u⟫_ℝ = 0 := by
    rw [← dInclEquiv_coe (n := 3) z]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (dInclEquiv (n := 3) z u).property
  have hort' (u : TangentSpace (𝓡 3) z) : ⟪dIncl (n := 3) z u, (z : E₄)⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (hort u)
  have hnorm : ⟪(z : E₄), (z : E₄)⟫_ℝ = 1 := by simp
  have hinner := he p.2 v.2 w.2
  change roundInner z _ _ = _ at hinner
  rw [roundInner_apply] at hinner
  change ⟪v.1 • (z : E₄) + p.1.val • dIncl z _, w.1 • (z : E₄) + p.1.val • dIncl z _⟫_ℝ = _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hnorm,
    hort, hort', hinner]
  ring

end Metric.SplitCone
