import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.TransverseMetric
import DifferentialGeometry.Geometry.Metric.PolarCoordinates
import DifferentialGeometry.Geometry.Metric.Sphere.Round.ProjectedConnection
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! Round polar coordinates identify the entire smooth transverse cone with punctured ℝ³. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology InnerProductSpace
namespace Metric.SplitCone
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : E₃) 1
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "𝓢" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]

/-- The punctured target of the transverse radial map. -/
def puncturedThreeSpace : TopologicalSpace.Opens E₃ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- Apply the spherical parametrization to the direction and the original radius to the norm. -/
def roundPolarDiffeomorph (e : Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²) :
    (positiveRadius × Z) ≃ₘ⟮𝓣, 𝓡 3⟯ puncturedThreeSpace := by
  let φ := euclideanPolarDiffeomorph (E := E₃) (n := 2)
  let h (q : positiveRadius × Z) : S² × ℝ := (e q.2, q.1.val)
  have hsrc (q : positiveRadius × Z) : h q ∈ φ.source := q.1.property
  let F (q : positiveRadius × Z) : puncturedThreeSpace := ⟨φ (h q), φ.map_source (hsrc q)⟩
  let w (x : puncturedThreeSpace) := φ.symm x.val
  have hr (x : puncturedThreeSpace) : 0 < (w x).2 := φ.map_target x.property
  let G (x : puncturedThreeSpace) : positiveRadius × Z := (⟨(w x).2, hr x⟩, e.symm (w x).1)
  refine ⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩
  · intro q
    have he : w (F q) = h q := φ.left_inv (hsrc q)
    exact Prod.ext (Subtype.ext (congrArg Prod.snd he))
      ((congrArg (fun v : S² × ℝ => e.symm v.1) he).trans (e.symm_apply_apply _))
  · intro x
    apply Subtype.ext
    have eq : h (G x) = w x := Prod.ext (e.apply_symm_apply _) rfl
    change φ (h (G x)) = x.val
    rw [eq]
    exact φ.right_inv x.property
  · apply (ContMDiff.subtypeVal_comp_iff puncturedThreeSpace F).mp
    exact euclideanPolarMap_smooth.comp
      ((e.contMDiff.comp contMDiff_snd).prodMk (contMDiff_subtype_val.comp contMDiff_fst))
  · have hw : ContMDiff (𝓡 3) 𝓢 ∞ w := by
      intro x
      apply contMDiffAt_subtype_iff.mpr
      exact (φ.contMDiffOn_invFun x.val x.property).contMDiffAt (φ.open_target.mem_nhds x.property)
    apply ContMDiff.prodMk _ (e.symm.contMDiff.comp (contMDiff_fst.comp hw))
    exact (ContMDiff.subtypeVal_comp_iff positiveRadius _).mp (contMDiff_snd.comp hw)

@[simp] theorem roundPolarDiffeomorph_val (e : Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²) (p : positiveRadius × Z) :
    (roundPolarDiffeomorph e p).val = p.1.val • ((e p.2 : S²) : E₃) := rfl

private theorem polarMap_mfderiv (e : Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²)
    (p : positiveRadius × Z) (v : TangentSpace 𝓣 p) :
    mfderiv 𝓣 (𝓡 3) (roundPolarDiffeomorph e) p v = v.1 • ((e p.2 : S²) : E₃) +
      p.1.val • dIncl (n := 2) (e p.2) (mfderiv (𝓡 2) (𝓡 2) e p.2 v.2) := by
  let f (p : positiveRadius × Z) : S² × ℝ := (e p.2, p.1.val)
  have ha := (e.mdifferentiable (by simp)).mdifferentiableAt.comp p
    (mdifferentiableAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 2))
  have hb := ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := positiveRadius) (n := ∞)).mdifferentiable
    (by simp)).mdifferentiableAt.comp p (mdifferentiableAt_fst (I := 𝓘(ℝ)) (I' := 𝓡 2))
  have hf : MDifferentiableAt 𝓣 𝓢 f p := ha.prodMk hb
  have hdf : mfderiv 𝓣 𝓢 f p v = (mfderiv (𝓡 2) (𝓡 2) e p.2 v.2, v.1) := by
    have h := DFunLike.congr_fun (mfderiv_prodMk ha hb) v
    rw [mfderiv_comp p (e.mdifferentiable (by simp)).mdifferentiableAt mdifferentiableAt_snd,
      mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        mdifferentiableAt_fst,
      mfderiv_fst, mfderiv_snd, mfderiv_subtype_val] at h
    exact h
  have hd := ((roundPolarDiffeomorph e).mdifferentiable (by simp)).mdifferentiableAt (x := p)
  have hval := (contMDiff_subtype_val (I := 𝓡 3) (U := puncturedThreeSpace)
    (n := ∞)).mdifferentiableAt (by simp) (x := roundPolarDiffeomorph e p)
  have he := mfderiv_comp_apply p hval hd v
  rw [mfderiv_subtype_val_apply] at he
  rw [← he]
  change mfderiv 𝓣 (𝓡 3) (euclideanPolarMap ∘ f) p v = _
  rw [mfderiv_comp_apply p (euclideanPolarMap_smooth.mdifferentiableAt (by simp)) hf,
    euclideanPolarMap_mfderiv, hdf]

section
variable {k n : ℕ} {Y : Type*} [MetricSpace Y]

/-- The regular round identification preserves the full smooth transverse metric. -/
theorem pullback_roundPolarDiffeomorph (S : SmoothSurfaceLink n k Y) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (e : Y ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²), (∀ z v w, (roundMetric (E := E₃) (n := 2)).inner (e z)
      (mfderiv (𝓡 2) (𝓡 2) e z v) (mfderiv (𝓡 2) (𝓡 2) e z w) = S.linkMetric.inner z v w) →
      Diffeomorph.pullbackMetricCross ((euclideanMetric (E := E₃)).restrictOpen puncturedThreeSpace)
        (roundPolarDiffeomorph e) = transverseMetric S := by
  let := S.linkAtlas
  let := S.linkManifold
  intro e he
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  change @inner ℝ E₃ _ (mfderiv 𝓣 (𝓡 3) (roundPolarDiffeomorph e) p v)
    (mfderiv 𝓣 (𝓡 3) (roundPolarDiffeomorph e) p w) = _
  rw [polarMap_mfderiv, polarMap_mfderiv, transverseMetric_inner]
  let z := e p.2
  have hort (u : TangentSpace (𝓡 2) z) : ⟪(z : E₃), dIncl (n := 2) z u⟫_ℝ = 0 := by
    rw [← dInclEquiv_coe (n := 2) z]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (dInclEquiv (n := 2) z u).property
  have hort' (u : TangentSpace (𝓡 2) z) : ⟪dIncl (n := 2) z u, (z : E₃)⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (hort u)
  have hnorm : ⟪(z : E₃), (z : E₃)⟫_ℝ = 1 := by simp
  have hinner := he p.2 v.2 w.2
  change roundInner z _ _ = _ at hinner
  rw [roundInner_apply] at hinner
  change ⟪v.1 • (z : E₃) + p.1.val • dIncl z _, w.1 • (z : E₃) + p.1.val • dIncl z _⟫_ℝ = _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hnorm,
    hort, hort', hinner]
  ring

end
end Metric.SplitCone
