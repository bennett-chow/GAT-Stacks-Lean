import IndexTheory.Geometry.UnitSphereBundle
import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.LocalTrivialization
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Local sphere products for the metric unit tangent bundle

Smooth orthonormal coframes give actual local product diffeomorphisms, with
the first factor equal to the canonical bundle projection.
-/

open Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.MetricUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every base point has a smooth local sphere product whose first coordinate
is exactly the unit tangent bundle projection. -/
theorem exists_localTrivialization (g : SmoothRiemannianMetric I M) (x₀ : M) :
    ∃ U : Opens M, x₀ ∈ U ∧ ∃ e :
      (Opens.comap ⟨projection g, (projection g).contMDiff.continuous⟩ U) ≃ₘ⟮
        𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ), I.prod (𝓡 n)⟯
        (U × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (∀ p, (e p).1.1 = projection g p.1) ∧
      (∀ z, projection g (e.symm z).1 = z.1.1) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨by simp⟩
  let q₀ : TangentSpace I x₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I x₀)).reindex
      (finCongr (Fact.out : Module.finrank ℝ E = n + 1))).repr
  obtain ⟨U, hU, hx₀, q, _, hback, hforward⟩ :=
    LinearIsometryEquiv.exists_contMDiff_coframe_trivialization_to
      (I := I) (F := E) (n := ∞) x₀ q₀
  let V : Opens M := ⟨U, hU⟩
  let W := Opens.comap ⟨projection g, (projection g).contMDiff.continuous⟩ V
  have hunit (p : MetricUnitTangent g) :
      q (base p) (vec p) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hh : ‖q (base p) (vec p)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, (q (base p)).inner_map_map]
      exact p.2
    nlinarith [norm_nonneg (q (base p) (vec p))]
  have hinvunit (x : M) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      g.inner x ((q x).symm v.1) ((q x).symm v.1) = 1 := by
    change inner ℝ ((q x).symm v.1) ((q x).symm v.1) = 1
    rw [(q x).symm.inner_map_map, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp v.2]
    norm_num
  let f : W → V × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun p => (⟨base p.1, p.2⟩, ⟨q (base p.1) (vec p.1), hunit p.1⟩)
  let b : V × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → W :=
    fun z => ⟨⟨⟨z.1.1, (q z.1.1).symm z.2.1⟩, hinvunit z.1.1 z.2⟩, z.1.2⟩
  have hf : ContMDiff
      𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
      (I.prod (𝓡 n)) ∞ f := by
    have hinc := (inclusion g).contMDiff.comp (contMDiff_subtype_val (U := W))
    have hc := hforward.comp_contMDiff hinc (fun p => p.2)
    apply ContMDiff.prodMk
    · apply (ContMDiff.subtypeVal_comp_iff V _).mp
      exact (projection g).contMDiff.comp contMDiff_subtype_val
    · exact hc.snd.codRestrict_sphere (fun p => hunit p.1)
  have hb : ContMDiff (I.prod (𝓡 n))
      𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ) ∞ b := by
    apply (ContMDiff.subtypeVal_comp_iff W _).mp
    apply (contMDiff_iff g _).mpr
    have hc : ContMDiff (I.prod (𝓡 n)) (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ∞
        (fun z : V × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          (z.1.1, z.2.1)) :=
      (contMDiff_subtype_val.comp contMDiff_fst).prodMk
        (contMDiff_coe_sphere.comp contMDiff_snd)
    exact hback.comp_contMDiff hc (fun z => ⟨z.1.2, Set.mem_univ _⟩)
  let e : W ≃ₘ⟮
      𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ), I.prod (𝓡 n)⟯
      (V × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    { toFun := f
      invFun := b
      left_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        change (⟨base p.1, (q (base p.1)).symm (q (base p.1) (vec p.1))⟩ :
          TangentBundle I M) = p.1.1
        rw [(q (base p.1)).symm_apply_apply]
        rfl
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact (q z.1.1).apply_symm_apply z.2.1
      contMDiff_toFun := hf
      contMDiff_invFun := hb }
  exact ⟨V, hx₀, e, (fun _ => rfl), (fun _ => rfl)⟩

end DifferentialGeometry.MetricUnitTangent
