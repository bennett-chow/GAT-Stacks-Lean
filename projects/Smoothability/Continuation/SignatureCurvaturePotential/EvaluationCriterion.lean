import Continuation.SignatureMixedCurvature.Evaluation
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! Local regularity of covariant tensor sections is detected by smooth evaluations. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.TensorMultilinear
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {m : WithTop ℕ∞} [IsManifold I (m + 1) M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace 𝕜 (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- A tensor section is `C^m` at a point iff its evaluations on `C^m` tangent
sections are `C^m` there. This includes degree zero and needs no global extension. -/
theorem contMDiffAt_section_iff_apply {s : ℕ} {x₀ : M}
    (T : ∀ x : M, Tensor0SSpace s I x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, Tensor0SModel s 𝕜 E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel s 𝕜 E) x (T x)) x₀ ↔
      ∀ (v : Fin s → ∀ x : M, TangentSpace I x),
        (∀ i, ContMDiffAt I (I.prod 𝓘(𝕜, E)) m
          (fun x => TotalSpace.mk' E x (v i x)) x₀) →
        ContMDiffAt I 𝓘(𝕜) m (fun x => T x (fun i => v i x)) x₀ := by
  let : ContMDiffVectorBundle m E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  constructor
  · exact fun hT v hv => contMDiffAt_section_apply T hT v hv
  · intro h
    classical
    let b := Module.finBasis 𝕜 E
    let B := continuousMultilinearMapBasis b s
    let e := trivializationAt E (TangentSpace I) x₀
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    let G := fun x => (trivializationAt (Tensor0SModel s 𝕜 E)
      (fun x => Tensor0SSpace s I x) x₀ ⟨x, T x⟩).2
    have hcoord : ContMDiffAt I 𝓘(𝕜, (Fin s → Fin (Module.finrank 𝕜 E)) → 𝕜) m
        (fun x => B.equivFunL (G x)) x₀ := by
      rw [contMDiffAt_pi_module_iff]
      intro σ
      have hframe (i : Fin (Module.finrank 𝕜 E)) :=
        (e.contMDiffOn_localFrame_baseSet (I := I) (n := m) b i).contMDiffAt
          (e.open_baseSet.mem_nhds hx₀)
      have hscalar := h (fun i => e.localFrame b (σ i)) (fun i => hframe (σ i))
      refine hscalar.congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
      change B.repr (G x) σ = T x (fun i => e.localFrame b (σ i) x)
      rw [continuousMultilinearMap_basis_repr]
      rw [Tensor0SSpace.trivializationAt_apply]
      congr 1
      funext i
      rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
      exact e.symmL_apply hx (b (σ i))
    have hsmooth := B.equivFunL.symm.toContinuousLinearMap.contMDiffAt.comp x₀ hcoord
    rw [contMDiffAt_section]
    exact hsmooth.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
      (B.equivFunL.symm_apply_apply (G x)).symm)

end DifferentialGeometry.TensorMultilinear
