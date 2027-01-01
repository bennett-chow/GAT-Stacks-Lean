import Continuation.SignatureCovariantTensor.TotalEvaluation
import Continuation.SignatureMixedCurvature.Evaluation
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-! Smoothness of the original total covariant derivative in every tensor degree. -/

noncomputable section
open Bundle Set Filter DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.Tensor.Multilinear DifferentialGeometry.TensorMultilinear
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace 𝕜 (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- A smooth connection sends every original smooth covariant tensor field to a
smooth field by the literal original total derivative, in all ranks including zero. -/
theorem totalNabla0S_regularity (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (α : Tensor0SField ∞ s (I := I) (M := M)) : TotalNabla0SRegular s cov α := by
  let := tensor0SBundleTopology (I := I) (M := M) s
  let := tensor0SBundleTopology (I := I) (M := M) (s + 1)
  let : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let b := Module.finBasis 𝕜 E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I) ∞ b
    (fun p => totalNabla0SFun s cov α p)).mpr ?_
  intro σ x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let V : Fin (s + 1) → (p : M) → TangentSpace I p := fun a => e.localFrame b (σ a)
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hV (a : Fin (s + 1)) : ContMDiffOn I I.tangent ∞ (T% (V a)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ b (σ a)
  have hpair : ContMDiffOn I 𝓘(𝕜, 𝕜) ∞
      (fun p => α p (fun a : Fin s => V a.succ p)) e.baseSet := by
    intro p hp
    exact (contMDiffAt_section_apply (fun p => α p) (α.contMDiff p)
      (fun a => V a.succ) (fun a => (hV a.succ).contMDiffAt
        (e.open_baseSet.mem_nhds hp))).contMDiffWithinAt
  have hd := hpair.contMDiffOn_mvfderiv_apply e.open_baseSet (hV 0) (by simp)
  have hconn (a : Fin s) : ContMDiffOn I I.tangent ∞
      (T% (fun p => cov (V a.succ) p (V 0 p))) e.baseSet := by
    have hs : ContMDiffOn I I.tangent (∞ + 1) (T% (V a.succ)) e.baseSet := by
      simpa using hV a.succ
    exact ((hcov e.open_baseSet).contMDiff hs).clm_bundle_apply (hV 0)
  have hterm (a : Fin s) : ContMDiffOn I 𝓘(𝕜, 𝕜) ∞
      (fun p => α p (Function.update (fun b : Fin s => V b.succ p) a
        (cov (V a.succ) p (V 0 p)))) e.baseSet := by
    intro p hp
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_section_apply (fun p => α p) (α.contMDiff p)
    intro i
    by_cases hi : i = a
    · subst i
      simpa only [Function.update_self] using
        (hconn a).contMDiffAt (e.open_baseSet.mem_nhds hp)
    · simpa only [Function.update_of_ne hi] using
        (hV i.succ).contMDiffAt (e.open_baseSet.mem_nhds hp)
  have hsum : ContMDiffOn I 𝓘(𝕜, 𝕜) ∞
      (fun p => ∑ a : Fin s, α p (Function.update (fun b : Fin s => V b.succ p) a
        (cov (V a.succ) p (V 0 p)))) e.baseSet :=
    contMDiffOn_finsetSum (t := Finset.univ) (fun a _ => hterm a)
  have hscalar := (hd.sub hsum).contMDiffAt (e.open_baseSet.mem_nhds hx₀)
  refine hscalar.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with p hp
  rw [continuousMultilinearMap_basis_repr]
  change tensor0SModelAt (s + 1) x₀ p (totalNabla0SFun s cov α p)
    (fun j => b (σ j)) = _
  rw [tensor0SModelAt_apply]
  have hv (a : Fin (s + 1)) : e.symmL 𝕜 p (b (σ a)) = V a p :=
    TauCeti.Manifold.symmL_basis_eq_localFrame b hp (σ a)
  change totalNabla0SFun s cov α p (fun a => e.symmL 𝕜 p (b (σ a))) = _
  simp only [hv]
  have hslots : (fun a => V a p) = Fin.cons (V 0 p) (fun a => V a.succ p) := by
    funext a
    exact Fin.cases rfl (fun _ => rfl) a
  rw [hslots]
  exact totalNabla0SFun_apply_differentiable_slots s cov α (fun a => V a.succ)
    (fun a => ((hV a.succ).contMDiffAt (e.open_baseSet.mem_nhds hp)).mdifferentiableAt
      (by simp)) (V 0 p)

end DifferentialGeometry.Tensor0SBundle
