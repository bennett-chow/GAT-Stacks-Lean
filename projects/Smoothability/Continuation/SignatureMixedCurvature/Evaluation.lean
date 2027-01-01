import Continuation.SignatureMixedCurvature.BundleBasis

/-! Smooth evaluation of the original covariant tensor sections in every degree. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.TensorMultilinear
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiffAt_model_apply {m : WithTop ℕ∞} {x : M} :
    ∀ (n : ℕ) (T : M → ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) 𝕜),
    ContMDiffAt I 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) 𝕜) m T x →
    ∀ (v : Fin n → M → E), (∀ i, ContMDiffAt I 𝓘(𝕜, E) m (v i) x) →
    ContMDiffAt I 𝓘(𝕜, 𝕜) m (fun p => T p (fun i => v i p)) x := by
  intro n
  induction n with
  | zero =>
    intro T hT v _
    have h := (continuousMultilinearCurryFin0 𝕜 E 𝕜).toContinuousLinearMap.contMDiffAt.comp x hT
    convert h using 1
    funext p
    change T p (fun i => v i p) = T p 0
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro T hT v hv
    have hcurry : ContMDiff 𝓘(𝕜, ContinuousMultilinearMap 𝕜
        (fun _ : Fin (n + 1) => E) 𝕜)
        𝓘(𝕜, E →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) 𝕜) m
        (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => E) 𝕜) :=
      (continuousMultilinearCurryLeftEquiv 𝕜
        (fun _ : Fin (n + 1) => E) 𝕜).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff
    have hc := hcurry.contMDiffAt.comp x hT
    have ha := hc.clm_apply (hv 0)
    have h := ih (fun p => ((continuousMultilinearCurryLeftEquiv 𝕜
      (fun _ : Fin (n + 1) => E) 𝕜) (T p)) (v 0 p)) ha
      (fun i => v i.succ) (fun i => hv i.succ)
    convert h using 1
    funext p
    change T p (fun i => v i p) = T p (Fin.cons (v 0 p) (fun i => v i.succ p))
    congr 1
    funext i
    exact (Fin.cases rfl (fun _ => rfl) i)

variable [IsManifold I 1 M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace 𝕜 (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- Evaluation of a smooth covariant tensor section on smooth tangent sections
preserves the common regularity, including degree zero. -/
theorem contMDiffAt_section_apply
    {m : WithTop ℕ∞} {n : ℕ} {x₀ : M}
    (T : ∀ b : M, Tensor0SSpace n I b)
    (hT : ContMDiffAt I (I.prod 𝓘(𝕜, Tensor0SModel n 𝕜 E)) m
      (fun b => TotalSpace.mk' (Tensor0SModel n 𝕜 E) b (T b)) x₀)
    (v : Fin n → ∀ b : M, TangentSpace I b)
    (hv : ∀ i, ContMDiffAt I (I.prod 𝓘(𝕜, E)) m
      (fun b => TotalSpace.mk' E b (v i b)) x₀) :
    ContMDiffAt I 𝓘(𝕜, 𝕜) m
      (fun b => Tensor0SSpace.eval (T b) (fun i => v i b)) x₀ := by
  have hTc := (contMDiffAt_section (F := Tensor0SModel n 𝕜 E)
    (E := fun b : M => Tensor0SSpace n I b) x₀).mp hT
  have hvc := fun i => (contMDiffAt_section (F := E)
    (E := (TangentSpace I : M → Type _)) x₀).mp (hv i)
  have h := contMDiffAt_model_apply n _ hTc _ hvc
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with p hp
  rw [Tensor0SSpace.trivializationAt_apply]
  change T p (fun i => v i p) = T p _
  congr 1
  funext i
  rw [Trivialization.symmL_apply _ hp]
  exact ((trivializationAt E (TangentSpace I) x₀).symm_apply_apply_mk hp (v i p)).symm

end DifferentialGeometry.TensorMultilinear
