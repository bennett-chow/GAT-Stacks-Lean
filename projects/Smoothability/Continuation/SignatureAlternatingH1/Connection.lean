import Continuation.SignatureMixedConnection.Mixed
import Continuation.SignatureAlternatingL2.UnitModel
import Continuation.SignatureTensorL2.MixedSections
import Continuation.SignatureInducedConnection.Comparison
import Continuation.SignatureHodgeParallel.TensorRules

/-! Slot naturality and parallel unit evaluation for the actual original tensor connections. -/
noncomputable section
open Bundle CovariantDerivative DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance (k : ℕ) (x : M) : Module ℝ (Tensor0SSpace k I x) :=
  tensor0SSpaceModule k x

theorem DifferentialGeometry.TensorRSNabla.tensorRSCovariantDerivative_apply_unitZero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (k : ℕ)
    (S : MixedSection ℝ E I (TangentSpace I) ∞ 0 k) (x : M) (v : TangentSpace I x) :
    (TensorRSNabla.tensorRSCovariantDerivative I M 0 k cov S x v) (unitTensor (I := I) x) =
      cov.multilinear k (MixedSection.toMultilinearSection ∞ S) x v := by
  let w : Cₛ^∞⟮I; Tensor0SModel 0 ℝ E, (fun y : M => Tensor0SSpace 0 I y)⟯ :=
    ⟨fun y => unitTensor (I := I) y, by
      apply (Tensor0SNabla.contMDiff_scalarFn_iff_section I M _).mp
      change ContMDiff I 𝓘(ℝ, ℝ) ∞ (Tensor0SNabla.scalarFn I M
        (fun _ : M => Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ))))
      rw [Tensor0SNabla.scalarFn_unitZero]
      exact contMDiff_const⟩
  have hp := TensorRSNabla.tensorRSCovariantDerivative_apply I M 0 k cov S w x v
  have hw : Tensor0SNabla.tensor0SCovariantDerivative I M 0 cov w x v = 0 :=
    Tensor0SNabla.tensor0SCovariantDerivative_unitZero_eq_zero I M cov x v
  rw [hw, map_zero, sub_zero, Tensor0SNabla.tensor0SCovariantDerivative_eq_multilinear] at hp
  exact hp

/-- The actual induced tensor connection commutes with arbitrary reindexing of covariant slots. -/
theorem CovariantDerivative.multilinear_domDomCongr {s t : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (e : Fin s ≃ Fin t) (A : Tensor0SField ∞ s (I := I) (M := M))
    (x : M) (X : TangentSpace I x) :
    cov.multilinear t (fun y => Tensor0SField.domDomCongr ∞ e A y) x X =
      ContinuousMultilinearMap.domDomCongr e (cov.multilinear s A x X) := by
  ext v
  rw [← totalNabla0SFun_apply_eq_multilinear,
    totalNabla0SFun_domDomCongr_apply, totalNabla0SFun_apply_eq_multilinear]
  rfl
