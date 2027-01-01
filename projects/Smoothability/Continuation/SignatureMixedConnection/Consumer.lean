import Continuation.SignatureMixedConnection.All
import Continuation.SignatureAlternatingL2.UnitModel
import Continuation.SignatureTensorL2.MixedSections

/-! The original mixed connection agrees with the induced connection and its unit evaluation. -/
noncomputable section
open Bundle CovariantDerivative DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (r s : ℕ) :
    TensorRSNabla.tensorRSCovariantDerivative I M r s cov =
      HomConnectionGen.homBundleCovariantDerivativeGen I M
        (Tensor0SModel r ℝ E) (fun x : M => Tensor0SSpace r I x)
        (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
        (Tensor0SNabla.tensor0SCovariantDerivative I M r cov)
        (Tensor0SNabla.tensor0SCovariantDerivative I M s cov) := by
  rfl

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance (k : ℕ) (x : M) : Module ℝ (Tensor0SSpace k I x) :=
  tensor0SSpaceModule k x

example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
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
