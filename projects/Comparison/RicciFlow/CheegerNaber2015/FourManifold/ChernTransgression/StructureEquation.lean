/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.LeviCivitaForms
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.OneFormWedge

/-! Cartan's second structure equation in a smooth orthonormal tangent frame.
The curvature tensor on the right is that of the original metric. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.DifferentialForm Geometry.Curvature Geometry.Connection
  Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "d" => DifferentialForm.exteriorDerivative
local infixl:70 " ⋏ " => DifferentialForm.wedge
local notation "Idx" => Fin 4

/-- A smooth orthonormal four-frame on the current manifold, which can itself
be an open coordinate neighborhood. -/
structure OrthonormalFourFrame (g : SmoothRiemannianMetric I M) where
  field : Idx → Sec
  basis : ∀ x : M, Module.Basis Idx ℝ (TangentSpace I x)
  basis_apply : ∀ x i, basis x i = field i x
  orthonormal : ∀ x i j, g.inner x (field i x) (field j x) = if i = j then 1 else 0

variable {g : SmoothRiemannianMetric I M}

/-- Connection entry ωᵢⱼ in the standard convention ⟨eᵢ,∇eⱼ⟩. -/
def OrthonormalFourFrame.ω (F : OrthonormalFourFrame g) (i j : Idx) : DifferentialForm I M 1 :=
  connectionOneForm g (F.field i) (F.field j)

theorem OrthonormalFourFrame.ω_skew (F : OrthonormalFourFrame g) (i j : Idx) :
    F.ω i j = -F.ω j i := by
  ext x v
  have he : (fun p => g.inner p (F.field i p) (F.field j p)) =
      fun _ => (if i = j then (1 : ℝ) else 0) := funext fun p => F.orthonormal p i j
  have h := (LeviCivita_isMetricCompatible g).apply (F.field i).mdifferentiableAt
    (F.field j).mdifferentiableAt (v 0)
  rw [he,mfderiv_const] at h
  change 0 = _ + _ at h
  change g.inner x (F.field i x) ((LeviCivita g) (F.field j) x (v 0)) =
    (-1 : ℝ) * g.inner x (F.field j x) ((LeviCivita g) (F.field i) x (v 0))
  rw [g.symm x ((LeviCivita g) (F.field i) x (v 0))] at h
  rw [neg_one_mul]
  exact eq_neg_of_add_eq_zero_right h.symm

theorem OrthonormalFourFrame.ω_self (F : OrthonormalFourFrame g) (i : Idx) : F.ω i i = 0 := by
  ext x v
  have h := congrArg (fun q : DifferentialForm I M 1 => (q x v : ℝ)) (F.ω_skew i i)
  change (F.ω i i x v : ℝ) = (-1 : ℝ) * (F.ω i i x v : ℝ) at h
  change (F.ω i i x v : ℝ) = 0
  linarith

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private theorem sum_frame_products (F : OrthonormalFourFrame g) (x : M)
    (U V : TangentSpace I x) :
    ∑ k, g.inner x (F.field k x) U * g.inner x (F.field k x) V = g.inner x U V := by
  let b := F.basis x
  have hb i : b i = F.field i x := F.basis_apply x i
  have hbo (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using F.orthonormal x i j
  have hc (i : Idx) : b.repr U i = g.inner x (F.field i x) U := by
    rw [basis_repr_eq_sum_inv_inner g x b identityInvMetric
      (metricInverseInBasis_of_orthonormal g b hbo)]
    simp [identityInvMetric, diagonalInvMetric, hb, g.symm x U]
  have h := congrArg (g.inner x V) (b.sum_repr U)
  simp only [map_sum, map_smul, smul_eq_mul, hc, hb] at h
  simpa only [g.symm x V] using h

/-- The matrix curvature computed by the ordinary structure equation. -/
def OrthonormalFourFrame.Ω (F : OrthonormalFourFrame g) (i j : Idx) : DifferentialForm I M 2 :=
  d (F.ω i j) + ∑ k, F.ω i k ⋏ F.ω k j

/-- Evaluation on arbitrary smooth tangent directions agrees with the actual
Riemann endomorphism of the original Levi-Civita connection. -/
theorem OrthonormalFourFrame.curvature_apply (F : OrthonormalFourFrame g)
    (i j : Idx) (X Y : Sec) (x : M) :
    F.Ω i j x ![X x,Y x] =
      g.inner x (F.field i x) (riemannOp (LeviCivita g) x (X x) (Y x) (F.field j x)) := by
  let w : Fin 2 → TangentSpace I x := ![X x,Y x]
  have hadd (f h : DifferentialForm I M 2) : (f+h) x w = f x w + h x w := rfl
  have hsum (S : Finset Idx) (f : Idx → DifferentialForm I M 2) :
      (∑ k ∈ S, f k) x w = ∑ k ∈ S, f k x w := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hadd, ih]
  have hentry (k : Idx) : (F.ω i k ⋏ F.ω k j) x w =
      -(g.inner x (F.field k x) (covariantAlong g X (F.field i) x) *
        g.inner x (F.field k x) (covariantAlong g Y (F.field j) x)) +
       g.inner x (F.field k x) (covariantAlong g Y (F.field i) x) *
        g.inner x (F.field k x) (covariantAlong g X (F.field j) x) := by
    rw [F.ω_skew i k]
    change ContinuousAlternatingMap.wedgeProduct ((-F.ω k i) x) (F.ω k j x) _ ![X x,Y x] = _
    rw [wedge_one_one]
    change ((-1 : ℝ) * _) * _ - ((-1 : ℝ) * _) * _ = _
    simp only [neg_mul,one_mul,sub_neg_eq_add]
    rfl
  change (d (F.ω i j) + ∑ k, F.ω i k ⋏ F.ω k j) x w = _
  rw [hadd, hsum]
  simp only [hentry, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_frame_products]
  change d (connectionOneForm g (F.field i) (F.field j)) x ![X x,Y x] + _ = _
  rw [exteriorDerivative_connectionOneForm]
  abel

end DifferentialGeometry.FourManifold.Chern
