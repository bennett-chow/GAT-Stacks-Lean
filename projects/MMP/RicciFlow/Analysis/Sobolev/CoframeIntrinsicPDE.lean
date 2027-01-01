/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalVectorIntrinsicDiffusion
import RicciFlow.Analysis.Sobolev.VectorInverseMassDerivative

/-! # Actual moving inverse-mass pairings and the intrinsic coframe PDE -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The actual moving inverse-mass pairing differentiates in the original tangent fiber. -/
def inverseMassPairDerivativeContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M) (c : ℝ) : Prop :=
  ∀ r : ℝ, c - r ∈ D.regular → ∀ (x : M) (v : TangentSpace I x)
    (Y : ℝ → TangentSpace I x) (Ydot : TangentSpace I x), HasDerivAt Y Ydot r →
    let g := fun s => S.family.metric (c - s)
    let Γ := fun s => Pro.MovingMass.vecCoefficient (g s) q x v
    HasDerivAt (fun s => (g s).inner x (Γ s) (Y s))
      ((g r).inner x (Γ r) Ydot -
        metricScalarAt (g r) x * (g r).inner x (Γ r) (Y r)) r

/-- The actual normalized coframe equations characterize the intrinsic vector PDE. -/
def coframeIntrinsicPDEContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M) (c : ℝ) : Prop :=
  ∀ (r : ℝ), c - r ∈ D.regular →
    let g := fun s => S.family.metric (c - s)
    ∀ (n : ℕ) (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
      (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M), IsOpen W →
      (∀ x ∈ W, ∀ v : TangentSpace I x, v = ∑ l, mvfderiv I (ξ l) x v • (V l).val x) →
      ∀ (Γ : Fin n → ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M)),
        (∀ i s x, (Γ i s).val x =
          Pro.MovingMass.vecCoefficient (g s) q x (gradFun q (ξ i) x)) →
      ∀ A : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ i x, (A i).val x = -vectorReconstructionAt x (rawTensorConnLap (g r) 1 0
          (fun y => (compactTangentTensorEquiv (g r) (Γ i r)).toSection y) x) +
            ricciSharp (g r) x ((Γ i r).val x) +
              metricScalarAt (g r) x • (Γ i r).val x) →
      ∀ hF : ∀ i, compactFrameForcingContract (g r) (Γ i r) (A i) V ξ W,
        let a := fun i => (hF i).choose
        let b := fun i => (hF i).choose_spec.choose
        ∀ (Y : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M), x ∈ W →
          DifferentiableAt ℝ (fun s => Y s x) r →
          ((∀ i, deriv (fun s => (g s).inner x ((Γ i s).val x) (Y s x)) r =
            laplacian (LeviCivita (g r)) (g r)
              (fun y => (g r).inner y ((Γ i r).val y) (Y r y)) x +
            ((∑ j, mvfderiv I (ξ j) x (Y r x) * (a i j).val x) +
              ∑ j, ∑ l, mvfderiv I (fun y => mvfderiv I (ξ j) y (Y r y)) x
                ((V l).val x) * (b i j l).val x) -
            metricScalarAt (g r) x * (g r).inner x ((Γ i r).val x) (Y r x)) ↔
          deriv (fun s => Y s x) r = rawBundleConnLap (g r) (LeviCivita (g r)) (Y r) x -
            ricciSharp (g r) x (Y r x) - metricScalarAt (g r) x • Y r x)

open private inverse_density_derivative from
  RicciFlow.Analysis.Sobolev.VectorInverseMassDerivative

/-- Differentiate the actual inverse-mass pairing without changing its native fiber. -/
theorem inverse_mass_pair_derivative {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) (c : ℝ) : inverseMassPairDerivativeContract S q c := by
  intro r hr x v Y Ydot hY g Γ
  have hρ := inverse_density_derivative S hS q c r hr x
  let B : E →L[ℝ] ℝ := q.inner x v
  have hq : HasDerivAt (fun s => q.inner x v (Y s)) (q.inner x v Ydot) r :=
    B.hasFDerivAt.comp_hasDerivAt r hY
  have hp := hρ.mul hq
  have he : (fun s => (g s).inner x (Γ s) (Y s)) =
      fun s => Pro.MovingMass.density (g s) q x * q.inner x v (Y s) := by
    funext s
    exact Pro.MovingMass.vecCoefficient_pair (g s) q x v (Y s)
  rw [he]
  convert hp using 1
  simp only [Γ, Pro.MovingMass.vecCoefficient_pair]
  ring

/-- Actual coframe scalar equations are equivalent to the intrinsic vector evolution. -/
theorem coframe_intrinsic_pde {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) (c : ℝ) : coframeIntrinsicPDEContract S q c := by
  intro r hr g n V ξ W hW hspan Γ hΓ A hA hF a b Y x hx hY
  classical
  let L := rawBundleConnLap (g r) (LeviCivita (g r)) (Y r) x -
    ricciSharp (g r) x (Y r x) - metricScalarAt (g r) x • Y r x
  have hd (i) : deriv (fun s => (g s).inner x ((Γ i s).val x) (Y s x)) r =
      (g r).inner x ((Γ i r).val x) (deriv (fun s => Y s x) r) -
        metricScalarAt (g r) x * (g r).inner x ((Γ i r).val x) (Y r x) := by
    apply HasDerivAt.deriv
    simpa only [hΓ] using inverse_mass_pair_derivative S hS q c r hr x
      (gradFun q (ξ i) x) (fun s => Y s x) (deriv (fun s => Y s x) r) hY.hasDerivAt
  have hi (i) := local_vector_intrinsic_diffusion (g r) n V ξ W hW hspan
    (Γ i r) (A i) (hA i) (hF i) (Y r) x hx
  have hp (i) (v : TangentSpace I x) : (g r).inner x ((Γ i r).val x) v =
      Pro.MovingMass.density (g r) q x * mvfderiv I (ξ i) x v := by
    rw [hΓ, Pro.MovingMass.vecCoefficient_pair, inner_gradFun]
    rfl
  have hn : Pro.MovingMass.density (g r) q x ≠ 0 :=
    ne_of_gt (Pro.MovingMass.density_positive (g r) q x)
  constructor
  · intro h
    have hpair (i) : (g r).inner x ((Γ i r).val x) (deriv (fun s => Y s x) r) =
        (g r).inner x ((Γ i r).val x) L := by
      have hh := h i
      rw [hd i, hi i] at hh
      exact sub_left_inj.mp hh
    have hcomp (i) : mvfderiv I (ξ i) x (deriv (fun s => Y s x) r) =
        mvfderiv I (ξ i) x L := by
      have hh := hpair i
      rw [hp, hp] at hh
      exact mul_left_cancel₀ hn hh
    calc
      deriv (fun s => Y s x) r =
          ∑ i, mvfderiv I (ξ i) x (deriv (fun s => Y s x) r) • (V i).val x :=
        hspan x hx _
      _ = ∑ i, mvfderiv I (ξ i) x L • (V i).val x := by simp only [hcomp]
      _ = L := (hspan x hx L).symm
  · intro h i
    rw [hd i, hi i, h]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
