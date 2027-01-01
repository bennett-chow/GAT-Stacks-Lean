import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.HarmonicDifferential
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import DifferentialGeometry.Bundle.TangentSpace

/-! Harmonic coordinate tuples centered and orthonormalized at a chosen point. -/

noncomputable section
open Manifold Bundle Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology InnerProductSpace
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]

private theorem exists_orthonormal_tangent_linearEquiv (g : SmoothRiemannianMetric (𝓡 n) M)
    (p : M) : ∃ T : (Euc n) ≃L[ℝ] TangentSpace (𝓡 n) p,
      ∀ v w, g.inner p (T v) (T w) = inner ℝ v w := by
  suffices h : ∃ A : (Euc n) ≃ₗ[ℝ] TangentSpace (𝓡 n) p,
      ∀ v w, g.inner p (A v) (A w) = inner ℝ v w by
    obtain ⟨A, hA⟩ := h; exact ⟨A.toContinuousLinearEquiv, hA⟩
  let P := TangentSpace (𝓡 n) p
  let : NormedAddCommGroup P := (g.toRiemannianMetric.toCore p).toNormedAddCommGroupOfTopology
    (g.toRiemannianMetric.continuousAt p) (g.toRiemannianMetric.isVonNBounded p)
  let : InnerProductSpace ℝ P := .ofCoreOfTopology (g.toRiemannianMetric.toCore p)
    (g.toRiemannianMetric.continuousAt p) (g.toRiemannianMetric.isVonNBounded p)
  let C : P ≃L[ℝ] (Euc n) := tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) p
  let b := (stdOrthonormalBasis ℝ P).reindex
    (finCongr (C.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))))
  let A : (Euc n) ≃ₗᵢ[ℝ] P := b.repr.symm
  exact ⟨A.toLinearEquiv, A.inner_map_map⟩

private theorem harmonic_linear_coordinates
    (g : SmoothRiemannianMetric (𝓡 n) M) {B : M → Euc n} {U : Set M} (hU : IsOpen U)
    (hB : ContMDiffOn (𝓡 n) (𝓡 n) ∞ B U)
    (hh : ∀ i : Fin n, ∀ z ∈ U, laplacian (LeviCivita g) g (fun y => B y i) z = 0)
    (P : (Euc n) →L[ℝ] ℝ) (c : ℝ) (z : M) (hz : z ∈ U) :
    laplacian (LeviCivita g) g (fun y => P (B y) - c) z = 0 := by
  have hcomp (j : Fin n) : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => B y j) U :=
    (EuclideanSpace.proj j : (Euc n) →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hB
  have hl := (contMDiffOn_harmonic_combination g (fun j y => B y j) hU hcomp hh
    (fun j => P (EuclideanSpace.single j 1))).2 z hz
  have heq (v : Euc n) : P v = ∑ j, P (EuclideanSpace.single j 1) * v j := by
    have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j 1 := by
      ext i; simp [Pi.single_apply, mul_ite]
    nth_rw 1 [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  have hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => P (B y)) U :=
    P.contDiff.contMDiff.comp_contMDiffOn hB
  rw [laplacian_sub_at_of_contMDiffAt (LeviCivita g) g (hs.contMDiffAt (hU.mem_nhds hz))
    contMDiffAt_const, laplacian_const, sub_zero]
  rw [show (fun y => P (B y)) = _ from funext fun y => heq (B y)]
  exact hl

variable [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Affine target changes yield a centered smooth harmonic map whose derivative
is the inverse of an explicit isometry from the Euclidean model to the tangent metric. -/
theorem exists_centered_normalized_harmonic_tuple (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {q : ℝ} (hq : 0 ≤ q) (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * q ^ 2)) :
    ∃ (U : Set M) (F : M → Euc n) (T : (Euc n) ≃L[ℝ] TangentSpace (𝓡 n) p),
      IsOpen U ∧ p ∈ U ∧ F p = 0 ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ F U ∧
      (∀ i : Fin n, ∀ z ∈ U, laplacian (LeviCivita g) g (fun y => F y i) z = 0) ∧
      mfderiv (𝓡 n) (𝓡 n) F p = (T.symm : TangentSpace (𝓡 n) p →L[ℝ] (Euc n)) ∧
      ∀ v w, g.inner p (T v) (T w) = inner ℝ v w := by
  obtain ⟨U, hU, hp, B, hB, hh, D, hD⟩ :=
    exists_harmonic_tuple_isInvertible_mfderiv hn g hg p hq hRic
  obtain ⟨T, hT⟩ := exists_orthonormal_tangent_linearEquiv g p
  let D' : TangentSpace (𝓡 n) p ≃L[ℝ] (Euc n) := D
  let A := (T.trans D').symm
  let F := fun z => A (B z - B p)
  have hF : ContMDiffOn (𝓡 n) (𝓡 n) ∞ F U :=
    A.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn (hB.sub contMDiffOn_const)
  refine ⟨U, F, T, hU, hp, by simp [F], hF, ?_, ?_, hT⟩
  · intro i z hz
    let P := (EuclideanSpace.proj i : (Euc n) →L[ℝ] ℝ).comp A.toContinuousLinearMap
    have heq : (fun y => F y i) = fun y => P (B y) - P (B p) := by
      funext y; exact P.map_sub _ _
    rw [heq]; exact harmonic_linear_coordinates g hU hB hh P (P (B p)) z hz
  · have hbase := (hB.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hs := hbase.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓡 n) (B p) p)
    have hcomp := A.toContinuousLinearMap.hasMFDerivAt.comp p hs
    ext v
    change (mfderiv (𝓡 n) (𝓡 n) (A.toContinuousLinearMap ∘ (B - fun _ => B p)) p) v = _
    rw [hcomp.mfderiv]
    change A ((show Euc n from mfderiv (𝓡 n) (𝓡 n) B p v) - 0) = T.symm v
    rw [sub_zero, ← hD]
    exact congrArg T.symm (D'.symm_apply_apply v)

end DifferentialGeometry
