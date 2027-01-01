/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.FramePolynomial

/-! Continuity of the intrinsic Chern density through collisions of principal curvatures. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator Geometry.Curvature
  Tensor0SBundle Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
variable {Q : RoundSphereQuotient V₄ 3}

private theorem angular_basis_of_orthonormal (h : SmoothRiemannianMetric (𝓡 3) Q.Q) (z : Q.Q)
    (B : Fin 3 → TangentSpace (𝓡 3) z)
    (hB : ∀ i k, h.inner z (B i) (B k) = if i = k then 1 else 0) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) z), ∀ i, b i = B i := by
  classical
  have hli : LinearIndependent ℝ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval := congrArg (fun v => h.inner z (B i) v) hc
    simpa [map_sum,hB,mul_ite] using hval
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace (𝓡 3) z) := by
    rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard,
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M]

/-- The original Chern scalar is continuous for a smooth slice of a regular level.
A moving local orthonormal frame gives polynomial coefficients across repeated eigenvalues. -/
theorem continuous_originalChernBoundaryDensity (h : SmoothRiemannianMetric (𝓡 3) Q.Q)
    (g : SmoothRiemannianMetric (𝓡 4) M) {u : M → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ u)
    {j : Q.Q → M} (hj : ContMDiff (𝓡 3) (𝓡 4) ∞ j)
    (hreg : ∀ z, 0 < normGradSqFun g u (j z)) :
    Continuous (originalChernBoundaryDensity h g u j) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  let η : Fin 3 → Fin (Module.finrank ℝ V₃) := Fin.cast finrank_euclideanSpace_fin.symm
  let B (i : Fin 3) (z : Q.Q) := smoothOrthoFrame h x (η i) z
  let E (i : Fin 3) (z : Q.Q) := mfderiv (𝓡 3) (𝓡 4) j z (B i z)
  have hE (i : Fin 3) : Continuous (fun z => (⟨j z,E i z⟩ : TangentBundle (𝓡 4) M)) :=
    (hj.continuous_tangentMap (by simp)).comp (smoothOrthoFrame_smooth h x (η i)).continuous
  let A (z : Q.Q) : Matrix (Fin 3) (Fin 3) ℝ := fun i k =>
    (Real.sqrt (normGradSqFun g u (j z)))⁻¹ * hessFun g u (j z) (E k z) (E i z)
  let R (z : Q.Q) : Matrix (Fin 3) (Fin 3) ℝ := fun i k =>
    ∑ l, metricRm04StandardAt g (j z) (E l z) (E k z) (E i z) (E l z)
  have hgrad := Real.continuous_sqrt.comp ((normGradSqFun_contMDiff g hu).continuous.comp
    hj.continuous)
  have hA (i k : Fin 3) : Continuous (fun z => A z i k) :=
    (hgrad.inv₀ (fun z => (Real.sqrt_pos.mpr (hreg z)).ne')).mul
      (continuous_hessian_along g hu hj.continuous (E k) (E i) (hE k) (hE i))
  have hR (i k : Fin 3) : Continuous (fun z => R z i k) := continuous_finsetSum _ (fun l _ =>
    continuous_curvature_along g hj.continuous (E l) (E k) (E i) (E l) (hE l) (hE k) (hE i) (hE l))
  apply (continuous_chernMatrixDensity hA hR).continuousAt.congr
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓡 3) (M := Q.Q) x] with z hz
  have hb (i k : Fin 3) : h.inner z (B i z) (B k z) = if i = k then 1 else 0 := by
    simpa [B,η] using smoothOrthoFrame_orthonormal h x hz (η i) (η k)
  obtain ⟨b,hb'⟩ := angular_basis_of_orthonormal h z (fun i => B i z) hb
  have hb'' (i k : Fin 3) : h.inner z (b i) (b k) = if i = k then 1 else 0 := by
    rw [hb',hb',hb]
  simpa only [hb',A,R,E] using (originalChernBoundaryDensity_eq_matrix h g u j z b hb'').symm

end DifferentialGeometry.FourManifold
