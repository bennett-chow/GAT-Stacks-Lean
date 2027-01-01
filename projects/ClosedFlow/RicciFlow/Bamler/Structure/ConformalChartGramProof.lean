/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RiemannianVolumeConformalImageLocalSplit

/-! # (Vj-2a): the Gram-matrix form of `Φ^* g = λ² g` in charts, and the (Vi-1), (Hv-3) closers

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18 (l.750–771), behind l.770.

* `conformalChartGram : ConformalChartGramStatement` (Vj-2a). With `x = extChartAt a`,
  `y = extChartAt b`, `Φ̃ = y ∘ Φ ∘ x⁻¹` and `A` the matrix of `DΦ̃(x p)` in the chart model
  basis `(bₖ)`: `eⱼ = D(x⁻¹)(bⱼ)` (`chartBasisVecFiber_eq_mfderiv_extChartAt_symm`), the chain
  rule for `Φ̃` and `D(y⁻¹) ∘ Dy = id` give `DΦ(eⱼ) = Σₖ Aₖⱼ e'ₖ(Φ p)`; expanding
  `λ² G_a(p)ᵢⱼ = g(DΦ eᵢ, DΦ eⱼ)` bilinearly gives `(Aᵀ G_b(Φ p) A)ᵢⱼ`.
* `riemannianVolumeConformalImageLocal` (Vi-1) and `riemannianVolumeConformalImage` (Hv-3),
  unconditional, via `riemannianVolumeConformalImageLocal_of_gram` and
  `riemannianVolumeConformalImage_of_local`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

section Gram

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The chart frame of `b` at a point `q` of its chart source is `D(y⁻¹)(bₖ)` at `y q`
(`y = extChartAt b`), as an equation in the model space. -/
theorem chartBasisVecFiber_eq_mfderiv_extChartAt_symm_of_mem (b : M) {q : M}
    (hq : q ∈ (extChartAt (𝓡 n) b).source)
    (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    @Eq (EuclideanSpace ℝ (Fin n)) (chartBasisVecFiber (I := 𝓡 n) b k q)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (extChartAt (𝓡 n) b q)
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) k)) := by
  have h1 : @Eq (EuclideanSpace ℝ (Fin n)) (chartBasisVecFiber (I := 𝓡 n) b k q)
      (chartBasisVecFiber (I := 𝓡 n) b k
        ((extChartAt (𝓡 n) b).symm (extChartAt (𝓡 n) b q))) := by
    rw [(extChartAt (𝓡 n) b).left_inv hq]
  have h2 : @Eq (EuclideanSpace ℝ (Fin n)) (chartBasisVecFiber (I := 𝓡 n) b k
        ((extChartAt (𝓡 n) b).symm (extChartAt (𝓡 n) b q)))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (extChartAt (𝓡 n) b q)
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) k)) :=
    RicciFlow.Analysis.Manifold.chartBasisVecFiber_eq_mfderiv_extChartAt_symm b
      ((extChartAt (𝓡 n) b).map_source hq) k
  exact h1.trans h2

/-- `D(y⁻¹)(y q) ∘ Dy(q) = id` on the chart source, as an equation in the model space. -/
theorem mfderiv_extChartAt_symm_apply_mfderiv_extChartAt (b : M) {q : M}
    (hq : q ∈ (extChartAt (𝓡 n) b).source) (v : TangentSpace (𝓡 n) q) :
    @Eq (EuclideanSpace ℝ (Fin n))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm (extChartAt (𝓡 n) b q)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b) q v)) v := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) (x := b) hq
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  exact DFunLike.congr_fun h v

/-- **(Vj-2a) PROVED.** The Gram-matrix form of `Φ^* g = λ² g` in charts. -/
theorem conformalChartGram : ConformalChartGramStatement := by
  intro n M _ _ _ g lam Φ a b p hp hΦp hd hconf
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (extChartAt (𝓡 n) a).target, (extChartAt (𝓡 n) a).symm z = p :=
    ⟨_, (extChartAt (𝓡 n) a).map_source hp, (extChartAt (𝓡 n) a).left_inv hp⟩
  have hxz : extChartAt (𝓡 n) a ((extChartAt (𝓡 n) a).symm z) = z :=
    (extChartAt (𝓡 n) a).right_inv hz
  have hXd : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm z :=
    (mdifferentiableWithinAt_extChartAt_symm hz).mdifferentiableAt (by simp)
  have hYd : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b)
      (Φ ((extChartAt (𝓡 n) a).symm z)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (𝓡 n)])
  have hΦX : MDifferentiableAt (𝓡 n) (𝓡 n) (Φ ∘ (extChartAt (𝓡 n) a).symm) z := hd.comp z hXd
  have hFd : MDifferentiableAt (𝓡 n) (𝓡 n)
      (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) z := hYd.comp z hΦX
  have hdiff : DifferentiableAt ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) z :=
    mdifferentiableAt_iff_differentiableAt.1 hFd
  rw [hxz]
  refine ⟨hdiff, ?_⟩
  set A := conformalChartJacobianMatrix (n := n) Φ a b ((extChartAt (𝓡 n) a).symm z) with hAdef
  -- the chain rule for `Φ̃ = y ∘ Φ ∘ x⁻¹`, in the model space
  have hchain : ∀ v : EuclideanSpace ℝ (Fin n), @Eq (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) z v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b) (Φ ((extChartAt (𝓡 n) a).symm z))
        (mfderiv (𝓡 n) (𝓡 n) Φ ((extChartAt (𝓡 n) a).symm z)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm z v))) := by
    intro v
    have h1 : @Eq (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) z v)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) z v) := by
      rw [mfderiv_eq_fderiv]
      rfl
    refine h1.trans ?_
    rw [mfderiv_comp (x := z) hYd hΦX, mfderiv_comp (x := z) hd hXd]
    rfl
  -- the columns of `A`
  have hrepr : ∀ j, @Eq (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) z
        (chartModelBasis (EuclideanSpace ℝ (Fin n)) j))
      (∑ k, A k j • chartModelBasis (EuclideanSpace ℝ (Fin n)) k) := by
    intro j
    have hA : ∀ k, A k j = (chartModelBasis (EuclideanSpace ℝ (Fin n))).repr
        (fderiv ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) z
          (chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) k := by
      intro k
      rw [hAdef, conformalChartJacobianMatrix, LinearMap.toMatrix_apply, hxz]
      rfl
    simp_rw [hA]
    exact ((chartModelBasis (EuclideanSpace ℝ (Fin n))).sum_repr _).symm
  -- `DΦ(eⱼ) = Σₖ Aₖⱼ e'ₖ(Φ p)`
  have hΦe : ∀ j, mfderiv (𝓡 n) (𝓡 n) Φ ((extChartAt (𝓡 n) a).symm z)
      (chartBasisVecFiber (I := 𝓡 n) a j ((extChartAt (𝓡 n) a).symm z)) =
      (∑ k, A k j • chartBasisVecFiber (I := 𝓡 n) b k (Φ ((extChartAt (𝓡 n) a).symm z)) :
        TangentSpace (𝓡 n) (Φ ((extChartAt (𝓡 n) a).symm z))) := by
    intro j
    have he : @Eq (EuclideanSpace ℝ (Fin n))
        (chartBasisVecFiber (I := 𝓡 n) a j ((extChartAt (𝓡 n) a).symm z))
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm z
          (chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) :=
      RicciFlow.Analysis.Manifold.chartBasisVecFiber_eq_mfderiv_extChartAt_symm a hz j
    have hq : Φ ((extChartAt (𝓡 n) a).symm z) ∈ (extChartAt (𝓡 n) b).source := hΦp
    have hk : ∀ k, @Eq (EuclideanSpace ℝ (Fin n))
        (chartBasisVecFiber (I := 𝓡 n) b k (Φ ((extChartAt (𝓡 n) a).symm z)))
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm
          (extChartAt (𝓡 n) b (Φ ((extChartAt (𝓡 n) a).symm z)))
          (chartModelBasis (EuclideanSpace ℝ (Fin n)) k)) := fun k =>
      chartBasisVecFiber_eq_mfderiv_extChartAt_symm_of_mem b hq k
    have hYs := mfderiv_extChartAt_symm_apply_mfderiv_extChartAt b hq
      (mfderiv (𝓡 n) (𝓡 n) Φ ((extChartAt (𝓡 n) a).symm z)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm z
          (chartModelBasis (EuclideanSpace ℝ (Fin n)) j)))
    have hlin : ∀ (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (c : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ),
        T (∑ k, c k • chartModelBasis (EuclideanSpace ℝ (Fin n)) k) =
          ∑ k, c k • T (chartModelBasis (EuclideanSpace ℝ (Fin n)) k) := fun T c => by
      simp only [map_sum, map_smul]
    have s1 : @Eq (EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) (𝓡 n) Φ ((extChartAt (𝓡 n) a).symm z)
          (chartBasisVecFiber (I := 𝓡 n) a j ((extChartAt (𝓡 n) a).symm z)))
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm
          (extChartAt (𝓡 n) b (Φ ((extChartAt (𝓡 n) a).symm z)))
          (fderiv ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) z
            (chartModelBasis (EuclideanSpace ℝ (Fin n)) j))) := by
      rw [he, hchain]
      exact hYs.symm
    have s2 : @Eq (EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm
          (extChartAt (𝓡 n) b (Φ ((extChartAt (𝓡 n) a).symm z)))
          (fderiv ℝ (extChartAt (𝓡 n) b ∘ Φ ∘ (extChartAt (𝓡 n) a).symm) z
            (chartModelBasis (EuclideanSpace ℝ (Fin n)) j)))
        (∑ k, A k j • (chartBasisVecFiber (I := 𝓡 n) b k (Φ ((extChartAt (𝓡 n) a).symm z)) :
          EuclideanSpace ℝ (Fin n))) := by
      rw [hrepr j]
      refine (hlin (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm
          (extChartAt (𝓡 n) b (Φ ((extChartAt (𝓡 n) a).symm z)))) fun k => A k j).trans ?_
      exact Finset.sum_congr rfl fun k _ => by rw [hk k]; rfl
    exact s1.trans s2
  ext i j
  rw [Matrix.smul_apply, chartGramMatrix_apply, smul_eq_mul, ← hconf, hΦe i, hΦe j]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, chartGramMatrix_apply, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **(Vi-1) PROVED.** Local chart change of variables for a conformal injective map. -/
theorem riemannianVolumeConformalImageLocal : RiemannianVolumeConformalImageLocalStatement :=
  riemannianVolumeConformalImageLocal_of_gram conformalChartGram

/-- **(Hv-3) PROVED.** `vol(Φ B) ≥ λⁿ vol B` for a conformal injective map (Borel and
measurable-hull cases as in `riemannianVolumeConformalImage_of_local`). -/
theorem riemannianVolumeConformalImage : RiemannianVolumeConformalImageStatement :=
  riemannianVolumeConformalImage_of_local riemannianVolumeConformalImageLocal

end Gram

end RicciFlow.Bamler.Structure
