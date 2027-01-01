/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChartDefectLocalLowerSplit

/-! # Box 2.18, child (Dl-4): the squared soliton defect is positive where the identity fails

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), (2.19)
(l.748–752), proof via Theorem 15.69 (l.5581), second paragraph (l.5607–5614).

`Box218ChartDefectPosStatement` (`Box218ChartDefectLocalLowerSplit.lean:81`, frozen) is proved
here (`box218ChartDefectPos`). Pure linear algebra at one point:

* `exists_orthonormal_frame_bilin_ne_zero`: a bilinear form on `T_p M` (`M` modelled on `ℝ^d`)
  that does not vanish on `(v₀, w₀)` has a nonzero entry `B(eᵢ, eⱼ)` in some `g`-orthonormal
  frame `e` (an orthonormal basis of `(T_p M, g_p)`; a bilinear form vanishing on a basis is `0`).
* `B_s = Ric + ∇²f - g/(2|s|)` is bilinear at `p₀`, so some frame sum `∑ᵢⱼ B_s(eᵢ, eⱼ)²` is
  positive, and so is its supremum `box218ChartSolitonDefect`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- A bilinear form on a tangent space of a Riemannian manifold modelled on `ℝ^d` that does not
vanish on `(v₀, w₀)` has a nonzero entry `B(eᵢ, eⱼ)` in some `g`-orthonormal frame `e`. -/
theorem exists_orthonormal_frame_bilin_ne_zero {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (p : M)
    (B : TangentSpace (𝓡 d) p →ₗ[ℝ] TangentSpace (𝓡 d) p →ₗ[ℝ] ℝ)
    {v₀ w₀ : TangentSpace (𝓡 d) p} (hB : B v₀ w₀ ≠ 0) :
    ∃ e : Fin d → TangentSpace (𝓡 d) p,
      (∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) ∧ ∃ i j, B (e i) (e j) ≠ 0 := by
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 d) p) = d := finrank_euclideanSpace_fin
  let cd : InnerProductSpace.Core ℝ (TangentSpace (𝓡 d) p) := g.toRiemannianMetric.toCore p
  have hc : ContinuousAt (fun v : TangentSpace (𝓡 d) p => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt p
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace (𝓡 d) p |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded p
  let nag : NormedAddCommGroup (TangentSpace (𝓡 d) p) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace (𝓡 d) p) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  let b : OrthonormalBasis (Fin d) ℝ (TangentSpace (𝓡 d) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 d) p)).reindex (finCongr hdim)
  refine ⟨fun i => b i, fun i j => (orthonormal_iff_ite.mp b.orthonormal) i j, ?_⟩
  by_contra h
  push Not at h
  have hzero : B = 0 := LinearMap.ext_basis b.toBasis b.toBasis fun i j => h i j
  exact hB (by simp [hzero])

/-- **(Dl-4) `Box218ChartDefectPosStatement`**: if `B_s = Ric + ∇²f - g/(2|s|)` does not vanish
on `(v₀, w₀)` at `p₀`, then the squared soliton defect `D_s(p₀)` is positive. -/
theorem box218ChartDefectPos : Box218ChartDefectPosStatement := by
  intro n _ Y₀ τ₀ Tinf L φ _ s p₀ v₀ w₀ hne
  let B : TangentSpace (𝓡 φ.dim) p₀ →ₗ[ℝ] TangentSpace (𝓡 φ.dim) p₀ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w => ricciTensor (φ.metric s) p₀ v w +
        hessFun (φ.metric s) (fun q : φ.Carrier => box218FlowPotential L (φ (q, s)).val)
          p₀ v w - (|(s : ℝ)|⁻¹ / 2) * (φ.metric s).inner p₀ v w)
      (fun v₁ v₂ w => by
        simp only [map_add, _root_.add_apply, LinearMap.add_apply]
        ring)
      (fun a v w => by
        simp only [map_smul, _root_.smul_apply, LinearMap.smul_apply, smul_eq_mul]
        ring)
      (fun v w₁ w₂ => by
        simp only [map_add]
        ring)
      (fun a v w => by
        simp only [map_smul, smul_eq_mul]
        ring)
  have hBapp : ∀ v w, B v w = ricciTensor (φ.metric s) p₀ v w +
      hessFun (φ.metric s) (fun q : φ.Carrier => box218FlowPotential L (φ (q, s)).val)
        p₀ v w - (|(s : ℝ)|⁻¹ / 2) * (φ.metric s).inner p₀ v w := fun _ _ => rfl
  have hB : B v₀ w₀ ≠ 0 := by
    rw [hBapp]
    exact sub_ne_zero.2 hne
  obtain ⟨e, he, i, j, hij⟩ := exists_orthonormal_frame_bilin_ne_zero (φ.metric s) p₀ B hB
  have hpos : 0 < ∑ i, ∑ j, (B (e i) (e j)) ^ 2 :=
    Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨j, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hij).symm⟩⟩
  simp only [hBapp] at hpos
  unfold box218ChartSolitonDefect
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 hpos) (le_iSup₂_of_le e he le_rfl)

end RicciFlow.Bamler.Structure
