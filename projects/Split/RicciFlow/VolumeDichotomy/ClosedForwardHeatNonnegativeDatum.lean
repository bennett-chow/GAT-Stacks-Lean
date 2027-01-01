/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardHeatActual
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierDifference

/-! # Genuine closed-source forward heat for arbitrary nonnegative compact data -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)] [SigmaCompactSpace N] [ConnectedSpace N]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

theorem CandidateCanonicalLimitWitness.closedForward_exists_nonnegative_compact_solution
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {Q a h : ℝ} (hQ : 0 < Q) (hah : a < h) (hh : h < Q)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hcomp : HasCompactSupport φ) (hnonneg : ∀ x, 0 ≤ φ x) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : ℝ → M → ℝ, ContinuousOn (uncurry U) (Icc a h ×ˢ univ) ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry U) (Ioo a h ×ˢ univ) ∧ U a = φ ∧
      (∀ t ∈ Icc a h, ∀ x, U t x ∈ Icc 0 C) ∧
      ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => U s x)
        (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t)) (localSignScaledMetric hn Q hQ t)
          (U t) x) t := by
  obtain ⟨D, hD⟩ := (hcomp.isCompact_range hφ.continuous).bddAbove
  let C := max 1 D
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hsmall (x : M) : φ x / C ∈ Icc 0 1 :=
    ⟨div_nonneg (hnonneg x) hC.le, (div_le_one hC).mpr
      ((hD (mem_range_self x)).trans (le_max_right _ _))⟩
  obtain ⟨u, hu, hs, hi, hb, he⟩ := W.closedForward_exists_bounded_solution hQ hah hh
    (hφ.div_const C) (by
      have hc : HasCompactSupport (φ * fun _ => C⁻¹) := hcomp.mul_right
      simpa only [div_eq_mul_inv, Pi.mul_def] using! hc)
    hsmall
  refine ⟨C, hC, fun t x => C * u t x, continuousOn_const.mul hu, contMDiffOn_const.mul hs,
    ?_, ?_, ?_⟩
  · funext x
    change C * u a x = φ x
    rw [hi]
    change C * (φ x / C) = φ x
    field_simp
  · intro t ht x
    exact ⟨mul_nonneg hC.le (hb t ht x).1, mul_le_of_le_one_right hC.le (hb t ht x).2⟩
  · intro t ht x
    let G := localSignScaledMetric hn Q hQ t
    have hsp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t) :=
      contMDiffOn_univ.mp (hs.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
        (fun y _ => ⟨ht,mem_univ y⟩))
    have hl := laplacian_smul_at (LeviCivita G) G C
      (Eventually.of_forall (hsp.mdifferentiable (by simp)))
      ((gradientFun_contMDiffAt G (hsp.contMDiffAt (x := x))).mdifferentiableAt (by simp))
    exact ((he t ht x).const_mul C).congr_deriv hl.symm

end RicciFlow.VolumeDichotomy
