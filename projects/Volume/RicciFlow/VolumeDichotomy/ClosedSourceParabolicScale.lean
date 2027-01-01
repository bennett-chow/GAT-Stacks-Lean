/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalSmoothBlowup

/-! # Parabolic rescaling of the original closed comparison rows -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

section Convergence

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fixed linear changes of coordinates preserve convergence of all ambient derivatives
on compact subsets of an arbitrary set, including at the ends of a closed time slab. -/
theorem mapCInfConvergence_linear_equivs {S T : Set X} {u : ℕ → X → F} {v : X → F}
    (L : X ≃L[ℝ] X) (Z : F ≃L[ℝ] F) (maps : MapsTo L T S)
    (cv : MapCInfConvergenceOnCompacts S u v) :
    MapCInfConvergenceOnCompacts T (fun n x => Z (u n (L x))) (fun x => Z (v (L x))) := by
  intro K hK subK p ε hε
  let A := max 1 ‖L.toContinuousLinearMap‖
  let B := max 1 ‖Z.toContinuousLinearMap‖
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have positive : 0 < B * A ^ p := mul_pos hB (pow_pos (zero_lt_one.trans_le hA) _)
  obtain ⟨n,hn⟩ := cv (L '' K) (hK.image L.continuous)
    (by rintro _ ⟨x,hx,rfl⟩; exact maps (subK hx)) p _ (div_pos hε positive)
  refine ⟨n,?_⟩
  intro m hm r hr x hx
  let d := fun y => u m y - v y
  let D := iteratedFDeriv ℝ r d (L x)
  have right : iteratedFDeriv ℝ r (d ∘ L) x =
      D.compContinuousLinearMap (fun _ => L.toContinuousLinearMap) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ, D] using
      L.iteratedFDerivWithin_comp_right d uniqueDiffOn_univ (mem_univ (L x)) r
  have same : (fun y => Z (u m (L y)) - Z (v (L y))) = Z ∘ (d ∘ L) := by
    funext y
    exact (Z.map_sub _ _).symm
  unfold mapDerivNorm
  rw [same, Z.iteratedFDeriv_comp_left, right]
  have prodBound := D.norm_compContinuousLinearMap_le (fun _ => L.toContinuousLinearMap)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at prodBound
  have hp : ‖L.toContinuousLinearMap‖ ^ r ≤ A ^ p :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ hA hr)
  have hd : ‖D‖ ≤ ε / (B * A ^ p) := hn m hm r hr _ (mem_image_of_mem L hx)
  calc
    _ ≤ ‖Z.toContinuousLinearMap‖ *
        ‖D.compContinuousLinearMap (fun _ => L.toContinuousLinearMap)‖ :=
      Z.toContinuousLinearMap.norm_compContinuousMultilinearMap_le _
    _ ≤ B * (‖D‖ * A ^ p) := mul_le_mul (le_max_right _ _)
      (prodBound.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) (norm_nonneg _) hB.le
    _ = ‖D‖ * (B * A ^ p) := by ring
    _ ≤ ε := (le_div_iff₀ positive).mp hd

end Convergence

section ClosedRows

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N]

/-- Multiply the blow-up scales while keeping the original flow, poles, and physical times. -/
def ClosedBlowupSource.multiplyScales (B : ClosedBlowupSource (E := E) (N := N))
    (c : ℝ) (hc : 0 < c) : ClosedBlowupSource (E := E) (N := N) :=
  { B with
    scale := fun n => c * B.scale n
    scale_pos := fun n => mul_pos hc (B.scale_pos n)
    scale_limit := B.scale_limit.const_mul_atTop hc }

/-- On the very same spatial maps, the rescaled Gram coefficients are the original
coefficients at the divided time, multiplied by the metric scale. -/
theorem ClosedBlowupSource.comparisonGram_multiplyScales
    (B : ClosedBlowupSource (E := E) (N := N)) (c : ℝ) (hc : 0 < c)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N (∞ : WithTop ℕ∞))
    (n : ℕ) (p : M) (i j : Fin (Module.finrank ℝ E)) (w : ℝ × E) :
    (B.multiplyScales c hc).comparisonGram Φ n p i j w =
      c * B.comparisonGram Φ n p i j (w.1 / c, w.2) := by
  simp only [ClosedBlowupSource.comparisonGram, ClosedBlowupSource.multiplyScales,
    scaleMetric_inner, div_div, mul_assoc]

end ClosedRows

end RicciFlow.VolumeDichotomy
