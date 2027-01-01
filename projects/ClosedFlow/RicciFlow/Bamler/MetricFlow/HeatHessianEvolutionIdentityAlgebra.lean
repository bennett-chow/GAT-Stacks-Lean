/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-!
# Index algebra for the evolution identity of `|∇²u|²`

Finite-sum identities in an orthonormal frame, used by `HeatHessianEvolutionIdentity`.

* `sum_fin_two_fun`, `sum_fin_four_fun`: sums over `Fin 2 → ι` and `Fin 4 → ι` as iterated sums.
* `hessEvolution_index_algebra`: if `ḣ_{ij} - (Δh)_{ij} = 2 R_{kijl} h_{kl} - R_{il} h_{jl} -
  R_{jl} h_{il}` and `h` is symmetric, the Ricci terms of `∂_t g⁻¹` cancel and
  `∂_t |h|² = 2 ⟨Δh, h⟩ + 4 Σ R_{kijl} h_{kl} h_{ij}`.
-/

open Finset

namespace Bamler.StdParabolic

/-- A sum over `Fin 2 → ι` as a double sum. -/
theorem sum_fin_two_fun {ι : Type*} [Fintype ι] (F : (Fin 2 → ι) → ℝ) :
    ∑ m, F m = ∑ i, ∑ j, F ![i, j] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 => ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin 1 => ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_unique]
  congr 1

/-- A sum over `Fin 4 → ι` as a fourfold sum. -/
theorem sum_fin_four_fun {ι : Type*} [Fintype ι] (F : (Fin 4 → ι) → ℝ) :
    ∑ m, F m = ∑ k, ∑ i, ∑ j, ∑ l, F ![k, i, j, l] := by
  rw [← (Fin.consEquiv (fun _ : Fin 4 => ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin 3 => ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin 2 => ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin 1 => ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_unique]
  congr 1

/-- **Index algebra of the evolution identity.** With `h` symmetric and
`ḣ_{ij} - (Δh)_{ij} = 2 R_{kijl} h_{kl} - R_{il} h_{jl} - R_{jl} h_{il}`, the inverse-metric term
`2 R_{ia} h_{ij} h_{aj} + 2 R_{jc} h_{ij} h_{ic}` cancels the Ricci terms, leaving
`2 ⟨Δh, h⟩ + 4 Σ R_{kijl} h_{kl} h_{ij}`. -/
theorem hessEvolution_index_algebra {ι : Type*} [Fintype ι]
    (h Ric Hd LapH : ι → ι → ℝ) (R : ι → ι → ι → ι → ℝ)
    (hsymm : ∀ a c, h a c = h c a)
    (hD : ∀ i j, Hd i j - LapH i j =
      2 * ∑ k, ∑ l, R k i j l * h k l - ∑ l, (Ric i l * h j l + Ric j l * h i l)) :
    2 * (∑ i, ∑ j, ∑ a, Ric i a * h i j * h a j) +
        2 * (∑ i, ∑ j, ∑ c, Ric j c * h i j * h i c) +
        ∑ i, ∑ j, Hd i j * h i j + ∑ i, ∑ j, h i j * Hd i j =
      2 * ∑ i, ∑ j, LapH i j * h i j +
        4 * ∑ k, ∑ i, ∑ j, ∑ l, R k i j l * (h k l * h i j) := by
  have hHd : ∀ i j, Hd i j = LapH i j +
      (2 * ∑ k, ∑ l, R k i j l * h k l - ∑ l, (Ric i l * h j l + Ric j l * h i l)) :=
    fun i j => by linarith [hD i j]
  have hsplit : ∑ i, ∑ j, Hd i j * h i j =
      ∑ i, ∑ j, LapH i j * h i j +
        2 * (∑ i, ∑ j, (∑ k, ∑ l, R k i j l * h k l) * h i j) -
        ((∑ i, ∑ j, ∑ a, Ric i a * h i j * h a j) +
          ∑ i, ∑ j, ∑ c, Ric j c * h i j * h i c) := by
    have h1 : ∀ i j, Hd i j * h i j = LapH i j * h i j +
        2 * ((∑ k, ∑ l, R k i j l * h k l) * h i j) -
        ((∑ a, Ric i a * h i j * h a j) + ∑ c, Ric j c * h i j * h i c) := by
      intro i j
      rw [hHd i j]
      have ha : (∑ l, (Ric i l * h j l + Ric j l * h i l)) * h i j =
          (∑ a, Ric i a * h i j * h a j) + ∑ c, Ric j c * h i j * h i c := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsymm j l]
        ring
      rw [← ha]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcomm : ∑ i, ∑ j, h i j * Hd i j = ∑ i, ∑ j, Hd i j * h i j := by
    simp_rw [mul_comm (h _ _) (Hd _ _)]
  have hP : ∑ i, ∑ j, (∑ k, ∑ l, R k i j l * h k l) * h i j =
      ∑ k, ∑ i, ∑ j, ∑ l, R k i j l * (h k l * h i j) := by
    calc ∑ i, ∑ j, (∑ k, ∑ l, R k i j l * h k l) * h i j
        = ∑ i, ∑ j, ∑ k, ∑ l, R k i j l * (h k l * h i j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = ∑ i, ∑ k, ∑ j, ∑ l, R k i j l * (h k l * h i j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, R k i j l * (h k l * h i j) := Finset.sum_comm
  rw [hcomm, hsplit, hP]
  ring

open DifferentialGeometry.Tensor0SBundle in
/-- The inverse-metric variation contraction at order two in an orthonormal frame:
`2 Σ R_{ia} A_{ij} B_{aj} + 2 Σ R_{jc} A_{ij} B_{ic}`. -/
theorem metricVariationContract_two_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ric : ι → ι → ℝ) (cA cB : (Fin 2 → ι) → ℝ) :
    metricVariationContract (identityInvMetric (Idx := ι)) ric cA cB =
      2 * (∑ i, ∑ j, ∑ a, ric i a * cA ![i, j] * cB ![a, j]) +
        2 * (∑ i, ∑ j, ∑ c, ric j c * cA ![i, j] * cB ![i, c]) := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hI : ∀ p q : ι, identityInvMetric (Idx := ι) p q = if p = q then 1 else 0 := by
    intro p q
    simp [identityInvMetric, diagonalInvMetric]
  have hcol : ∀ y z : ι, (∑ p, ∑ q, identityInvMetric (Idx := ι) y p *
      identityInvMetric (Idx := ι) z q * ric p q) = ric y z := by
    intro y z
    simp [hI, ite_mul, Finset.sum_ite_eq]
  unfold metricVariationContract
  simp_rw [sum_fin_two_fun]
  simp only [Fin.sum_univ_two, he0, he1, Finset.prod_singleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, hcol]
  simp only [hI, add_mul, Finset.sum_add_distrib, mul_add]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]

end Bamler.StdParabolic
