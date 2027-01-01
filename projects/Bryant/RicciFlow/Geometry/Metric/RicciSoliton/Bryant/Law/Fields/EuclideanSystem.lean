/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.HigherOrder
import DifferentialGeometry.Analysis.Elliptic.Coefficients.Extension
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Iterated
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Local
import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.WeakPartial

/-! # Interior regularity for a coupled system with scalar elliptic principal symbol

In an orthonormal bundle frame the connection equation has a common scalar
principal matrix. Every first-order coupling can therefore move to the right
hand side. On nested relatively compact sets the scalar two-derivative gain
recovers one full derivative of the entire coupled system at each step.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.EuclideanIteratedEmbedding
open DeGiorgi

namespace BryantBlueprint

variable {d : ℕ} [NeZero d] {J : Type*} [Fintype J]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem smooth_local_memWkp {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hK : IsCompact (closure V)) (hsub : closure V ⊆ Ω) {q : E → ℝ} (hq : ContDiffOn ℝ ∞ q Ω)
    (k : ℕ) : MemWkp k 2 q V := by
  obtain ⟨χ, hχ, hχc, hχone, hχs, -⟩ := exists_bump_compact hK hΩ hsub
  have hh : ContDiff ℝ ∞ (fun x => χ x * q x) :=
    contDiff_cutoff_smul hΩ hχ hχs hq
  have hs : HasCompactSupport (fun x => χ x * q x) := hχc.mul_right
  have hS := MemWkp_of_smooth_compactSupport isOpen_univ hh hs (subset_univ _) (by norm_num :
    (1 : ℝ≥0∞) ≤ 2) k
  have heq : (fun x => χ x * q x) =ᵐ[volume.restrict V] q := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    rw [show χ x = 1 from hχone.self_of_nhdsSet (subset_closure hx), one_mul]
  exact (MemWkp_congr_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2) hV heq).mp
    (hS.mono_set (by norm_num) hV (subset_univ _))

/-- With arbitrary finite-dimensional couplings of order at most one and
smooth forcing, a weak solution has a smooth representative on each relatively
compact open subset of the chart. -/
theorem coupled_system_smooth_representative {Ω V : Set E} (hΩ : IsOpen Ω)
    (hV : IsOpen V) (hK : IsCompact (closure V)) (hsub : closure V ⊆ Ω)
    (A : EllipticCoeff d Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A.a x i j) Ω)
    (hpos : ∀ x ∈ Ω, (A.a x).PosDef)
    {u : J → E → ℝ} (hu : ∀ t, MemW1pWitness 2 (u t) Ω)
    (q : J → E → ℝ) (C : J → J → E → ℝ) (B : J → J → Fin d → E → ℝ)
    (hq : ∀ t, ContDiffOn ℝ ∞ (q t) Ω) (hC : ∀ t s, ContDiffOn ℝ ∞ (C t s) Ω)
    (hB : ∀ t s i, ContDiffOn ℝ ∞ (B t s i) Ω)
    (hweak : ∀ t φ, MemH01 φ Ω → ∀ hφ : MemW1pWitness 2 φ Ω,
      bilinFormOfCoeff A (hu t) hφ = ∫ x in Ω, (q t x +
        ∑ s, (C t s x * u s x + ∑ i, B t s i x * (hu s).weakGrad x i)) * φ x) :
    ∃ w : J → E → ℝ, ∀ t, ContDiffOn ℝ ∞ (w t) V ∧ u t =ᵐ[volume.restrict V] w t := by
  classical
  let S := fun t x => q t x + ∑ s, (C t s x * u s x + ∑ i, B t s i x * (hu s).weakGrad x i)
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hreg (k : ℕ) : ∀ {U : Set E}, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      ∀ t, MemWkp (k+1) 2 (u t) U := by
    induction k with
    | zero =>
      intro U hU hUc hUΩ t
      have hw := ((hu t).restrict hU (subset_closure.trans hUΩ)).memW1p
      exact ⟨hw, fun i => chosenWeakPartialOrZero_memLp_of_mem hw i⟩
    | succ k ih =>
      intro U hU hUc hUΩ t
      obtain ⟨W, hW, hUW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hUc hΩ hUΩ
      have hWsub : W ⊆ Ω := subset_closure.trans hWΩ
      have hterm (s : J) : MemWkp k 2 (fun x => C t s x * u s x +
          ∑ i, B t s i x * (hu s).weakGrad x i) W := by
        have huu := ih hW hWc hWΩ s
        apply MemWkp.add hp hW
          (huu.le_succ.mul_contDiffOn hp hW hΩ hWc hWΩ (hC t s))
        apply MemWkp.finset_sum hp hW
        intro i _
        let ws := (hu s).restrict hW hWsub
        have hdu := huu.mem_of_hasWeakPartialDeriv hp hW
          ((ws.weakGrad_component_memLp i).locallyIntegrable hp) (ws.isWeakGrad i)
        exact hdu.mul_contDiffOn hp hW hΩ hWc hWΩ (hB t s i)
      have hS : MemWkp k 2 (S t) W := MemWkp.add hp hW
        (smooth_local_memWkp hΩ hW hWc hWΩ (hq t) k)
        (MemWkp.finset_sum hp hW _ _ fun s _ => hterm s)
      obtain ⟨P, hP, _, -⟩ := exists_smoothEllipticBilinearForm_extension hΩ hWc hWΩ A.a hA hpos
      apply memWkp_add_two_of_bilinFormOfCoeff_eq_integral k (A := A.restrict hWsub)
        hW hU hUc hUW ((hu t).restrict hW hWsub) hS (by
          intro φ hφ hv
          exact bilinFormOfCoeff_restrict_eq_integral hΩ hW hWsub (hu t) (hweak t) hφ hv)
        P (one_ne_zero : (1 : ℝ) ≠ 0)
      intro x hx i j
      rw [EllipticCoeff.restrict_a, hP x (subset_closure hx), one_mul]
  choose w hw using fun t => exists_contDiffOn_ae_eq_of_forall_memWkp_two hV
    (fun k => (hreg k hV hK hsub t).le_succ)
  exact ⟨w, hw⟩

end BryantBlueprint
