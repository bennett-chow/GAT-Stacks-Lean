/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.FirstVariation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Instances.Matrix

/-! # First variation of area over a compact parameter domain

Let `K` be a compact set of parameters (for instance a compact subset of `ℝᵐ` with Lebesgue
measure) and let `μ` be a measure that is finite on compact sets. At each parameter `x ∈ K` let
`D x` be the `n × m` Jacobian matrix of a patch `F : ℝᵐ → ℝⁿ` and `E x` the Jacobian of a
variation field `V`. The varied patch `F + tV` has Jacobian `D x + t E x`, Gram matrix
`G_t(x) = (D x + t E x)ᵀ (D x + t E x)`, and area
`A(t) = ∫_K √det G_t(x) dμ(x)`.

The main result `hasDerivAt_integral_sqrt_det_gram_add_smul` is the first variation formula
`A'(0) = ∫_K √det G_0(x) · tr (G_0(x)⁻¹ D(x)ᵀ E(x)) dμ(x)`,
assuming that `D` and `E` are continuous on `K` and that `F` is an immersion on `K`, that is,
`det (D(x)ᵀ D(x)) > 0` for every `x ∈ K`. The integrand is the area element times the
tangential divergence `div_Σ V = ∑ G^{ij} ⟨∂_i F, ∂_j V⟩`.
This is the first variation formula of the Differential Geometry Stacks Project
(ricciflow.org, minimal submanifolds, sections "mean curvature", "trace", "variation"),
in matrix form; the source states it for compactly supported variations.

The proof differentiates under the integral sign
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). The pointwise derivative is
`RicciFlow.MeasureTheory.FirstVariation.hasDerivAt_sqrt_det_gram_add_smul`, applied at every
`t` near `0` after a shift. Compactness of `K` supplies the two uniform facts the dominated
convergence theorem needs:
* there is `δ > 0` with `det G_t(x) > 0` for all `|t| ≤ δ` and `x ∈ K` (tube lemma);
* the `t`-derivative is continuous on the compact set `[-δ, δ] × K`, hence bounded there.

Not done here: the identification `tr (G⁻¹ Dᵀ E) = -⟨V, H⟩` for a normal variation `V`, with
`H` the (unnormalized) mean curvature vector, and the localization of the variation to a
compact subset of an open domain.
-/

open MeasureTheory Filter Topology Metric Set

namespace RicciFlow.MeasureTheory.FirstVariationIntegral

open RicciFlow.MeasureTheory.FirstVariation

/-- The first variation integrand `√det (AᵀA) · tr ((AᵀA)⁻¹ AᵀB)`, viewed as a function of the
pair of matrices `(A, B)`, is continuous at every pair whose Gram matrix `AᵀA` is invertible.
The hypothesis `det (AᵀA) ≠ 0` is what makes the matrix inverse continuous there. -/
theorem continuousAt_sqrt_det_gram_mul_trace {m n : ℕ}
    (p : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ)
    (hp : (p.1.transpose * p.1).det ≠ 0) :
    ContinuousAt (fun q : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ =>
      Real.sqrt (q.1.transpose * q.1).det *
        ((q.1.transpose * q.1)⁻¹ * (q.1.transpose * q.2)).trace) p := by
  have hG : Continuous fun q : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ =>
      q.1.transpose * q.1 :=
    continuous_fst.matrix_transpose.matrix_mul continuous_fst
  have hB : Continuous fun q : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ =>
      q.1.transpose * q.2 :=
    continuous_fst.matrix_transpose.matrix_mul continuous_snd
  have hinv : ContinuousAt (fun q : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ =>
      (q.1.transpose * q.1)⁻¹) p := by
    refine ContinuousAt.comp (g := Inv.inv) ?_ hG.continuousAt
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hp
  have htr : Continuous fun r : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ =>
      (r.1 * r.2).trace :=
    (continuous_fst.matrix_mul continuous_snd).matrix_trace
  have hsq : Continuous fun q : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ =>
      Real.sqrt (q.1.transpose * q.1).det :=
    Real.continuous_sqrt.comp hG.matrix_det
  have hpair : ContinuousAt (fun q : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ =>
      ((q.1.transpose * q.1)⁻¹, q.1.transpose * q.2)) p := hinv.prodMk hB.continuousAt
  have hT := htr.continuousAt.comp hpair
  exact hsq.continuousAt.mul hT

/-- Pointwise first variation of the area element at an arbitrary time `t`: if the Gram matrix
`G_t = (D + tE)ᵀ (D + tE)` is invertible, then `s ↦ √det G_s` has derivative
`√det G_t · tr (G_t⁻¹ (D + tE)ᵀ E)` at `s = t`. This is
`hasDerivAt_sqrt_det_gram_add_smul` applied to `D + tE` and shifted from `0` to `t`. -/
theorem hasDerivAt_sqrt_det_gram_add_smul_at {m n : ℕ} (D E : Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (ht : ((D + t • E).transpose * (D + t • E)).det ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.sqrt ((D + s • E).transpose * (D + s • E)).det)
      (Real.sqrt ((D + t • E).transpose * (D + t • E)).det *
        (((D + t • E).transpose * (D + t • E))⁻¹ * ((D + t • E).transpose * E)).trace) t := by
  have h0 := hasDerivAt_sqrt_det_gram_add_smul (D + t • E) E ht
  have h1 := HasDerivAt.comp_sub_const t t (by rwa [sub_self])
    (f := fun s : ℝ => Real.sqrt ((D + t • E + s • E).transpose * (D + t • E + s • E)).det)
  have heq : ∀ s : ℝ, D + t • E + (s - t) • E = D + s • E := fun s => by
    rw [sub_smul]; abel
  simpa only [heq] using h1

/-- **First variation of area over a compact domain.** Let `μ` be a measure on `X` that is
finite on compact sets, `K ⊆ X` compact, and `D, E : X → Matrix (Fin n) (Fin m) ℝ` continuous
on `K` (the Jacobians of a patch and of a variation field). If the patch is an immersion on `K`,
`det (D(x)ᵀ D(x)) > 0` for `x ∈ K`, then the area `A(t) = ∫_K √det ((D + tE)ᵀ (D + tE)) dμ`
has derivative at `t = 0`
`A'(0) = ∫_K √det (DᵀD) · tr ((DᵀD)⁻¹ DᵀE) dμ`.
Compactness of `K` and continuity of `D, E` give `δ > 0` with the varied Gram determinant
positive for `|t| ≤ δ` on `K`, and a uniform bound on the `t`-derivative there; finiteness of
`μ K` makes that constant bound integrable. Positivity of the Gram determinant is needed: for
`D = 0`, `E` a unit column, the area is `|t| μ(K)`, which is not differentiable at `0`. -/
theorem hasDerivAt_integral_sqrt_det_gram_add_smul {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {m n : ℕ} (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    {D E : X → Matrix (Fin n) (Fin m) ℝ} (hD : ContinuousOn D K) (hE : ContinuousOn E K)
    (hpos : ∀ x ∈ K, 0 < ((D x).transpose * D x).det) :
    HasDerivAt
      (fun t : ℝ => ∫ x in K, Real.sqrt ((D x + t • E x).transpose * (D x + t • E x)).det ∂μ)
      (∫ x in K, Real.sqrt ((D x).transpose * D x).det *
        (((D x).transpose * D x)⁻¹ * ((D x).transpose * E x)).trace ∂μ) 0 := by
  have hKm : MeasurableSet K := hK.measurableSet
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- The varied Jacobian on `ℝ × K`, a continuous function on the subtype.
  have hD' : Continuous fun k : K => D k := hD.domRestrict
  have hE' : Continuous fun k : K => E k := hE.domRestrict
  have hA : Continuous fun p : ℝ × K => D p.2 + p.1 • E p.2 :=
    (hD'.comp continuous_snd).add (continuous_fst.smul (hE'.comp continuous_snd))
  -- Step 1: the varied Gram determinant stays positive on `[-δ, δ] × K`.
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ t ∈ closedBall (0 : ℝ) δ, ∀ x ∈ K,
      0 < ((D x + t • E x).transpose * (D x + t • E x)).det := by
    have hg : Continuous fun p : ℝ × K =>
        ((D p.2 + p.1 • E p.2).transpose * (D p.2 + p.1 • E p.2)).det :=
      (hA.matrix_transpose.matrix_mul hA).matrix_det
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k ∈ (univ : Set K),
        0 < ((D k + t • E k).transpose * (D k + t • E k)).det := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_
      have h0 : 0 < ((D k + (0 : ℝ) • E k).transpose * (D k + (0 : ℝ) • E k)).det := by
        simpa only [zero_smul, add_zero] using hpos k k.2
      exact (hg.tendsto ((0 : ℝ), k)).eventually (lt_mem_nhds h0)
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.mp hev
    refine ⟨ε / 2, by positivity, fun t ht x hx => ?_⟩
    exact hεb t (closedBall_subset_ball (by linarith) ht) ⟨x, hx⟩ (mem_univ _)
  -- Step 2: the `t`-derivative is bounded on `[-δ, δ] × K`.
  obtain ⟨C, hC⟩ : ∃ C, ∀ t ∈ closedBall (0 : ℝ) δ, ∀ x ∈ K,
      ‖Real.sqrt ((D x + t • E x).transpose * (D x + t • E x)).det *
        (((D x + t • E x).transpose * (D x + t • E x))⁻¹ *
          ((D x + t • E x).transpose * E x)).trace‖ ≤ C := by
    have hcont : ContinuousOn (fun p : ℝ × K =>
        Real.sqrt ((D p.2 + p.1 • E p.2).transpose * (D p.2 + p.1 • E p.2)).det *
          (((D p.2 + p.1 • E p.2).transpose * (D p.2 + p.1 • E p.2))⁻¹ *
            ((D p.2 + p.1 • E p.2).transpose * E p.2)).trace)
        (closedBall (0 : ℝ) δ ×ˢ univ) := by
      have hpair : Continuous fun p : ℝ × K => (D p.2 + p.1 • E p.2, E p.2) :=
        hA.prodMk (hE'.comp continuous_snd)
      intro p hp
      exact (ContinuousAt.comp (x := p) (continuousAt_sqrt_det_gram_mul_trace _
        (hδK p.1 hp.1 p.2 p.2.2).ne') hpair.continuousAt).continuousWithinAt
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall (0 : ℝ) δ).prod isCompact_univ).exists_bound_of_continuousOn hcont
    exact ⟨C, fun t ht x hx => hC (t, ⟨x, hx⟩) ⟨ht, mem_univ _⟩⟩
  -- Continuity of the integrand and of the derivative at `t = 0` on `K`.
  have hFcont : ∀ t : ℝ, ContinuousOn
      (fun x => Real.sqrt ((D x + t • E x).transpose * (D x + t • E x)).det) K := fun t => by
    have hAt : ContinuousOn (fun x => D x + t • E x) K := hD.add (hE.const_smul t)
    exact (Real.continuous_sqrt.comp
      (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det).comp_continuousOn hAt
  have hF'cont : ContinuousOn (fun x => Real.sqrt ((D x + (0 : ℝ) • E x).transpose *
      (D x + (0 : ℝ) • E x)).det * (((D x + (0 : ℝ) • E x).transpose *
        (D x + (0 : ℝ) • E x))⁻¹ * ((D x + (0 : ℝ) • E x).transpose * E x)).trace) K := by
    have hA0 : ContinuousOn (fun x => D x + (0 : ℝ) • E x) K := hD.add (hE.const_smul (0 : ℝ))
    intro x hx
    exact ContinuousAt.comp_continuousWithinAt (x := x) (continuousAt_sqrt_det_gram_mul_trace
      (D x + (0 : ℝ) • E x, E x) (hδK 0 (mem_closedBall_self hδ.le) x hx).ne')
      ((hA0 x hx).prodMk (hE x hx))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict K)
    (x₀ := (0 : ℝ)) (bound := fun _ => C) (ball_mem_nhds (0 : ℝ) hδ)
    (F := fun t x => Real.sqrt ((D x + t • E x).transpose * (D x + t • E x)).det)
    (F' := fun t x => Real.sqrt ((D x + t • E x).transpose * (D x + t • E x)).det *
        (((D x + t • E x).transpose * (D x + t • E x))⁻¹ * ((D x + t • E x).transpose * E x)).trace)
    (Eventually.of_forall fun t => (hFcont t).aestronglyMeasurable hKm)
    ((hFcont 0).integrableOn_compact hK) (hF'cont.aestronglyMeasurable hKm)
    ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx t ht =>
      hC t (ball_subset_closedBall ht) x hx))
    (integrableOn_const hK.measure_ne_top)
    ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx t ht =>
      hasDerivAt_sqrt_det_gram_add_smul_at (D x) (E x) t
        (hδK t (ball_subset_closedBall ht) x hx).ne'))
  simpa only [zero_smul, add_zero] using key.2

end RicciFlow.MeasureTheory.FirstVariationIntegral
