/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.SplittingGramBound
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.TriangularNormalization
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Target rank of sufficiently accurate splitting maps

The integrated Gram errors of the first `n + 1` columns force them to be
independent at a common point when the tolerance is sufficiently small in
terms of `n`. This rules out more than `n` splitting directions.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a splitting ball of positive target rank, at least one point has total
squared Gram error below the number of entries times the tolerance squared. -/
theorem IsComponentSplittingOnBall.exists_gram_error_sq_sum_lt
    {g : SmoothRiemannianMetric I M} {k : ℕ} (hk : 0 < k)
    {u : Fin k → M → ℝ} {o : M} {r ε : ℝ} (h : IsComponentSplittingOnBall g u o r ε) :
    ∃ x ∈ riemannianBallOf g o r, (∑ p : Fin k × Fin k,
      (g.inner x (gradFun g (u p.1) x) (gradFun g (u p.2) x) -
        if p.1 = p.2 then 1 else 0) ^ 2) < ((k : ℝ) * ε) ^ 2 := by
  let U := riemannianBallOf g o r
  let μ := riemannianVolumeMeasure I M g
  let F := fun (p : Fin k × Fin k) (x : M) =>
    (g.inner x (gradFun g (u p.1) x) (gradFun g (u p.2) x) - if p.1 = p.2 then 1 else 0) ^ 2
  have he (p : Fin k × Fin k) := h.integral_gram_error_sq_lt p.1 p.2
  have hi (p : Fin k × Fin k) : IntegrableOn (F p) U μ := (he p).1
  have hb (p : Fin k × Fin k) : (∫ x in U, F p x ∂μ) < ε ^ 2 * μ.real U := (he p).2
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hb p)
  have hmass : (∑ _p : Fin k × Fin k, ε ^ 2 * μ.real U) = μ.real U * ((k : ℝ) * ε) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hmass] at hsum
  change ∃ x ∈ U, (∑ p, F p x) < ((k : ℝ) * ε) ^ 2
  by_contra! hbad
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hc : IntegrableOn (fun _ : M => ((k : ℝ) * ε) ^ 2) U μ :=
    integrableOn_const h.mass_ne_top
  have hF : IntegrableOn (fun x => ∑ p, F p x) U μ :=
    integrable_finsetSum _ (fun p _ => hi p)
  have hh := integral_mono_ae hc hF ((ae_restrict_mem hU.measurableSet).mono hbad)
  rw [setIntegral_const, smul_eq_mul, integral_finsetSum _ (fun p _ => hi p)] at hh
  exact (not_lt_of_ge hh) hsum

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Sufficiently small component splitting forces the target rank to be at most
the dimension of the manifold. The tolerance threshold depends only on that dimension. -/
theorem IsComponentSplittingOnBall.rank_le_finrank
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r ε : ℝ}
    (h : IsComponentSplittingOnBall g u o r ε)
    (hsmall : ((Module.finrank ℝ E : ℝ) + 1) ^ 2 * ε < 1) : k ≤ Module.finrank ℝ E := by
  by_contra! hk
  let m := Module.finrank ℝ E + 1
  let e : Fin m ↪ Fin k := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  let v := u ∘ e
  have hv : IsComponentSplittingOnBall g v o r ε := h.reindex e
  obtain ⟨x, _, hx⟩ := hv.exists_gram_error_sq_sum_lt (Nat.succ_pos _)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let X := fun i => gradFun g (v i) x
  have hclose (i j : Fin m) :
      |(Matrix.gram ℝ X) i j - if i = j then 1 else 0| ≤ (m : ℝ) * ε := by
    let q := fun (p : Fin m × Fin m) =>
      (g.inner x (X p.1) (X p.2) - if p.1 = p.2 then 1 else 0) ^ 2
    have hq (p) : 0 ≤ q p := sq_nonneg _
    have hterm : q (i, j) ≤ ∑ p, q p :=
      Finset.single_le_sum (fun p _ => hq p) (Finset.mem_univ (i, j))
    have hs := hterm.trans_lt hx
    change |g.inner x (X i) (X j) - if i = j then 1 else 0| ≤ _
    change (g.inner x (X i) (X j) - if i = j then 1 else 0) ^ 2 < _ at hs
    have hmε : 0 ≤ (m : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) h.tolerance_pos.le
    exact abs_le.mpr (abs_le_of_sq_le_sq' hs.le hmε)
  have hnum : (m : ℝ) * ((m : ℝ) * ε) < 1 := by
    simpa only [m, Nat.cast_add, Nat.cast_one, sq, mul_assoc] using hsmall
  have hind := Matrix.linearIndependent_of_det_gram_ne_zero
    (Matrix.det_ne_zero_of_entrywise_close hnum hclose)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  change Module.finrank ℝ E + 1 ≤ Module.finrank ℝ E at hcard
  omega

end DifferentialGeometry
