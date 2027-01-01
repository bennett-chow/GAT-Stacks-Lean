/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CompactCap
import RicciFlow.Analysis.Elliptic.CurveTest
import RicciFlow.Analysis.Elliptic.StrictMeans

/-! # The two product cases for nonlinear disk tests -/

open MeasureTheory Set Function AddCircle
open scoped Topology

namespace Real

variable {Y X I E : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each sufficiently local test on the regular product either lifts
to a holomorphic disk in a joint chart or lies where the cap is constant. The second case
may straddle both ends of the fundamental interval. -/
def HasCapCurves {R : ℝ} {J : Type*}
    (D : J → LeviMean (Y × AddCircle (2 * R) × AddCircle (2 * R)))
    (A : E →L[ℝ] E) (b : I → E → E → ℝ) (U : I → Set E) (ι : I → E → Y)
    (S : Set (Y × AddCircle (2 * R) × AddCircle (2 * R))) (C t : ℝ) : Prop :=
  ∀ y ∈ S, ∃ N ∈ 𝓝 y, ∀ j, (D j).carrier ⊆ N →
    (∃ i, (D j).IsCurveTest A (b i) (U i) R
      (fun p => (ι i p.1, squareQuotient (2 * R) p.2)) (fun p => 2 * C * p.2.1 ^ 2) univ) ∨
    (0 ≤ (D j).background ∧ ∀ p ∈ (D j).carrier, ∃ r q : ℝ, t ≤ |r| ∧ |r| ≤ R ∧
      p.2 = squareQuotient (2 * R) (r, q))

variable [BorelSpace Y] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E} {R L C K t : ℝ}
  {A : E →L[ℝ] E} {b : I → E → E → ℝ} {ι : I → E → X} {e : X → Y}
  {v : X → ℝ → ℝ} {f : Y → ℝ → ℝ} {J : Type*}
  {V : X → AddCircle (2 * R) × AddCircle (2 * R) → ℝ}
  {D : J → LeviMean (Y × AddCircle (2 * R) × AddCircle (2 * R))}
  {S : Set (Y × AddCircle (2 * R) × AddCircle (2 * R))}

/-- Extend the torus cap and prove its weak mean conditions from the
joint current. The quadratic term matching the flat correction is
already included in the tested potential on the lifted chart. -/
theorem HasCapCurves.extend (disks : HasCapCurves D A b U (fun i => e ∘ ι i) S C t)
    (sq : ∀ v, A (A v) = -v) (ho : ∀ i, IsOpen (U i))
    (hi : ∀ i, Continuous (e ∘ ι i)) (dense : DenseRange e)
    (cf : ∀ r, Continuous (fun y => f y r)) (ext : ∀ x r, f (e x) r = v x r)
    (hr : 0 < R) (hl : 0 ≤ L) (hc : 0 < C) (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|)
    (ht : t < R) (collar : ∀ x r, t ≤ |r| → |r| ≤ R → stripCap v C K x r = -K)
    (same : ∀ x r, |r| ≤ R → ∀ q, V x (squareQuotient (2 * R) (r, q)) = stripCap v C K x r)
    (current : ∀ i, HasPositiveJointCurrent μ (U i) R A (b i)
      (fun x r => stripCap v C K (ι i x) r + 2 * C * r ^ 2)) :
    ∃ g : Y × AddCircle (2 * R) × AddCircle (2 * R) → ℝ, Continuous g ∧
      (∀ x z, g (e x, z) = V x z) ∧ ∀ y ∈ S, HasMeanBoundAt D 0 y g := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  obtain ⟨g, cg, rep, seam⟩ := exists_compact_cap dense cf ext hr hl hc lip ht collar same
  have quotient : Continuous (squareQuotient (2 * R)) :=
    ((AddCircle.continuous_mk' _).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' _).comp continuous_snd)
  refine ⟨g, cg, rep, fun y hy => ?_⟩
  obtain ⟨N, hn, cover⟩ := disks y hy
  refine ⟨N, hn, cg.continuousOn, fun j hj => ?_⟩
  rcases cover j hj with ⟨i, disk⟩ | ⟨pos, sub⟩
  · refine disk.passes sq (ho i) (((hi i).comp continuous_fst).prodMk
      (quotient.comp continuous_snd)) (by fun_prop) cg (current i) ?_
    rintro ⟨x, r, q⟩ _ hp
    have bound : |r| ≤ R := abs_le.mpr ⟨hp.2.1.1.le, hp.2.1.2.le⟩
    simp only [comp_apply, rep, same _ _ bound]
  · refine LeviMean.tests_of_constant (k := -K) ?_ pos
    rintro ⟨x, z⟩ hz
    obtain ⟨r, q, lo, hi', h⟩ := sub _ hz
    change z = _ at h
    rw [h]
    exact seam x r lo hi' q

end Real
