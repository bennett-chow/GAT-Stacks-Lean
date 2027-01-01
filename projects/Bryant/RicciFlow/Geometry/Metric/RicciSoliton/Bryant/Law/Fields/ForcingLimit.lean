/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ForcingCutoffs
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CompactForcingSolution

/-! # Limit of compact forcings on the whole manifold

A positive loss in the decay exponent turns agreement of two cutoffs on a
sublevel into a small global forcing norm. Linearity and the weak barrier
therefore make the full sequence of their solutions Cauchy almost everywhere,
with quantitative uniform control in the weaker weighted norm.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (F : MeasurableTangentFrame g) (h : PositiveSolitonChart g f)
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- `exp(f/2)`-weighted components of the compact-forcing solution. -/
def cutoffSolutionValue (Q : PowerSource f) (n : ℕ) : Lp (EuclideanSpace ℝ ι) 2 μ :=
  (compactDataSolution F h (Q.cutoff n)).1

/-- The globally defined measurable limit, with both its original decay rate and
the rate of approximation by compact forcings. -/
theorem exists_cutoff_solution_value_limit (Q : PowerSource f) {a e j B : ℝ}
    (hj : 0 < j) (hje : j < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) :
    ∃ v : M → EuclideanSpace ℝ ι, AEStronglyMeasurable v μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => cutoffSolutionValue F h Q n x) atTop (𝓝 (v x)) ∧
        ‖v x‖ ≤ Real.exp (f x / 2) * ((4 * B / e) * (a + f x) ^ (-e)) ∧
        ∀ n : ℕ, ‖v x - cutoffSolutionValue F h Q n x‖ ≤
          (4 * B / j * Real.exp (f x / 2) * (a + f x) ^ (-j)) * (a + n) ^ (j - e) := by
  let S := cutoffSolutionValue F h Q
  let K := fun x : M => 4 * B / j * Real.exp (f x / 2) * (a + f x) ^ (-j)
  let b := fun n : ℕ => (a + n) ^ (j - e)
  have hbase (x : M) : 0 < a + f x := by linarith [h.potential_nonneg x]
  have hb (n : ℕ) : 0 < b n :=
    Real.rpow_pos_of_pos (show 0 < a + (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]) _
  have hzero : Tendsto b atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hje)).comp
      (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
    simpa only [b, Function.comp_def, neg_sub] using ht
  have hdiff (n m : ℕ) (hnm : n ≤ m) : ∀ᵐ x ∂μ,
      ‖S m x - S n x‖ ≤ K x * b n := by
    let P := fun k : ℕ => Q.cutoff (k : ℝ)
    have hsrc := Q.cutoff_difference_decay hB.le hje
      (show 0 < a + (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
      hbase (show (n : ℝ) ≤ m by exact_mod_cast hnm) hQ
    have ht := compactDataSolution_decay F h (P m - P n) hj (by linarith)
      (mul_pos hB (hb n)) hsrc
    rw [map_sub] at ht
    filter_upwards [ht, Lp.coeFn_sub (S m) (S n)] with x hx hc
    change ‖(S m - S n) x‖ ≤ _ at hx
    rw [hc, Pi.sub_apply] at hx
    convert hx using 1
    dsimp only [K, b]
    ring
  have hdiff_all : ∀ᵐ x ∂μ, ∀ n m : ℕ, n ≤ m → ‖S m x - S n x‖ ≤ K x * b n := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => ?_
    by_cases hnm : n ≤ m
    · exact (hdiff n m hnm).mono fun _ hh _ => hh
    · exact .of_forall fun _ hbad => (hnm hbad).elim
  have hmax (n : ℕ) : ∀ᵐ x ∂μ, ‖S n x‖ ≤ Real.exp (f x / 2) * ((4 * B / e) * (a + f x) ^ (-e)) :=
    compactDataSolution_decay F h _ (hj.trans hje) ha hB
      (fun x => (Q.cutoff_norm_le n x).trans (hQ x))
  let v := fun x : M => limUnder atTop (fun n => S n x)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (v x)) := by
    filter_upwards [hdiff_all] with x hx
    have hcx : CauchySeq (fun n => S n x) := by
      apply cauchySeq_of_le_tendsto_0' (fun n => K x * b n)
      · intro n m hnm
        rw [dist_comm, dist_eq_norm_sub]
        exact hx n m hnm
      · simpa using hzero.const_mul (K x)
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcx
    change Tendsto _ _ (𝓝 (limUnder atTop (fun n => S n x)))
    rw [hz.limUnder_eq]
    exact hz
  refine ⟨v, aestronglyMeasurable_of_tendsto_ae _ (fun n => Lp.aestronglyMeasurable (S n)) hlim, ?_⟩
  filter_upwards [hlim, ae_all_iff.mpr hmax, hdiff_all] with x hv hbound hx
  refine ⟨hv, le_of_tendsto hv.norm (.of_forall hbound), fun n => ?_⟩
  apply le_of_tendsto ((hv.sub tendsto_const_nhds).norm)
  filter_upwards [eventually_ge_atTop n] with m hm using hx n m hm

end BryantBlueprint
