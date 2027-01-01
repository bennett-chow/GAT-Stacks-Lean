/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.LocalProductDistance
import RicciFlow.CheegerNaber2015.AlmostSplitting.PointedUltralimit
import Mathlib.Data.Nat.Find

/-! # Local scalar product geometry in the pointed metric ultralimit -/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Metric

/-- Choose a single vanishing tolerance from separate eventual estimates
at every fixed positive tolerance. -/
theorem exists_tendsto_zero_tolerance {L : Filter ℕ} (hL : L ≤ atTop)
    (P : ℕ → ℝ → Prop) (hP : ∀ ε > 0, ∀ᶠ i in L, P i ε) :
    ∃ η : ℕ → ℝ, (∀ i, 0 < η i) ∧ Tendsto η L (𝓝 0) ∧ ∀ᶠ i in L, P i (η i) := by
  classical
  let e (m : ℕ) := 1 / ((m : ℝ) + 1)
  have he (m : ℕ) : 0 < e m := by dsimp [e]; positivity
  let j (i : ℕ) := Nat.findGreatest (fun m => P i (e m)) i
  have hj : Tendsto j L atTop := by
    apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [hL (eventually_ge_atTop m), hP (e m) (he m)] with i hi hiP
    exact Nat.le_findGreatest (P := fun m => P i (e m)) hi hiP
  refine ⟨fun i => e (j i), fun _ => he _, tendsto_one_div_add_atTop_nhds_zero_nat.comp hj, ?_⟩
  filter_upwards [hP (e 0) (he 0)] with i hi
  exact Nat.findGreatest_spec (P := fun m => P i (e m)) (Nat.zero_le i) hi

/-- A map into the original spaces representing the transverse factor
on one ball. Only its pairwise distances on that ball enter the property. -/
def HasScalarProductApproximation {X : Type*} [PseudoMetricSpace X]
    (v : X → ℝ) (w : X) (T η : ℝ) : Prop :=
  ∃ π : X → X, ∀ x ∈ ball w T, ∀ y ∈ ball w T,
    |dist x y - Real.sqrt ((v x - v y) ^ 2 + dist (π x) (π y) ^ 2)| ≤ η

/-- A uniform local product approximation at every positive accuracy gives
the exact local metric identities in the limit. Variable transverse maps
take values in a separate pointed ultralimit at each center. -/
theorem isScalarProductCoordinateOn_ultralimit_ball
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) {o : ∀ i, X i} (w : PointedUltralimit U o)
    (f : ∀ i, X i → ℝ) (v : PointedUltralimit U o → ℝ)
    (hv : ∀ x, Tendsto (fun i => f i (x.point i)) U (𝓝 (v x))) {T : ℝ} (hT : 0 < T)
    (hloc : ∀ ε > 0, ∀ᶠ i in (U : Filter ℕ),
      HasScalarProductApproximation (f i) (w.point i) T ε) :
    IsScalarProductCoordinateOn v (ball w T) := by
  classical
  obtain ⟨η, _, hη, hctx⟩ := exists_tendsto_zero_tolerance hU _ hloc
  let π (i : ℕ) : X i → X i :=
    if h : HasScalarProductApproximation (f i) (w.point i) T (η i) then h.choose
    else fun _ => w.point i
  have hπ : ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ ball (w.point i) T, ∀ y ∈ ball (w.point i) T,
      |dist x y - Real.sqrt ((f i x - f i y) ^ 2 + dist (π i x) (π i y) ^ 2)| ≤ η i :=
    hctx.mono fun i hi => by simpa only [π, dite_eq_left hi] using hi.choose_spec
  have hmem (x : ball w T) : ∀ᶠ i in (U : Filter ℕ), x.val.point i ∈ ball (w.point i) T :=
    (PointedUltralimit.tendsto_dist x.val w).eventually_lt_const x.property
  let b (i : ℕ) := π i (w.point i)
  have hb (x : ball w T) : ∃ C, ∀ᶠ i in (U : Filter ℕ), dist (π i (x.val.point i)) (b i) ≤ C := by
    refine ⟨T + 1, ?_⟩
    filter_upwards [hπ,hmem x,hη.eventually_lt_const zero_lt_one] with i hPi hxi hηi
    have hest := (abs_le.mp (hPi _ hxi _ (mem_ball_self hT))).1
    have htrans : dist (π i (x.val.point i)) (b i) ≤
        Real.sqrt ((f i (x.val.point i) - f i (w.point i)) ^ 2 +
          dist (π i (x.val.point i)) (b i) ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [sq_nonneg (f i (x.val.point i) - f i (w.point i))]
    change dist (x.val.point i) (w.point i) < T at hxi
    dsimp [b] at htrans ⊢
    linarith
  let pr (x : ball w T) : PointedUltralimit U b := ⟨fun i => π i (x.val.point i), hb x⟩
  apply isScalarProductCoordinateOn_of_dist_sq pr
  intro x y
  let q := (v x.val - v y.val) ^ 2 + dist (pr x) (pr y) ^ 2
  have hQ := (((hv x.val).sub (hv y.val)).pow 2).add ((PointedUltralimit.tendsto_dist (pr x)
    (pr y)).pow 2)
  have hlim := ((PointedUltralimit.tendsto_dist x.val y.val).sub hQ.sqrt).abs
  have hineq : |dist x.val y.val - Real.sqrt q| ≤ 0 := by
    apply le_of_tendsto_of_tendsto hlim hη
    filter_upwards [hπ, hmem x, hmem y] with i hPi hx hy
    exact hPi _ hx _ hy
  have he := sub_eq_zero.mp (abs_nonpos_iff.mp hineq)
  rw [he]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Metric
