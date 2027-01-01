/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Interpolation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.JetGrowth

/-! # Exterior exponential estimates in the actual potential and end chart -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A real-tail estimate and its height-based form give identical bounds. -/
theorem expSmall_iff_tailExp {u : ℝ → ℝ} : ExpSmall u ↔ TailExp id u := by
  constructor
  · rintro ⟨C, hC, b, hb, he⟩
    obtain ⟨S, hS⟩ := eventually_atTop.mp he
    exact ⟨C, hC, b, hb, S, fun s hs => by simpa using hS s hs.le⟩
  · rintro ⟨C, hC, b, hb, S, hS⟩
    refine ⟨C, hC, b, hb, ?_⟩
    filter_upwards [eventually_gt_atTop S] with s hs using (by simpa using hS s hs)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Pointwise sums of real or vector errors admit one exponential tail estimate. -/
theorem TailExp.add {H : E → ℝ} {f g : E → F} (hf : TailExp H f) (hg : TailExp H g) :
    TailExp H (fun x => f x + g x) := by
  obtain ⟨C, hC, a, ha, S, hS⟩ := hf
  obtain ⟨D, hD, b, hb, T, hT⟩ := hg
  refine ⟨C + D, add_pos hC hD, min a b, lt_min ha hb, max (max S T) 0, ?_⟩
  intro x hx
  have hs : max S T < H x := (le_max_left ..).trans_lt hx
  have hp : 0 ≤ H x := (le_max_right ..).trans hx.le
  apply (norm_add_le (f x) (g x)).trans
  rw [add_mul]
  apply add_le_add
  · exact (hS x ((le_max_left ..).trans_lt hs)).trans (by gcongr; exact min_le_left ..)
  · exact (hT x ((le_max_right ..).trans_lt hs)).trans (by gcongr; exact min_le_right ..)

/-- Exponentially small real functions stay exponentially small under subtraction. -/
theorem ExpSmall.sub {f g : ℝ → ℝ} (hf : ExpSmall f) (hg : ExpSmall g) :
    ExpSmall (fun s => f s - g s) := by
  have hn : ExpSmall (fun x => -g x) := by simpa [ExpSmall] using hg
  simpa [sub_eq_add_neg] using expSmall_iff_tailExp.mpr
    ((expSmall_iff_tailExp.mp hf).add (expSmall_iff_tailExp.mp hn))

/-- One real-tail bound for each derivative order suffices for interpolation. -/
theorem PolynomialDerivativesAtTop.tailPolynomialJets {u : ℝ → ℝ}
    (h : PolynomialDerivativesAtTop u) : TailPolynomialJets id u := by
  intro j
  obtain ⟨m, hm⟩ := h j
  obtain ⟨S, hS⟩ := eventually_atTop.mp hm
  exact ⟨m, S, fun t ht => (norm_iteratedFDeriv_eq_norm_iteratedDeriv).trans_le (hS t ht.le)⟩

/-- Order-zero tracking on the ray upgrades to all differentiated estimates. -/
theorem ExpSmall.iteratedDeriv {u : ℝ → ℝ} (hu : ExpSmall u) {S : ℝ}
    (hs : ContDiffOn ℝ ∞ u (Ioi S)) (hj : PolynomialDerivativesAtTop u) (j : ℕ) :
    ExpSmall (iteratedDeriv j u) := by
  apply expSmall_iff_tailExp.mpr
  have hh := tailExp_iteratedFDeriv (height := id) LipschitzWith.id (expSmall_iff_tailExp.mp hu)
    (fun _ hx => hs.contDiffAt (Ioi_mem_nhds (show S < _ from hx))) hj.tailPolynomialJets j
  simpa only [TailExp, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hh

/-- A common tail and rate for all orders up through the given finite cutoff. -/
theorem shellJetDecay_of_tailExp_jets {u : Euc 4 → ℝ}
    (h : ∀ j, TailExp norm (iteratedFDeriv ℝ j u)) : ShellJetDecay u := by
  intro k
  induction k with
  | zero =>
    obtain ⟨C, hC, b, hb, S, hS⟩ := h 0
    exact ⟨C, hC, b, hb, S, fun x hx j hj => by
      have hzero : j = 0 := by omega
      subst j
      exact hS x hx⟩
  | succ k ih =>
    obtain ⟨C, hC, a, ha, S, hS⟩ := ih
    obtain ⟨D, hD, b, hb, T, hT⟩ := h (k + 1)
    refine ⟨max C D, hC.trans_le (le_max_left ..), min a b, lt_min ha hb, max S T, ?_⟩
    intro x hx j hj
    rcases Nat.le_succ_iff.mp hj with hj | rfl
    · apply (hS x ((le_max_left ..).trans_lt hx) j hj).trans
      gcongr
      · exact le_max_left ..
      · exact min_le_left ..
    · apply (hT x ((le_max_right ..).trans_lt hx)).trans
      gcongr
      · exact le_max_right ..
      · exact min_le_right ..

/-- Cartesian polynomial jets and order-zero matching suffice for all shell jets. -/
theorem shellJetDecay_of_interpolation {u : Euc 4 → ℝ} {S : ℝ}
    (hu : TailExp norm u) (hs : ContDiffOn ℝ ∞ u {x | S < ‖x‖})
    (hj : PolynomialJetGrowth u) : ShellJetDecay u := by
  have hp : TailPolynomialJets norm u := by
    intro n
    obtain ⟨m, hm⟩ := hj n
    obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp hm)
    exact ⟨m, T, fun x hx => hT _ hx.le x rfl n le_rfl⟩
  exact shellJetDecay_of_tailExp_jets (fun j => tailExp_iteratedFDeriv lipschitzWith_one_norm hu
    (fun x hx => hs.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      (show S < ‖x‖ from hx))) hp j)

end BryantBlueprint
