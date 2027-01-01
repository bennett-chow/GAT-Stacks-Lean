import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! exact fixed-donor finite-jet convergence proofs.
Resource options and unrelated bundle imports are deliberately omitted. -/
noncomputable section
namespace IndexTheory.Index.FiniteJetConvergence
open Filter
open scoped Topology

/-- A uniform finite-jet lower bound transfers genuine coordinate Cauchy
sequences to the given normed carrier. No completeness is required here. -/
theorem cauchySeq_of_finite_jet_bound
    {E V W J : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    [NormedAddCommGroup W] [Fintype J]
    (s : ℕ → E) (v : ℕ → V) (d : J → ℕ → W)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ m n, dist (s m) (s n) ≤ C *
      (dist (v m) (v n) + ∑ j, dist (d j m) (d j n)))
    (hv : CauchySeq v) (hd : ∀ j, CauchySeq (d j)) : CauchySeq s := by
  classical
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ := ε / ((C + 1) * (Fintype.card J + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Nv,hNv⟩ := Metric.cauchySeq_iff.mp hv δ hδ
  choose Nj hNj using fun j => Metric.cauchySeq_iff.mp (hd j) δ hδ
  refine ⟨max Nv (Finset.univ.sup Nj), fun m hm n hn => ?_⟩
  have hvmn := hNv m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have hjmn (j : J) : dist (d j m) (d j n) ≤ δ := by
    have hj : Nj j ≤ max Nv (Finset.univ.sup Nj) :=
      (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
    exact (hNj j m (hj.trans hm) n (hj.trans hn)).le
  have hsum : (∑ j, dist (d j m) (d j n)) ≤ Fintype.card J * δ := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hjmn j)
  have heq : ((C + 1) * (Fintype.card J + 1)) * δ = ε := by
    dsimp only [δ]
    exact mul_div_cancel₀ ε (by positivity)
  have hh := hb m n
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hvmn.le hsum) hC
  have hcard : (0 : ℝ) ≤ Fintype.card J := by positivity
  nlinarith

/-- Complete the actual finite-jet Cauchy sequence and identify its limit by
a given faithful continuous inclusion. This retains the original carrier. -/
theorem tendsto_of_finite_jet_bound
    {E L V W J : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedAddCommGroup V] [NormedAddCommGroup W] [Fintype J]
    (incl : E → L) (hcont : Continuous incl) (hinj : Function.Injective incl)
    (s : ℕ → E) (u : E) (v : ℕ → V) (d : J → ℕ → W)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ m n, dist (s m) (s n) ≤ C *
      (dist (v m) (v n) + ∑ j, dist (d j m) (d j n)))
    (hu : Tendsto (fun n => incl (s n)) atTop (𝓝 (incl u)))
    (hv : CauchySeq v) (hd : ∀ j, CauchySeq (d j)) :
    Tendsto s atTop (𝓝 u) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_finite_jet_bound s v d C hC hb hv hd)
  have he : z = u := hinj (tendsto_nhds_unique ((hcont.tendsto z).comp hz) hu)
  rwa [he] at hz

end IndexTheory.Index.FiniteJetConvergence
