/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RegularGrid

/-! # Uniform meshes ending on the given solution at fixed time -/

noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology ENNReal ContDiff ComplexOrder

namespace MMPCheck.Projective

variable {G S I E : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SigmaCompactSpace G] [TopologicalSpace S] [MeasurableSpace S]
  [CompactSpace S] [T2Space S] [BorelSpace S] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

variable {C : RegularMassChart G S n} {B : G → Matrix (Fin n) (Fin n) ℂ}
  {A : ℝ → I → LeviMean S} {σ μ : Measure G} [μ.IsOpenPosMeasure] {r : G → ℝ}
  {P : ℝ → Set (G → ℝ)} {m : ℝ → (G → ℝ) → Measure G}
  {T b : ℝ} {F D : ℝ → G → ℝ}

/-- The compact comparison for the zero section works on these particular
uniform partitions. Only the scalar elliptic solver is required. -/
theorem central_mesh (data : CentralData C B E A σ μ r P m T b F D) :
    CentralMesh C B A μ r P m T F := by
  obtain ⟨ht, stop, trace, reg, ⟨M, size⟩, hc, eq, recen, lo, hi, ⟨ℓ, exhaust⟩, steps,
    proper, p, f, aff, cf, rep, entry, weak, sf, pf⟩ := data
  intro t time
  let δ := fun i : ℕ => t / ((i : ℝ) + 1)
  let s := fun i j : ℕ => (j : ℝ) * δ i
  have diff (i j : ℕ) : s i (j + 1) - s i j = δ i := by
    simp only [s, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]
  have last (i : ℕ) : s i (i + 1) = t := by
    unfold s δ
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
  have inc (i : ℕ) : StrictMono (s i) := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact sub_pos.mp ((diff i j).trans_gt (div_pos time.1 (by positivity)))
  choose u grid using fun i =>
    regular_grid stop steps cf rep entry i (s i) (by simp [s]) (inc i) ((last i).trans_le time.2)
  have init : ∃ y : S → ℝ, Continuous y ∧ F 0 = y ∘ C.inclusion ∧
      ∀ d ∈ Ioc 0 T, (C.atTime B d).HasInteriorApproximation (A d) σ μ d y :=
    ⟨f, cf, rep, entry⟩
  have model (a) (ha : a ∈ Ioc 0 T) := steps.model a ⟨ha.1, ha.2.trans_lt stop⟩
  have fixed (a) (ha : a ∈ Ioc 0 T) : IsLocalFixedMass (P a) (m a) :=
    (model a ha).disks.moments.fixed
  have bdd (a) (ha : a ∈ Ioc 0 T) : IsBoundedClass (P a) :=
    boundedClass_of_meanClass (model a ha).admissible
  refine ⟨s, u, grid, last, fun i j _ => diff i j, ?_, ?_⟩
  · intro i j hj
    obtain ⟨out, speed⟩ := central_regular_nodes stop steps init (grid i) j hj
    obtain ⟨d, _, bound⟩ := bdd _ ((grid i).time hj) _ ((grid i).solve j hj).1
    refine ⟨out, ⟨-d, ?_⟩, speed⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (bound x)).1
  have hT : T ∈ Ioc 0 T := ⟨ht, le_rfl⟩
  have cg : Continuous (F 0) := rep.symm ▸ cf.comp (model T hT).inducing.continuous
  obtain ⟨flow, _, _, lower⟩ := central_test_measures ht stop steps eq proper aff cf rep
    (entry T hT) weak sf pf
  obtain ⟨w, sol, _⟩ := (entry _ hT).regular_step (model T hT)
    (steps.frame T ⟨ht, stop⟩) ht cf
  change SolvesExponentialStep (P T) (m T) μ T (f ∘ C.inclusion) w at sol
  rw [← rep] at sol
  obtain ⟨slope, a, B₀, C₀, ha, meas, cost, low⟩ :=
    central_lower_from_first ht (fixed T hT) (bdd T hT) cg.measurable
      (size 0 ⟨le_rfl, ht.trans stop⟩) sol (lower _ sol)
  have pl := central_half_pole ht lo hi exhaust (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, ht.le⟩)
  have lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  have mesh (h) (hh : 0 < h) :
      ∀ᶠ i in atTop, ∀ j < i + 1, s i (j + 1) - s i j < h := by
    filter_upwards [lim.eventually (gt_mem_nhds hh)] with i hδ
    exact fun j _ => (diff i j).trans_lt hδ
  refine central_terminal (u := fun i x _ => u i (i + 1) x) time stop ha fixed reg size trace
    cg meas cost low hc flow pl.continuous pl.nonpos pl.compact grid mesh last
    (fun i x => rfl) ?_
  intro i k hk j hj
  have tk : s i k ∈ Icc 0 T := by
    cases k with
    | zero => rw [(grid i).start]; exact ⟨le_rfl, ht.le⟩
    | succ k =>
      have hs := (grid i).time hk
      exact ⟨hs.1.le, hs.2⟩
  have pk := central_half_pole ht lo hi exhaust tk
  obtain ⟨out, speed⟩ := central_regular_nodes stop steps init (grid i) j hj.2
  exact eq.timeStep recen pk.smooth pk.positive out.1 out.2.1 speed

end MMPCheck.Projective
end
