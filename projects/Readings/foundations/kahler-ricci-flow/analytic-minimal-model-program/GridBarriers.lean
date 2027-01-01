/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitGrid

/-! # One pair of barriers gives both the initial and the global estimates -/

open Filter Set Real

namespace MeasureTheory

variable {X K : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace K] [CompactSpace K] {μ ρ : Measure X}
  [μ.IsOpenPosMeasure] [IsFiniteMeasure ρ] {g : X → ℝ} {q : X → K}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {T : ℝ} {n : ℕ}
  {N : ℕ → ℕ} {t : ℕ → ℕ → ℝ} {u : ℕ → ℕ → X → ℝ}

/-- Use the actual prefix ending at each node. The mass of the
static ceiling in the larger class bounds the total mass in every
smaller class, and the lower clock is bounded even at zero. -/
theorem HasClassBarriers.control (data : HasClassBarriers μ n g T P m)
    (fixed : ∀ s ∈ Ioc 0 T, IsLocalFixedMass (P s) (m s))
    (grid : ∀ i, IsImplicitGrid μ g T P m (N i) (t i) (u i))
    (int : ∀ i j, j ≤ N i → Integrable (u i j) μ)
    (cq : Continuous q) (init : ∃ f : K → ℝ, Continuous f ∧ g = f ∘ q)
    (ac : ρ ≪ μ) (means : HasCorrectedMeans (positiveNodeFilter N t) q ρ
      (fun p _ => u p.1 p.2)) :
    HasInitialBarriers (positiveNodeFilter N t) (Function.uncurry t) μ n q g
      (fun p _ => u p.1 p.2) ∧ ∃ M : ℝ, ∀ i j, j ≤ N i → ∀ x, |u i j x| ≤ M := by
  obtain ⟨A, W, a, B, D, Q, l, ha, hb, hd, ma, slope, base, cap, big, hw, top, law⟩ := data
  obtain ⟨f, cf, rep⟩ := init
  have cg : Continuous g := rep.symm ▸ cf.comp cq
  have path (i j : ℕ) (hj : j ≤ N i) :
      HasBarrierPath μ n a ((l W).real univ) D (t i j) A W g (u i j) := by
    have h := grid i
    refine ⟨j, u i, t i, h.init, rfl, h.start, rfl, ?_, ?_⟩
    · intro k hk
      refine ⟨Continuous.measurable ?_, int i k (hk.trans hj)⟩
      cases k with
      | zero => rwa [h.init]
      | succ k => exact (fixed _ (h.time (hk.trans hj))).continuous _ (h.solve k (hk.trans hj)).1
    intro k hk
    have lt := hk.trans_le hj
    have pos := (strictMonoOn_Iic_of_lt_succ h.inc).monotoneOn (Nat.zero_le (N i))
      lt.le (Nat.zero_le k)
    obtain ⟨mem, mass, dom⟩ := law _ (h.time lt)
    obtain ⟨v, le⟩ := dom _ (h.solve k lt).1
    refine ⟨h.start ▸ pos, h.inc k lt, _, _, Q, l, fixed _ (h.time lt), big,
      h.solve k lt, ?_, mem, mass, v, le, hw, top⟩
    exact ENNReal.toReal_mono (big.finite _ hw) ((le univ).trans_eq (big.mass _ v _ hw))
  constructor
  · refine ⟨ρ, A, W, a, (l W).real univ, B, D, inferInstance, ac, means, ⟨f, cf, rep⟩,
      ha, hb, hd, cg.measurable, ma, slope, base, cap, ?_⟩
    rw [positiveNodeFilter, eventually_inf_principal]
    exact Eventually.of_forall fun p hp _ => path _ _ hp
  let C := B - 2 * log a
  have cost (x : X) : A x ≤ C + 2 * log a := by
    rw [show C + 2 * log a = B by unfold C; ring]
    exact (abs_le.mp (slope x)).2
  obtain ⟨G, hg⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  obtain ⟨L, hl⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (continuous_lowerClock n C).continuousOn
  refine ⟨max (G + T * B + L) (G + B + D * T), fun i j hj x => ?_⟩
  have h := grid i
  have mono := (strictMonoOn_Iic_of_lt_succ h.inc).monotoneOn
  have ts : t i j ∈ Icc 0 T := ⟨h.start ▸ mono (Nat.zero_le _) hj (Nat.zero_le _),
    (mono hj (mem_Iic.mpr le_rfl) hj).trans h.stop⟩
  have gsize : |g x| ≤ G := by simpa [rep] using hg (q x) (mem_univ _)
  have clock := hl _ ts
  rw [Real.norm_eq_abs, abs_le] at clock
  obtain ⟨_, lo, hi⟩ := (path i j hj).sandwich ha ma cost base
  have loss := mul_le_mul_of_nonneg_left (abs_le.mp (slope x)).1 ts.1
  have gain := mul_le_mul_of_nonneg_right ts.2 hb.le
  rw [abs_le] at gsize ⊢
  constructor
  · linarith [lo x, le_max_left (G + T * B + L) (G + B + D * T)]
  · linarith [hi x, cap x, mul_le_mul_of_nonneg_left ts.2 hd,
      le_max_right (G + T * B + L) (G + B + D * T)]

end MeasureTheory
