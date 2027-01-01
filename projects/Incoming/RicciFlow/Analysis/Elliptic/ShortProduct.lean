/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExactFlatClock
import RicciFlow.Analysis.Elliptic.ShortRecovery
import RicciFlow.Analysis.Elliptic.RegularProductInputs

/-! # Flat comparison on the same output at two step lengths

The normal-coordinate identity belongs to the shorter equation. The
contraction estimate belongs to the equation at the original time. Both
are used for one and the same function, before taking any limit.
-/

open Set Function Filter
open scoped InnerProductSpace ContDiff

namespace MeasureTheory

variable {E X Z H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Z] [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The shorter input has exact old-form domination. The constant c
is chosen separately for this solution. -/
def HasExactProductChart (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Set E) (R : ℝ) (J : E → E) (b : E → E → ℝ) (ι : E → X) (ζ : ℝ × ℝ → Z)
    (m : (X × Z → ℝ) → Measure (X × Z)) (μ : Measure (X × Z))
    (M C k : ℝ) (a u : X × Z → ℝ) : Prop :=
  ∃ (c : ℝ) (w : X × Z → H), 0 < c ∧ HasRegularFlatNode k (M - C) 0 c w a u μ (m u) ∧
    let f := fun p : E × ℝ × ℝ => u (ι p.1, ζ p.2)
    let D := U ×ˢ (Ioo (-R) R ×ˢ (univ : Set ℝ))
    ContDiffOn ℝ ∞ f D ∧
    ∀ p ∈ D, ∀ (v : E) (s t : ℝ), ∃ e : H,
      ‖⟪w (ι p.1, ζ p.2), e⟫_ℂ‖ ^ 2 = s ^ 2 + t ^ 2 ∧
      ‖e‖ ^ 2 = b p.1 v / 2 + Real.leviTest J f v s t p.1 p.2.1 p.2.2 + M * (s ^ 2 + t ^ 2)

variable [FiniteDimensional ℝ E] [OpensMeasurableSpace (X × Z)] [Nonempty (X × Z)]
  {U : Set E} {R h M C : ℝ} {J : E → E} {b : E → E → ℝ} {ι : E → X} {ζ : ℝ × ℝ → Z}
  {Q : Set (X × Z → ℝ)} {m : (X × Z → ℝ) → Measure (X × Z)}
  {μ : Measure (X × Z)} [μ.IsOpenPosMeasure] {V W : X → Z → ℝ}

/-- Shorten, smooth, solve and restore the clock. Use the exact trace
comparison at k and compare outputs at h. Only the resulting functions
need approximate W on the prescribed compact test set. -/
theorem HasShortSolutions.approximate
    (data : HasShortSolutions Q m μ h (uncurry V) (HasExactProductChart H U R J b ι ζ m μ M C))
    (ho : IsOpen U) (hi : Continuous ι) (hz : Continuous ζ) (hh : 0 < h)
    (hm : IsLocalFixedMass Q m) (bd : IsBoundedClass Q) (hv : Measurable (uncurry V))
    (node : SolvesExponentialStep Q m μ h (uncurry V) (uncurry W)) :
    HasFlatProductApproximations U R J b ι ζ h M C W := by
  refine ⟨1, one_pos, fun K hk sub ε he => ?_⟩
  obtain ⟨g, u, cg, err, full, k, a, hk', ha, short, c, w, hc, geo, hf, rep⟩ :=
    data.recover hm bd hh he
  have hu : Continuous (fun p : E × ℝ × ℝ => u (ι p.1, ζ p.2)) :=
    (hm.continuous u full.1).comp ((hi.comp continuous_fst).prodMk (hz.comp continuous_snd))
  obtain ⟨f, smooth, eq⟩ := Real.exists_smooth_near_compact hu hf
    (ho.prod (isOpen_Ioo.prod isOpen_univ)) hk sub
  have trace := ((geo.scalar hm hk' ha short).node_data hc).trace_comparison
  refine ⟨fun y => ‖w y‖ ^ 2, f, trace.change_time hk' hh ε 1, smooth, fun p hp => ?_⟩
  have same := eq p hp
  constructor
  · rw [same.eq_of_nhds]
    exact full.abs_sub_le node hm hh cg.measurable hv (Eventually.of_forall err) (ι p.1, ζ p.2)
  · intro v s t
    obtain ⟨e, flat, metric⟩ := rep p (sub hp) v s t
    rw [Real.leviTest_congr same J v s t, ← metric]
    exact flat.ge.trans (Complex.flat_component_le _ _)

end MeasureTheory
