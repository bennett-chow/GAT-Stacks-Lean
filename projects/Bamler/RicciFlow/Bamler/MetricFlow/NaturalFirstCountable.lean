/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicTopology
/-! # First countability of the natural metric-flow topology
At a left-accumulation time, choose admissible parabolic balls with radii bounded
by 1/(n+1); they form a countable neighborhood basis. All other points are
isolated. This holds for every time set and requires no concentration hypothesis.
It supplies sequential closure and continuity arguments also at singular points.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal
universe u
namespace Bamler.MetricFlow
/-- Every metric flow has a first-countable natural topology, even at isolated
times and with no interval or concentration assumption. -/
instance firstCountableTopology {I : Set ℝ} (F : MetricFlow.{u} I) :
    FirstCountableTopology F.SpaceTime where
  nhds_generated_countable x := by
    classical
    by_cases hx : IsLeftAccumulationTime I x.time
    · have hsmall (n : ℕ) : ∃ r : ℝ≥0, 0 < r ∧ r ≤ 1 / ((n : ℝ≥0) + 1) ∧
          (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I :=
        F.exists_parabolicRadius_le x hx _ (by positivity)
      choose r hr hle hb using hsmall
      have hB : (𝓝 x).HasBasis (fun _ : ℕ => True)
          (fun n => F.parabolicBall x (r n) (hb n)) := by
        rw [hasBasis_iff]
        intro U
        constructor
        · intro hU
          obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
          obtain ⟨δ, hδ, hVδ⟩ := (F.isOpen_natural_iff V).mp hV x hxV
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ by exact_mod_cast hδ)
          refine ⟨n, trivial, (hVδ (r n) (hr n) ?_ (hb n)).trans hVU⟩
          exact (hle n).trans (by exact_mod_cast hn.le)
        · rintro ⟨n, _, hn⟩
          exact mem_of_superset (F.parabolicBall_mem_nhds x (r n) (hr n) (hb n)) hn
      exact hB.isCountablyGenerated
    · rw [(isOpen_singleton_iff_nhds_eq_pure x).mp
        (F.isOpen_singleton_of_not_leftAccumulation x hx)]
      infer_instance
end Bamler.MetricFlow
