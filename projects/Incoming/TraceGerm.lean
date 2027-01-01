/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the potentials in the disc tests.
-/
import MarkedTrace

/-! # Replacing the potential in each disc test by the supplied germ -/

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace MMPCheck

/-- The disc and the boundary circle stay in a single neighborhood
where the centered potentials agree. No choice of potential enters
the pointwise or integral limit. -/
theorem trace_germ {E Y V N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N]
    {Ω : TopologicalSpace.Opens Y} {q : Y → N} {H J : Y → E → ℝ} {iV : Ω → V}
    {T : ℝ} {φ : ℝ → V → ℝ} {Ψ : N → ℝ}
    (tr : MarkedTrace Ω q H iV T φ Ψ)
    (he : ∀ p, H p =ᶠ[𝓝 (chartAt E p p)] J p) :
    MarkedTrace Ω q J iV T φ Ψ := by
  obtain ⟨hu, hb, ht, ⟨U, ho, hd⟩, hL⟩ := tr
  let D := fun p => U p ∩ interior {x | H p x = J p x}
  refine ⟨hu, hb, ht, ⟨D, ?_, ?_⟩, hL⟩
  · intro p
    exact ⟨(ho p).1.inter isOpen_interior, fun _ hx => (ho p).2.1 hx.1,
      (ho p).2.2, mem_interior_iff_mem_nhds.mpr (he p)⟩
  intro p G R hR hg A
  let B := fun z => Ψ (q ((chartAt E p).symm (G z))) + H p (G z)
  have hi : B 0 ≤ Real.circleAverage B 0 1 :=
    hd p G R hR fun z hz => ⟨(hg z hz).1, (hg z hz).2.1⟩
  have eq (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : B z = A z :=
    congrArg (_ + ·) (show H p (G z) = J p (G z) from
      @interior_subset E _ {x | H p x = J p x} (G z) (hg z hz).2.2)
  rw [← eq 0 (Metric.mem_ball_self (zero_lt_one.trans hR))]
  refine hi.trans_eq (Real.circleAverage_congr_sphere ?_)
  intro z hz
  rw [Metric.mem_sphere, abs_one] at hz
  exact eq z (Metric.mem_ball.mpr (hz.trans_lt hR))

end MMPCheck
end
