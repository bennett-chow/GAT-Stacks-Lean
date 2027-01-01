import Continuation.KirbySiebenmannSmoothLinear.All

/-! A nonaffine PL base change crossing its kink, with a nonzero stabilizing coordinate. -/
noncomputable section
open Set Smoothability TauCeti
open scoped Manifold

example :
    let e := OpenPartialHomeomorph.refl ℝ
    let f := doubleRight.toOpenPartialHomeomorph
    let h := (diagonalChangeHomeomorph (e.symm.trans f)).prod (OpenPartialHomeomorph.refl ℝ)
    ((-1, 2), 7) ∈ h.source ∧ h ((-1, 2), 7) = ((-1, 3), 7) := by
  constructor
  · change (_, _) ∈ (diagonalChangeHomeomorph _).source ×ˢ (univ : Set ℝ)
    rw [diagonalChangeHomeomorph_source]
    exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩
  · change ((doubleRight (-1), -doubleRight (-1) + doubleRight (-1 + 2)), (7 : ℝ)) = _
    norm_num [doubleRight_apply]

example {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [HasGroupoid M (PLGroupoid 𝓘(ℝ, E))] (p q : M) :
    ((diagonalChangeHomeomorph ((chartAt E p).symm.trans (chartAt E q))).prod
      (OpenPartialHomeomorph.refl V)) ∈ PLGroupoid 𝓘(ℝ, (E × E) × V) :=
  diagonalChangeHomeomorph_stabilize_mem_PLGroupoid V (chartAt E p) (chartAt E q)
    (chart_mem_atlas E p) (chart_mem_atlas E q)
