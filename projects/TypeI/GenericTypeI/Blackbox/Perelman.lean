module

public import GenericTypeI.Defs.PendingPerelman
public import GenericTypeI.Entropy.PerelmanHarnack

/-!
# Black box 8: Perelman's differential Harnack inequality and pseudolocality

Verbatim black-box axioms for Perelman §§9–10 (promoted from `GenericTypeI/Pending/` under Author
Decision 2026-11-25).  Proposition 9.1 (`perelman_prop9_1`) is proved unconditionally, and
Corollary 9.4 (`perelman_cor9_4`) and integrated equation (9.2) (`perelman_harnack_eq9_2`) are
proved from `perelman_cor9_3`, all in `GenericTypeI/Entropy/PerelmanHarnack.lean`.  Only
`perelman_cor9_3` and `perelman_thm10_1` are axioms in this file.

Sources:
* G. Perelman, *The entropy formula for the Ricci flow and its geometric applications*,
  arXiv:math/0211159v1, Proposition 9.1, Corollaries 9.3–9.4, equation (9.2), and Theorem 10.1
  (`sources/P/src-math_0211159v1/main.tex`, lines 991–1070; PDF pp. 22–23);
* B. Kleiner, J. Lott, *Notes on Perelman's papers*, arXiv:math/0605667v5, Proposition
  `localized` (`sources/KL/src-math_0605667v5/main.tex`, lines 4356–4363, documenting the
  `* u` multiplier on the right-hand side of Perelman (9.1)).
-/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

open GenericTypeI.PendingPreview

universe u uE uH

section FixedManifold

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I (⊤ : ℕ∞) M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [T3Space M]

/-- Proved theorem (proved unconditionally in `GenericTypeI/Entropy/PerelmanHarnack.lean`, no
axiom): Perelman's differential Harnack identity (9.1) with the Kleiner–Lott `* u` factor.

Source: G. Perelman, arXiv:math/0211159v1, Proposition 9.1
(`sources/P/src-math_0211159v1/main.tex:991–997`, p. 22); B. Kleiner & J. Lott,
arXiv:math/0605667v5 (`sources/KL/src-math_0605667v5/main.tex:4356–4363`). -/
theorem perelman_prop9_1 :
    PerelmanProp9_1Statement (E := E) (H := H) (I := I) (M := M) :=
  DifferentialGeometry.RicciFlow.perelman_prop9_1

/-- Black box 8a: Perelman's Corollary 9.3 (`v ≤ 0` for the terminal fundamental solution).

Source: G. Perelman, arXiv:math/0211159v1, Corollary 9.3
(`sources/P/src-math_0211159v1/main.tex:1005–1007`, p. 22). -/
axiom perelman_cor9_3 [CompactSpace M] [BoundarylessManifold I M] :
    PerelmanCor9_3Statement (E := E) (H := H) (I := I) (M := M)

omit [T3Space M] in
/-- Proved theorem (proved from `perelman_cor9_3` in `GenericTypeI/Entropy/PerelmanHarnack.lean`):
Perelman's Corollary 9.4, pointwise inequality (9.2) along any smooth curve.

Source: G. Perelman, arXiv:math/0211159v1, Corollary 9.4
(`sources/P/src-math_0211159v1/main.tex:1017–1021`, p. 22). -/
theorem perelman_cor9_4 [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] :
    PerelmanCor9_4Statement (E := E) (H := H) (I := I) (M := M) :=
  DifferentialGeometry.RicciFlow.perelman_cor9_4_of_cor9_3 perelman_cor9_3

omit [T3Space M] in
/-- Proved theorem (proved from `perelman_cor9_4` in `GenericTypeI/Entropy/PerelmanHarnack.lean`):
the path-integrated consequence of Perelman's Corollary 9.4 (9.2) along constant spatial paths.

Source: G. Perelman, arXiv:math/0211159v1, Corollary 9.4, eq. (9.2)
(`sources/P/src-math_0211159v1/main.tex:1017–1021`, p. 22). -/
theorem perelman_harnack_eq9_2 [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] :
    PerelmanHarnackEq9_2Statement (E := E) (H := H) (I := I) (M := M) :=
  DifferentialGeometry.RicciFlow.perelman_harnack_eq9_2_of_cor9_4 perelman_cor9_4

end FixedManifold

/-- Black box 8b: Perelman's pseudolocality theorem (Theorem 10.1), with uniform dimensional
constants `δ(n, α), ε(n, α)` for dimensions `n ≥ 2`.

Source: G. Perelman, arXiv:math/0211159v1, Theorem 10.1
(`sources/P/src-math_0211159v1/main.tex:1055–1070`, p. 23). -/
axiom perelman_thm10_1 (n : ℕ) :
    PerelmanThm10_1Statement.{uE, uH, u} n

end GenericTypeI.Blackbox
