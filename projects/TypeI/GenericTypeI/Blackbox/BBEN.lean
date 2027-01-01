/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.BlackboxMainChainDraftsTwo

/-!
# Black Box 10: Bray–Brendle–Eichmair–Neves, area-minimizing projective planes

Verbatim Lean black boxes promoted under Author Decision 2026-11-25 after adversarial refuter
audit `w17-b2-refute-mainchain-bb` (`GenericTypeI/Defs/BlackboxMainChainRefuter.lean`, exited `0`,
all five statements below cleared as `PROMOTE AS-IS`).  `BBENCor4Statement` is held back pending
systole repair (`w18-b2-fix-mainchain-bb`).

## Source citation
* H. Bray, S. Brendle, M. Eichmair, A. Neves, *Area-minimizing projective planes in
  three-manifolds*, Comm. Pure Appl. Math. 63 (2010), 1237–1247; arXiv:0909.1665v2
  (`sources/BBEN/src-0909.1665v2/main.tex`):
  - Proposition 5 (`existence.of.minimizer`, lines 117–120);
  - Proposition 6 (`stability`, lines 150–153);
  - Proposition 7 (`gauss.bonnet`, lines 177–180);
  - Proof of Corollary 8 (displayed intermediate inequality `∫_Σ (R_g + |II|²) dA ≤ 12π`,
    lines 190–205);
  - Lemma 9 (local Lipschitz regularity of `t ↦ 𝓐(M, g(t))`, lines 207–219).
-/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

open GenericTypeI.BlackboxDrafts
open DifferentialGeometry
open scoped Manifold ContDiff

universe u

section FixedThreeManifold

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M]
  [SigmaCompactSpace M] [T2Space M] [T3Space M] [CompactSpace M]
  [BoundarylessManifold (𝓡 3) M]

/-- Black box 10a: BBEN Proposition 5 (attainment of the least area `𝓐(M, g)` by an embedded
projective plane).

Source: H. Bray, S. Brendle, M. Eichmair, A. Neves, CPAM 63 (2010) / arXiv:0909.1665v2,
Proposition 5 (`sources/BBEN/src-0909.1665v2/main.tex:117–120`).
Refuter pre-check: `w17-b2-refute-mainchain-bb` (`PROMOTE AS-IS`); awaiting reviewer sign-off. -/
axiom bben_prop5 : BBENProp5Statement (M := M)

/-- Black box 10b: BBEN Proposition 6 (stability inequality `∫_Σ (Ric_g(ν,ν) + |II|²) dA ≤ 4π`
for an area-minimizing embedded projective plane).

Source: H. Bray, S. Brendle, M. Eichmair, A. Neves, CPAM 63 (2010) / arXiv:0909.1665v2,
Proposition 6 (`sources/BBEN/src-0909.1665v2/main.tex:150–153`).
Refuter pre-check: `w17-b2-refute-mainchain-bb` (`PROMOTE AS-IS`); awaiting reviewer sign-off. -/
axiom bben_prop6 : BBENProp6Statement (M := M)

/-- Black box 10c: BBEN Proposition 7 (Gauss–Bonnet inequality
`∫_Σ (R_g - 2 Ric_g(ν,ν) - |II|²) dA ≤ 4π` for any embedded projective plane).

Source: H. Bray, S. Brendle, M. Eichmair, A. Neves, CPAM 63 (2010) / arXiv:0909.1665v2,
Proposition 7 (`sources/BBEN/src-0909.1665v2/main.tex:177–180`).
Refuter pre-check: `w17-b2-refute-mainchain-bb` (`PROMOTE AS-IS`); awaiting reviewer sign-off. -/
axiom bben_prop7 : BBENProp7Statement (M := M)

/-- Black box 10d: BBEN proof of Corollary 8 (intermediate inequality
`∫_Σ (R_g + |II|²) dA ≤ 12π` for an area-minimizing embedded projective plane).

Source: H. Bray, S. Brendle, M. Eichmair, A. Neves, CPAM 63 (2010) / arXiv:0909.1665v2,
proof of Corollary 8 (`sources/BBEN/src-0909.1665v2/main.tex:190–205`).
Refuter pre-check: `w17-b2-refute-mainchain-bb` (`PROMOTE AS-IS`); awaiting reviewer sign-off. -/
axiom bben_cor8_proof : BBENCor8ProofStatement (M := M)

/-- Black box 10e: BBEN Lemma 9 (local Lipschitz continuity of `t ↦ 𝓐(M, g(t))` along a smooth
3-dimensional Ricci flow on a compact interval `[0, T]`).

Source: H. Bray, S. Brendle, M. Eichmair, A. Neves, CPAM 63 (2010) / arXiv:0909.1665v2,
Lemma 9 (`sources/BBEN/src-0909.1665v2/main.tex:207–219`).
Refuter pre-check: `w17-b2-refute-mainchain-bb` (`PROMOTE AS-IS`); awaiting reviewer sign-off. -/
axiom bben_lem9 : BBENLemma9Statement (M := M)

end FixedThreeManifold

end GenericTypeI.Blackbox
