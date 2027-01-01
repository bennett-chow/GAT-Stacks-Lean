/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.BlackboxMainChainDraftsTwo

/-!
# Black Box 11: Kleiner–Lott, universal derivative bounds on 3D ancient κ-solutions (Lemma 59.4)

Verbatim Lean black box promoted under Author Decision 2026-11-25 after adversarial refuter audit
`w17-b2-refute-mainchain-bb` (`GenericTypeI/Defs/BlackboxMainChainRefuter.lean`, exited `0`,
cleared as `PROMOTE AS-IS`).  The remaining Kleiner–Lott drafts (Theorems 13.3, 26.2, 52.7,
Corollary 40.1, Lemma 52.10) are being repaired in `w18-b2-fix-mainchain-bb` before promotion.

## Source citation
* B. Kleiner, J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12 (2008), 2587–2855 (rev. 2013);
  arXiv:math/0605667v5, **Lemma 59.4** (eq. (59.5), PDF p. 140;
  `sources/KL/src-math_0605667v5/main.tex:9317–9326`).
-/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

open GenericTypeI.BlackboxDrafts

universe u

/-- Black box 11a: Kleiner–Lott Lemma 59.4 (universal gradient and time-derivative bounds
`|∇R| < η R^{3/2}` and `|∂_t R| < η R²` on every 3-dimensional ancient κ-solution).

Source: B. Kleiner, J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12 (2008), rev. 2013;
arXiv:math/0605667v5, Lemma 59.4 (`sources/KL/src-math_0605667v5/main.tex:9317–9326`, PDF p. 140).
Refuter pre-check: `w17-b2-refute-mainchain-bb` (`PROMOTE AS-IS`); awaiting reviewer sign-off. -/
axiom kl_lem59_4 : KL59_4Statement.{u}

end GenericTypeI.Blackbox
