/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabPoleKernelGaussianProof
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive

/-! # (G-a) the pole kernel is positive on `ℛ_{<0}` (J643)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5748 at `i = ∞`; Bamler II
(journal) Theorem 9.12(f) with `ℝ₊ = (0, ∞)` and Definition 5.1.

**Truth check.** The worry that `ℛ_t` might be disconnected, with a component carrying no
mass, does not arise: the slab limit `Rl` is a *metric flow pair* (Bamler II Definition 5.1),
whose distinguished conjugate heat flow has full support on every slice (`fullSupport`). By the
strong maximum principle on regular charts, `K(x; y) > 0` exactly when `y` lies in the
intrinsic support of its slice (`regularPartHeatKernel_pos_iff_mem_sliceSupport`), and the
intrinsic support contains the support of every conjugate heat flow, so it is the whole slice.
This is the proved `Bamler.MetricFlowPair.regularPartHeatKernel_pos`. Its only side conditions
are that the time set be order-connected (a binder of the statement) and left-open; the
latter holds because `IsLimitRowSlabLimit` fixes `Rl.times = Iic 0`.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Lem_tdrrm` (g), SC, SC-a, FX, WC1, WC2,
PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma, `Box216BridgeTransport`,
`hDevWA` or spine box is used.
-/

set_option autoImplicit false
noncomputable section
open Set
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(G-a) The pole kernel is positive on `ℛ_{<0}`.** The slab limit is a metric flow pair over
`Iic 0`, whose conjugate flow has full support, so `K(o; z) > 0` for every regular `z` before
`𝔱(o) = 0` (`Bamler.MetricFlowPair.regularPartHeatKernel_pos`). -/
theorem weakBckwdsDevSlabPoleKernelPos : WeakBckwdsDevSlabPoleKernelPosStatement.{u} E := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rl _ hlim hI _ _ o ho z hz
  have htimes : Rl.times = Iic 0 := hlim.2.1
  refine Rl.regularPartHeatKernel_pos hI (fun s hs => ⟨s - 1, ?_, by linarith⟩) z.2 ?_
  · rw [htimes] at hs ⊢
    exact mem_Iic.2 (by linarith [mem_Iic.1 hs])
  · rw [ho]
    exact hz

end RicciFlow.Bamler.Structure
