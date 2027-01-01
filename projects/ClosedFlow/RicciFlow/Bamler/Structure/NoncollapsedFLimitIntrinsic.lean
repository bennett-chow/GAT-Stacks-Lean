/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedFLimitPresentation
import RicciFlow.Bamler.Structure.IntrinsicLimit

/-! # The noncollapsed `𝔽`-limit is intrinsic (Bamler III, Lemma 15.2)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection 15.1 (`subsec_setup_limit`),
the unlabelled Lemma "`𝒳` is intrinsic" (l.4506–4508, proof l.4510–4512), whose proof cites
Bamler II (arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`), Theorems 8.2 and 8.4
(macro `SYNThmsIntrinsic`):
- Theorem 8.2 (`Thm_alm_alw_intrinsic`, l.4714): a future continuous, `H`-concentrated metric
  flow is intrinsic at every time at which it is the limit of intrinsic times and the conjugate
  heat flow has full support (`MetricFlow.isIntrinsicAt_of_isFutureContinuousAt`);
- Theorem 8.4 (`Thm_intrinsic_limit`, l.4748; journal Theorem 8.3): an `𝔽`-limit of almost
  always intrinsic flows is almost always intrinsic
  (`MetricFlowPair.ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic`).

The two are assembled in `limit_isIntrinsic_of_futureContinuous`; full support is
`MetricFlowPair.fullSupport`, and the final slice is a single point, hence a length space.
`lem15_2` applies it to the standing setting of a `NoncollapsedFLimit`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Bamler III, Lemma 15.2** (Subsection 15.1, l.4506): the limit `𝒳` of a noncollapsed
`𝔽`-limit is intrinsic. Proof: Bamler II, Theorems 8.2 and 8.4 (`SYNThmsIntrinsic`), through
`limit_isIntrinsic_of_futureContinuous`; the rows are intrinsic (smooth Ricci flows), all pairs
are `H_n`-concentrated by the standing setting, and the final slice is a point. -/
theorem lem15_2 : NoncollapsedFLimitIntrinsicStatement.{u} E := by
  intro S L
  obtain ⟨hTmem, hsub⟩ := L.singleton
  let tT : (L.pairs none).times := ⟨S.time, hTmem⟩
  have _ : Subsingleton ((L.pairs none).flow.Slice tT) := hsub
  have hgreatest : ∀ s : (L.pairs none).times, s ≤ tT := fun s =>
    L.times_greatest.2 ((L.pairs none).subset s.2)
  exact limit_isIntrinsic_of_futureContinuous L.setting.converges (L.setting.ordConnected none)
    (L.setting.ordConnected_times none) L.setting.hConcentrated
    L.setting.almostAlwaysIntrinsic L.futureContinuous tT hgreatest

/-- The ledger name of `lem15_2` in the form of the frozen child statement. -/
theorem noncollapsedFLimitIntrinsic : NoncollapsedFLimitIntrinsicStatement.{u} E := lem15_2

end RicciFlow.Bamler.Structure
