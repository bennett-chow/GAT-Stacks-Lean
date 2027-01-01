/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216Closure
import RicciFlow.Bamler.Structure.Thm216WitnessPrime

/-! # ConeALE box #1′ (`bamStruct_thm_2_16_Statement'`) over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.16 (l.711–735), its proof
(l.7535–7648) and Claim 22.9 (l.7575–7600), with Claim 22.9(a) in the corrected (22.5′) form
`|B(x(s), r) ∩ ℛ_X| ≥ c e^𝒩 (t - s)^{n/2}` (the form the proof of Lemma 22.2, l.7524–7526,
gives; the printed `c e^𝒩 rⁿ` is false when `1 - 𝒩` is unbounded).

This reuses Lane A's closure of the unprimed box (`Box216Closure.lean`) unchanged: the static
identification `Box216Star`, `box216Star_of_children`, and every child except Claim 22.9(a).
The only new child is `Box216Claim229aStatement'`, which takes the primed box #11′
(`bamStruct_lemma_22_2_worldline_Statement'`) as antecedent in place of the false box #11.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: Claim 22.9(a) in the (22.5′) form, from Lemma 22.2 (box #11′).** Source:
l.7575–7586 and its proof l.7597 ("applying Lemma 22.2 to spacetime curves of the form
`t ↦ x(t)`, which have zero `𝓛`-length … The second part follows from the first part via a
limit argument"), with (22.5′) as the proof of Lemma 22.2 gives it (l.7524–7526). *Content:* the
field `claim_22_9a` of `Thm216Witness'` for the identification `S`, with `ℛ*_X`.
*Why true:* for `x ∈ ℛ_t` the curve `γ(σ) = φ_σ⁻¹ φ_t x` lies in `ℛ` (`regular_iff`) and is a
worldline (`worldline`); `Ric = 0` gives `R = 0`, so `Λ = 0` and the radicand is
`1 - 𝒩_x(t - s) ≥ 1` (`𝒩 ≤ 0`). Box #11′ at `ε/2` (`T_∞ + s ≥ ε` gives `ε/2 - s < T_∞`) gives
(22.4) as stated and (22.5′) `|B(x(s), r) ∩ ℛ_s| ≥ c e^𝒩 (t - s)^{n/2}`; `φ_s` maps
`B(x(s), r)` onto `B(φ_t x, r)` and `ℛ_s` onto `ℛ*_X`, isometrically for `g_s`, `g_X`
(`regular_metric`), so the volumes agree. For `x ∈ 𝒳_t ∖ ℛ_t` approximate by `x_k ∈ ℛ_t`
(dense): `d_{W_1}(ν_{x_k;s}, ν_{x;s}) ≤ d_t(x_k, x)`, `𝒩_{x_k}(t - s) → 𝒩_x(t - s)` (Bamler I,
Thm 5.9, passed to the limit), and `B(φ_t x_k, r_k) ⊆ B(φ_t x, r_k + d(x_k, x))` with
`r_k → r`; the open ball at the limit radius is reached after enlarging `C` (both bounds are
monotone in `C` in the right direction), and `e^𝒩 (t - s)^{n/2}` does not involve `r`.
Unlike the unprimed child, no factor `(1 - 𝒩)^{n/2}` appears on the left, so the bound does not
degenerate as `𝒩 → -∞`. -/
def Box216Claim229aStatement' : Prop :=
  BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement' →
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.regSpacetime.IsRicciFlat → ∀ S : Box216Star L,
    ∀ ε > (0 : ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (s t : L.limit.times) (hst : s < t), ENNReal.ofReal (ε - s) ≤ Tinf →
      ∀ x : L.flow.Slice t,
        ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac ((S.Sm.slice s).symm (S.Sm.slice t x)), inferInstance⟩ :
              ProbabilityMeasure (L.flow.Slice s))
            (L.flow.kernelProbability s t hst.le x) ≤
          ENNReal.ofReal (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) *
            Real.sqrt ((t : ℝ) - s)) ∧
        ENNReal.ofReal (c * Real.exp (L.nash t x ((t : ℝ) - s)) *
            ((t : ℝ) - s) ^ ((n : ℝ) / 2)) ≤
          riemannianVolumeMeasure (𝓡 n) S.R S.g (S.ι ⁻¹' ball (S.Sm.slice t x)
            (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s)))

/-- **The corrected witness of Theorem 2.16 from the static identification**, over the
unprimed children and the primed Claim 22.9(a). -/
theorem thm216Witness'_of_star {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    {L : NoncollapsedRFLimit n Y₀ τ₀ Tinf} (hRic : L.regSpacetime.IsRicciFlat)
    (S : Box216Star L)
    (h222' : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement')
    (h229a' : Box216Claim229aStatement') (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : Box216RemovableHeatStatement n) (hExt : Box216RegularExtensionStatement)
    (hLen : Box216LengthSpaceStatement) (h246 : Box216Thm246Statement) :
    Nonempty (Thm216Witness' L) := by
  have hss := S.singularSpaceStructure hRic h229b h229d hMink hRem hExt hLen
  exact ⟨
    { X := S.X
      Sm := S.Sm
      model_unique := fun S' hS' τ hτ h0 => staticModel_measure_eq_of_slice_eq S.Sm S' hS' τ hτ h0
      reg := ⟨S.R, S.g, S.ι, hss⟩
      regular_iff := S.regular_iff
      worldline := S.worldline
      regular_metric := S.regular_metric
      minkowski := hMink L hRic S
      orbifold := h246 L hRic S hss
      claim_22_9a := h229a' h222' L hRic S }⟩

/-- **ConeALE box #1′, `bamStruct_thm_2_16_Statement'`, over named children** (Bamler III,
Thm 2.16 with Thm 2.46 and Claim 22.9(a) in the (22.5′) form). The hypotheses are those of
`bamStruct_thm_2_16_of_children`, with box #11 replaced by box #11′ and the Claim 22.9(a) child
by its primed form. -/
theorem bamStruct_thm_2_16'_of_children
    (hTS : ∀ (n : ℕ) [NeZero n], RowBridgeTimeShiftStatement n)
    (hEnt : ∀ (n : ℕ) [NeZero n], RowBridgeEntropyStatement n)
    (hLim : ∀ (n : ℕ) [NeZero n], RowBridgeLimitStatement n)
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1560Ric : ∀ n : ℕ, Thm1560RicciFlatStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560K : ∀ n : ℕ, Thm1560KernelIdentityStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1527 : ∀ (n : ℕ) [NeZero n], Lem1527Statement.{0, 0} n 4)
    (h1560W : ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 4)
    (hBridgeStar : Box216BridgeStarStatement) (hFinStar : Box216FiniteStarStatement)
    (h222' : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement')
    (h229a' : Box216Claim229aStatement') (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : ∀ (n : ℕ) [NeZero n], Box216RemovableHeatStatement n)
    (hExt : Box216RegularExtensionStatement)
    (hLen : Box216LengthSpaceStatement) (h246 : Box216Thm246Statement) :
    BamStructBoxes.bamStruct_thm_2_16_Statement' := by
  intro n _ Y₀ τ₀ Tinf L hRic
  obtain ⟨S⟩ := box216Star_of_children hTS hEnt hLim hEnergy hFinBridge h1560Ric h1560K h1527
    h1560W h1560S h1560X hcsr hBridgeStar hFinStar L hRic
  obtain ⟨W⟩ :=
    thm216Witness'_of_star hRic S h222' h229a' h229b h229d hMink (hRem n) hExt hLen h246
  exact ⟨W.Sm.isStatic, ⟨W⟩⟩

end RicciFlow.Bamler.Structure
