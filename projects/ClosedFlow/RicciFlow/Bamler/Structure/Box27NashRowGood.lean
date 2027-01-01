/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashRowGoodGlue
import RicciFlow.Bamler.Structure.Box27NashFatouRow
import RicciFlow.Bamler.Structure.Box27NashChildren

/-! # `Box27NashRowGoodStatement`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_more_general_F_limit`
(l.670–671), by the proof of `Thm_NN_in_limit` (a) (l.5293–5302) with `μ_i` in place of
`ν_{x'_i}`; Bamler II, Theorem 9.21 (a), (f) in atlas form.

`box27NashRowGood` proves `Box27NashRowGoodStatement`.

Proof. On the pair family, at `s = -τ` (non-terminal in every flow since `-τ < -τ/2`), the good
sets `conjGood_of_setting` for the distinguished conjugate heat flows give `G_k` in the slice of
the support pair of `μ_k` with `μ^{pair}_{k,-τ}(G_kᶜ) ≤ μ_{∞,-τ}(Gᶜ) + ε` and the integrals of
`-log v_k - c` and `-log v_∞ - c` within `ε`. Transport `G_k` to `M_k` by the inclusion
(`map val μ^{pair}_{k,-τ} = μ_{k,-τ}`, `ofConjugateHeatFlowSupport_map_probability`), where the
row integrand is `-log v_k - c` a.e. (`box27NashFatouRowDensity`). On the limit side,
`μ_{∞,-τ}(R_{-τ}ᶜ) = 0` (`final_null`, since `R*` lies in the regular part), so
`finalBaseMeasure = μ_{∞,-τ}`, and on `G ⊆ R_{-τ}` the integrand `finalIntegrand` is
`-log v_∞ - c` a.e. (`ae_finalIntegrand_eq_nonterminalDensity`). The proof does not use
`Thm214Nash` or any consequence of it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **`Box27NashRowGoodStatement`.** See the module docstring. -/
theorem box27NashRowGood : Box27NashRowGoodStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn hnull τ h σ hσ
  set cn : ℝ := (n : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hcn
  have hsm : ∀ o, ¬ IsGreatest (pairFamily L.toSmoothSeq Tinf L.limit o).times (-τ) := by
    intro o hg
    cases o with
    | none => exact absurd (hg.2 h.2.2) (by linarith [h.1])
    | some k =>
      obtain ⟨hmem, hlt⟩ :=
        half_mem_limitTimes (show -τ ∈ limitTimes (L.toSmoothSeq.T k) from hg.1)
      exact absurd (hg.2 hmem) (not_le.2 hlt)
  obtain ⟨ns, hns, hgood⟩ := conjGood_of_setting hS hIn h.2.1 hsm cn hσ
  refine ⟨ns, hns, fun G hGc hGR hGs ε hε => ?_⟩
  set ν := (L.limit.conjugate.probability ⟨-τ, h.2.1⟩ : Measure (L.flow.Slice ⟨-τ, h.2.1⟩))
    with hν
  have hGm : MeasurableSet G := hGc.isClosed.measurableSet
  -- the limit side: `finalBaseMeasure = μ_{∞,-τ}`
  have hRc : ν (regularSlice L.flow ⟨-τ, h.2.1⟩)ᶜ = 0 := by
    have hsub : (regularSlice L.flow ⟨-τ, h.2.1⟩)ᶜ ⊆
        {y | (⟨⟨-τ, h.2.1⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} :=
      fun y hy hys => hy (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
        hS.regularPartsCompatible' _ hys
        ⟨-(τ / 2), L.limit.subset h.2.2, by simp; linarith [h.1]⟩).1
    exact measure_mono_null hsub (L.final_null hS hIn hnull τ h)
  have hbase : L.finalBaseMeasure τ h = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hRc)
  have hlim : (∫ z in G, L.finalIntegrand τ h z ∂L.finalBaseMeasure τ h) =
      ∫ z in G, -Real.log (nonterminalDensity (hS.ordConnected_times none)
        (pairFamily L.toSmoothSeq Tinf L.limit none).conjugate ⟨⟨-τ, h.2.1⟩, z⟩) - cn ∂ν := by
    rw [hbase]
    exact setIntegral_congr_ae hGm (L.ae_finalIntegrand_eq_nonterminalDensity τ h G hGc hGR)
  filter_upwards [hgood G hGc hGs ε hε] with k hk hk'
  obtain ⟨Gk, hGkm, hμ, hI⟩ := hk hk'.2.1
  -- the row side: transport by the inclusion of the support pair
  set i := σ (ns k) with hi
  have hemb := (L.toSmoothSeq.μ i).restrictSupport_measurableEmbedding ⟨-τ, hk'.2.1⟩
  have hmap := ofConjugateHeatFlowSupport_map_probability (L.toSmoothSeq.μ i) ⟨-τ, hk'.2.1⟩
  have hpre : Subtype.val ⁻¹' (Subtype.val '' Gk) = Gk :=
    preimage_image_eq _ Subtype.val_injective
  refine ⟨Subtype.val '' Gk, hemb.measurableSet_image.2 hGkm, ?_, ?_⟩
  · rw [SmoothSeq.rowBaseMeasure, ← hmap, hbase]
    refine (le_of_eq ?_).trans hμ
    refine (hemb.map_apply _ _).trans ?_
    erw [preimage_compl, hpre]
    rfl
  · have hrow := box27NashFatouRowDensity L.toSmoothSeq i τ hk'
    rw [hlim]
    refine (congrArg (fun x => |x - _|) ?_).trans_le hI
    rw [SmoothSeq.rowBaseMeasure, ← hmap]
    refine (hemb.setIntegral_map (E := ℝ) _ _).trans ?_
    erw [hpre]
    exact setIntegral_congr_ae hGkm (hrow.mono fun z hz _ => hz)

end RicciFlow.Bamler.Structure
