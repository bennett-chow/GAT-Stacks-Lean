/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceGlueIdentifySmoothProof
import RicciFlow.Bamler.Structure.SplitRadialConeStructure

/-! # The guarded age-`a` slice of glued maps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776) and the Claim `eq_tdrrm_q_bound` (lines 5803–5838), used in the proof of
`Prop_eps_reg_codim_2` (lines 5915–5935); Bamler II, Theorems 9.12(a), 9.31 and 9.58.

`CodimTwoRegularSliceConeDataAtAgeCompatStatementGen'` is
`CodimTwoRegularSliceConeDataAtAgeCompatStatementGen` with the extra guard `w < -a` (the age
`-a` is a time of the window `Ioo w 0`). Its only consumer,
`codimTwoConeRadialChartsAtAgeCompatGen_of_children`, uses the window `w = -3 < -a`; the
primed copy `codimTwoConeRadialChartsAtAgeCompatGen_of_children'` discharges the guard.

With the guard, the identification of the slice convergence with the slice of glued maps is
the window case `CodimTwoSliceGlueIdentifyWindowStatementGen''` directly: no regular-embedding
child, no redefinition of the glued maps off the window, no case split.

## Contents

* `CodimTwoRegularSliceConeDataAtAgeCompatStatementGen'` (the guarded statement);
* `codimTwoConeRadialChartsAtAgeCompatGen_of_children'`,
  `codimTwoConeRadialChartsAtAgeCompatGen_closed'` (with `splitRadialConeStructure`);
* `codimTwoRegularSliceConeDataAtAgeCompat_of_window'` (over `Window''`),
  `codimTwoRegularSliceConeDataAtAgeCompat_of_reparam_children'` (over the data, gluing,
  capture, preimage-limit and static-chart children), and
  `codimTwoConeRadialChartsAtAgeCompatGen_of_reparam_children'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (guarded; the regular slice at age `a` as a slice of glued maps).**
`CodimTwoRegularSliceConeDataAtAgeCompatStatementGen` with the extra hypothesis `w < -a`
after `a ∈ Ioo 1 2`: the age is a time of the window. Why true: as the unguarded statement
(Paper II, Theorems 9.31 and 9.58; Bamler III lines 5803–5838, 5915–5926); the guard only
removes the off-window case. -/
def CodimTwoRegularSliceConeDataAtAgeCompatStatementGen' (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (w : ℝ) (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ s : ℕ → ℕ, StrictMono s → ∀ a ∈ Ioo (1 : ℝ) 2, w < -a →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (N : Type u) (_ : TopologicalSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
          (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 n) N)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (s (ψ i))) (-a) g)
          (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
            (fun i => s (ψ i))),
          Nonempty (CodimTwoSliceGlueCompat L D) ∧ Nonempty N ∧
          (∀ ρ : ℝ, 0 < ρ → ∃ K : Set N, IsCompact K ∧ ∀ᶠ i in atTop,
            {x | ENNReal.ofReal ρ ≤
                curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
              (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹} ⊆
              L.chart i '' K) ∧
          ∀ χ : ℕ → ℕ, StrictMono χ →
          ∀ (yinf : Fin (codimTwoSplitDim n) → N → ℝ) (q : N → ℝ),
            L.CoordinateLimit y χ yinf →
            L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
            (∀ z, 0 < q z →
              (∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g q)) ∧
              ∀ j, ∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g (yinf j))) ∧
            (∫⁻ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2))))
              ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g) ≠ ⊤

/-- **Limit-compatible radial cone charts at one age** over the guarded slice-of-glued-maps
child `CodimTwoRegularSliceConeDataAtAgeCompatStatementGen'` and the cone theorem. The window
is `Ioo (-3) 0`, so the guard `-3 < -a` holds since `a < 2`. -/
theorem codimTwoConeRadialChartsAtAgeCompatGen_of_children' {n : ℕ}
    (hA : CodimTwoRegularSliceConeDataAtAgeCompatStatementGen'.{u} E n)
    (hB : SplitRadialConeStructureStatement.{u} n) :
    CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  by_cases hn : n ≤ 1
  · exact ((X 0).not_finrank_le_one hE hn).elim
  have h2 : 2 ≤ n := by omega
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ (-3)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L, D, ⟨P⟩, hNe, hcap, hdata⟩ :=
    hA hE Y X y δ htol hδ hsplit hst hss φ R C hRC (-3) M hlt hS hI hIn hcompat s hs a ha
      (by linarith [ha.2])
  have hφ' : StrictMono fun i => φ (s (ψ₁ i)) := (hRC.1.comp hs).comp hψ₁
  have ht : -a < 0 := by linarith [ha.1]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨ψ₂, hψ₂, yinf, hyinf, hgram, hhess, -⟩ :=
    limitFromStrongSplitting (k := codimTwoSplitDim n) (by rw [hE]; exact h2) Y
      (fun i => (X i).toLimitRow) y htol hsplit _ hφ' (-a) ht n N g hE.symm L
  obtain ⟨ψ₃, hψ₃, q, hq, henergy, hqhess⟩ :=
    codimTwoAlmostConeSliceAlong hE htol hδ hsplit hst hss hφ' ha L hψ₂ hyinf
  have hχ : StrictMono (ψ₂ ∘ ψ₃) := hψ₂.comp hψ₃
  have hyχ := hyinf.comp hψ₃
  obtain ⟨hcomplete, hvol⟩ := hdata (ψ₂ ∘ ψ₃) hχ yinf q hyχ hq
  have hc : 0 < (4 * a)⁻¹ := by have := ha.1; positivity
  obtain ⟨Link, hfin, hne, Θ, hΘs, hΘi, hΘg, hΘq, hΘy, hΘsurj⟩ :=
    hB h2 N g yinf q hyinf.1 hq.1 hgram hhess henergy hqhess hcomplete _ hc hvol hNe
  let : Fintype Link := Fintype.ofFinite Link
  let G : CodimTwoSliceConeLimitGen X y (fun i => φ (s (ψ₁ (ψ₂ (ψ₃ i))))) Link a :=
    { Carrier := N
      metric := g
      conv := L.subseq hχ
      coord := yinf
      coord_smooth := hyinf.1
      coord_converges := fun j c hc => by
        simp only [sub_eq_add_neg]
        exact hyχ.2 j c hc
      radialLimit := q
      radialLimit_smooth := hq.1
      radial_converges := fun c hc => by
        simp only [sub_eq_add_neg]
        exact hq.2 c hc
      cone := Θ
      cone_smooth := hΘs
      cone_injOn := hΘi
      cone_isometry := hΘg
      cone_radial := hΘq
      cone_coord := hΘy
      capture := fun ρ hρ => sliceConeCapture L hχ (fun j => (hyinf.1 j).continuous) hq hcap
        hΘq hΘy hΘsurj ρ hρ }
  have hσ : StrictMono fun i => φ (s (ψ₁ (ψ₂ (ψ₃ i)))) := hφ'.comp hχ
  refine ⟨fun i => ψ₁ (ψ₂ (ψ₃ i)), hψ₁.comp hχ, Link, inferInstance, hne,
    G.toAgeCharts hσ htol hsplit ha, ⟨?_⟩⟩
  exact
    { w := -3
      w_lt := by norm_num
      M := M
      shiftStart_lt := hlt
      setting := hS
      hI := hI
      hIn := hIn
      hcompat := hcompat
      maps := D.subseq hχ
      cone := fun b z => P.incl (Θ b z)
      chart_eq := fun i b z _ => P.chart_eq _ _
      patch := fun b z hz => by
        obtain ⟨c, c', hc', hcI, W, V, θ, hW, hxW, hV, hVt, hθs, hθV, hθe⟩ := P.patch (Θ b z)
        refine ⟨c, c', hc', hcI, {z' | 0 < z'.1} ∩ Θ b ⁻¹' W, V, θ ∘ Θ b,
          (hΘs b).continuousOn.isOpen_inter_preimage
            (CodimTwoSliceConeLimitGen.isOpen_halfSpace _) hW,
          ⟨hz, hxW⟩, inter_subset_left, hV, hVt, ?_, fun z' hz' => hθV hz'.2,
          fun z' hz' => hθe _ hz'.2, ?_⟩
        · exact contMDiffOn_iff_contDiffOn.mp
            (hθs.comp ((hΘs b).mono inter_subset_left) fun z' hz' => hz'.2)
        · intro v _ t htI h
          refine mem_limitRowStar_of_mem_regularPart htol hZ hS hI hIn hcompat
            (regularChart_toSpaceTime_mem_regularPart c _ (hcI htI) h) ?_
          exact (show t ∈ Ioo (-3 : ℝ) 0 from ⟨by linarith [htI.1], by linarith [htI.2]⟩) }

/-- **The guarded regular slice at one age as a slice of glued maps**, over the data child,
the gluing child of Theorem 9.31, the smooth-transfer window identification and the static
extension child. The guard `w < -a` feeds the window case directly. -/
theorem codimTwoRegularSliceConeDataAtAgeCompat_of_window' {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hW : CodimTwoSliceGlueIdentifyWindowStatementGen''.{u} E n)
    (hExt : CodimTwoRegularChartStaticExtendStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeCompatStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat s hs a ha hwa
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L₁, hNe, hcap, hdata⟩ :=
    hData hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  obtain ⟨ns, hns, ⟨D₀⟩⟩ := hG Y (fun i => (X i).toLimitRow) htol φ R C hZ w M hlt hS hI hIn
    hcompat (fun i => s (ψ₁ i)) (hs.comp hψ₁)
  obtain ⟨ψ₂, hψ₂, D, ι, L, -, hchart, hread, hcapT, hlimT⟩ :=
    hW hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat
      (fun i => s (ψ₁ (ns i))) ((hs.comp hψ₁).comp hns) a ha N g (L₁.subseq hns) D₀ hwa
  have P : CodimTwoSliceGlueCompat L D :=
    { incl := ι
      chart_eq := hchart
      patch := fun x => by
        obtain ⟨c, c', hc', hint, W, V, θ, hW, hxW, hV, hVt, hθs, hθV, hθe⟩ := hread x
        obtain ⟨h0, -⟩ := hθe x hxW
        obtain ⟨c₂, c₂', hc₂', hI2, V₀, V₂, τ, hV₀, hv₀, -, hV₂, hV₂t, hτ, hτV, hτe⟩ :=
          hExt hE Y X y δ htol hδ hsplit hst hss φ R C hRC a ha c c' hc' h0 hint (θ x)
            (hVt (hθV hxW))
        refine ⟨c₂, c₂', hc₂', hI2, W ∩ θ ⁻¹' V₀, V₂, τ ∘ θ,
          hθs.continuousOn.isOpen_inter_preimage hW hV₀, ⟨hxW, hv₀⟩, hV₂, hV₂t, ?_,
          fun x' hx' => hτV hx'.2, fun x' hx' => ?_⟩
        · exact (contMDiffOn_iff_contDiffOn.mpr hτ).comp (hθs.mono inter_subset_left)
            fun x' hx' => hx'.2
        · obtain ⟨_, he⟩ := hθe x' hx'.1
          obtain ⟨h₂, he₂⟩ := hτe (θ x') hx'.2
          exact ⟨h₂, he.trans he₂⟩ }
  refine ⟨fun i => ψ₁ (ns (ψ₂ i)), (hψ₁.comp hns).comp hψ₂, N, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, g, L, D, ⟨P⟩, hNe, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨K, hK, hev⟩ := hcap ρ hρ
    obtain ⟨K', hK', hev'⟩ := hcapT K hK
    refine ⟨K', hK', ?_⟩
    have hmono : StrictMono fun i => ns (ψ₂ i) := hns.comp hψ₂
    filter_upwards [hmono.tendsto_atTop.eventually hev, hev'] with i hi hi'
    exact hi.trans hi'
  · intro χ hχ yinf q hy hq
    have hsm := eventually_coord_radial_contMDiff (σ := fun i => i) strictMono_id htol hsplit ha
    have hsmy : ∀ j, ∀ᶠ i in atTop,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i j ((X i).T + -a)) := fun j =>
      hsm.mono fun i hi => by rw [← sub_eq_add_neg]; exact hi.1 j
    have hsmq : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        ((X i).toLimitRow.radial (y i) ((X i).T + -a)) :=
      hsm.mono fun i hi => by rw [← sub_eq_add_neg]; exact hi.2
    have hχ' : StrictMono fun i => ns (ψ₂ (χ i)) := (hns.comp hψ₂).comp hχ
    have hq' := hlimT (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q hχ hsmq hq
    refine hdata (fun i => ns (ψ₂ (χ i))) hχ' yinf q ⟨hy.1, fun j c hc => ?_⟩ hq'
    have hf : L.FunctionLimit (fun i => y i j ((X i).T + -a)) χ (yinf j) := ⟨hy.1 j, hy.2 j⟩
    exact (hlimT (fun i => y i j ((X i).T + -a)) χ (yinf j) hχ (hsmy j) hf).2 c hc

/-- **The guarded regular slice at one age** over the data and gluing children, the capture
and preimage-limit children of the reparametrization, and the pointwise static-chart child
(`codimTwoRegularChartStaticExtend_of_static`). -/
theorem codimTwoRegularSliceConeDataAtAgeCompat_of_reparam_children' {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hCap : CodimTwoSliceWindowCaptureStatementGen.{u} E n)
    (hPre : CodimTwoSliceWindowPreimageLimitStatementGen.{u} E n)
    (hStat : CodimTwoRegularPointStaticChartStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeCompatStatementGen'.{u} E n :=
  codimTwoRegularSliceConeDataAtAgeCompat_of_window' hData hG
    (codimTwoSliceGlueIdentifyWindow_of_limitEmbed''
      (codimTwoSliceWindowLimitEmbed_of_reparam_children'' hCap hPre))
    (codimTwoRegularChartStaticExtend_of_static hStat)

/-- **Limit-compatible radial cone charts at one age** with the cone theorem proved
(`splitRadialConeStructure`), over the guarded child. -/
theorem codimTwoConeRadialChartsAtAgeCompatGen_closed' {n : ℕ}
    (hA : CodimTwoRegularSliceConeDataAtAgeCompatStatementGen'.{u} E n) :
    CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n :=
  codimTwoConeRadialChartsAtAgeCompatGen_of_children' hA (splitRadialConeStructure n)

/-- **Limit-compatible radial cone charts at one age** over the data, gluing, capture,
preimage-limit and static-chart children. -/
theorem codimTwoConeRadialChartsAtAgeCompatGen_of_reparam_children' {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hCap : CodimTwoSliceWindowCaptureStatementGen.{u} E n)
    (hPre : CodimTwoSliceWindowPreimageLimitStatementGen.{u} E n)
    (hStat : CodimTwoRegularPointStaticChartStatementGen.{u} E n) :
    CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n :=
  codimTwoConeRadialChartsAtAgeCompatGen_closed'
    (codimTwoRegularSliceConeDataAtAgeCompat_of_reparam_children' hData hG hCap hPre hStat)

end RicciFlow.Bamler.Structure
