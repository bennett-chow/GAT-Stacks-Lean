/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLevelSurvivalChildren
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper

/-! # Children of (κ4a): one chart over `(-3/4, -1/2]` through a limit level point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7131 and 7140–7143; Bamler II,
Theorem 9.12 and the flow-box chart of Lemma 9.23. The frozen (κ4a)
`CentredLimitWindowLevelChartStatement` (`CentredLimitWindowLevelSurvivalChildren.lean`) is closed
by `centredLimitWindowLevelChart_of_children` over:

* (κ4a-i) `CentredLimitWindowLevelNbhdSurvivalStatement` (open, the constant-flow content): a
  neighbourhood `U` of `q'` in `c` all of whose points survive, at time `-1/2`, back to every
  time of `(-3/4, -1/2)`, each on some regular chart over `[t, -1/2]`;
* (κ4a-ii) `exists_regularChart_Ioc_of_nbhd_survival` (generic, proved here): the gluing. With
  slice transitions time independent, such a `U` inside a chart `c` with `s` an interior chart
  time gives one regular chart over `(a, s + ε)` through `c(q', s)`: the flow-box chart
  (`RegularChart.flowBox`, Bamler II Lemma 9.23) with carrier the open slice image of `U` and
  times `(a, s + ε)`. Survival up to `s + ε` comes from `c`, back to `t ∈ (a, s)` from the charts
  of (κ4a-i) (`times_subset_survivalTimes` along the restricted charts, whose relative interiors
  contain `(t, s]` since `c(q₁, s)` is a regular point).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-! ## (κ4a-ii): the gluing, generic and proved -/

section Gluing

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A regular-part point read on a regular chart at a relatively open time survives until every
relatively open time of the chart (`times_subset_survivalTimes` along the restricted chart). -/
private theorem wlc_openTimes_subset_survivalTimes (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (φ : F.RegularChart) (b : φ.Carrier) {s : ℝ} (hs : s ∈ φ.openTimes) (y : F.regularPart)
    (hy : (y : F.SpaceTime) = φ.toSpaceTime (b, ⟨s, hs.1⟩)) :
    φ.openTimes ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes y := by
  have hys : (F.regularPartSpacetime hI hIn hcompat).time y = s := by
    change ((y : F.SpaceTime).time : ℝ) = s
    rw [hy]
    rfl
  have hpt := (F.regularPartSpacetime hI hIn hcompat).survivalPoint_time y
  rw [hys] at hpt
  refine (F.regularPartSpacetime hI hIn hcompat).times_subset_survivalTimes
    (φ := φ.toRegularPartChart)
    (show φ.toRegularPartChart ∈ (F.regularPartSpacetime hI hIn hcompat).atlas from ⟨φ, rfl⟩)
    (c := b) (s := s) hs ?_
  rw [hpt]
  exact Subtype.ext hy

/-- **(κ4a-ii) Gluing along survival** (Bamler II Lemma 9.23, the flow-box chart). Let slice
transitions be time independent, `s` an interior time of a regular chart `c`, `a < s`, and `U` an
open set of `c` whose points survive, at time `s`, back to every `t ∈ (a, s)` on some regular
chart over `[t, s]`. Then for `q' ∈ U` there is one regular chart over `(a, s]` (in fact over
`(a, s + ε)`) through `c(q', s)`. -/
theorem exists_regularChart_Ioc_of_nbhd_survival (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hTI : F.TransitionsTimeIndependent) (c : F.RegularChart) {a s : ℝ} (has : a < s)
    (hs : s ∈ interior c.times) (U : Set c.Carrier) (hU : IsOpen U) {q' : c.Carrier}
    (hq'U : q' ∈ U)
    (hsurv : ∀ q₁ ∈ U, ∀ t ∈ Ioo a s, ∃ (c' : F.RegularChart) (b' : c'.Carrier)
      (h₁ : s ∈ c'.times), uIcc t s ⊆ c'.times ∧
        c'.toSpaceTime (b', ⟨s, h₁⟩) = c.toSpaceTime (q₁, ⟨s, interior_subset hs⟩)) :
    ∃ (c'' : F.RegularChart) (b'' : c''.Carrier) (h₁ : s ∈ c''.times),
      Ioc a s ⊆ c''.times ∧
        c''.toSpaceTime (b'', ⟨s, h₁⟩) = c.toSpaceTime (q', ⟨s, interior_subset hs⟩) := by
  have hcompat := RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent hTI
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hs)
  rw [Real.ball_eq_Ioo] at hball
  have hsO : s ∈ c.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)⟩
  have hIooO : Ioo (s - ε) (s + ε) ⊆ c.openTimes := fun t ht =>
    ⟨hball ht, mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hball)⟩
  -- every point of `U` survives on `(a, s + ε)`
  have hsurvU : ∀ q₁ ∈ U, Ioo a (s + ε) ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      ((c.toSliceManifold hsO rfl q₁ : SliceManifold F s c.dim) : F.regularPart) := by
    intro q₁ hq₁ t ht
    by_cases hts : s - ε < t
    · exact wlc_openTimes_subset_survivalTimes hI hIn hcompat c q₁ hsO _ rfl
        (hIooO ⟨hts, ht.2⟩)
    · have hts' : t < s := by linarith [not_lt.1 hts]
      obtain ⟨c', b', h₁, hsub, heq⟩ :=
        hsurv q₁ hq₁ ((a + t) / 2) ⟨by linarith [ht.1], by linarith [ht.1]⟩
      have hs' : s ∈ c'.openTimes :=
        RegularChart.mem_openTimes_of_isRegularPoint c' (b', ⟨s, h₁⟩)
          (heq ▸ c.isRegularPoint (q₁, ⟨s, interior_subset hs⟩) hsO.2)
      have hle : (a + t) / 2 ≤ s := by linarith [ht.1]
      have hsub' : Ioo ((a + t) / 2) s ⊆ c'.times := fun r hr =>
        hsub (by rw [uIcc_of_le hle]; exact Ioo_subset_Icc_self hr)
      have ht' : t ∈ c'.openTimes :=
        ⟨hsub' ⟨by linarith [ht.1], hts'⟩, mem_nhdsWithin_of_mem_nhds
          (mem_of_superset (Ioo_mem_nhds (by linarith [ht.1]) hts') hsub')⟩
      exact wlc_openTimes_subset_survivalTimes hI hIn hcompat c' b' hs' _ heq.symm ht'
  have hJI : Ioo a (s + ε) ⊆ I := fun t ht =>
    (F.regularPartSpacetime hI hIn hcompat).survivalTimes_subset _ (hsurvU q' hq'U ht)
  have hJ : ∀ r ∈ Ioo a (s + ε), Ioo a (s + ε) ∈ 𝓝[I] r := fun r hr =>
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  let S : Opens (SliceManifold F s c.dim) :=
    ⟨c.toSliceManifold hsO rfl '' U, (c.isOpenEmbedding_toSliceManifold hsO rfl).isOpenMap U hU⟩
  have hsurvS : ∀ y ∈ S, Ioo a (s + ε) ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart) := by
    rintro _ ⟨q₁, hq₁, rfl⟩
    exact hsurvU q₁ hq₁
  have hsJ : s ∈ Ioo a (s + ε) := ⟨has, by linarith⟩
  refine ⟨RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurvS,
    ⟨c.toSliceManifold hsO rfl q', q', hq'U, rfl⟩, hsJ, fun t ht => ⟨ht.1, by linarith [ht.2]⟩,
    ?_⟩
  exact RegularChart.toSpaceTime_flowBox_self hI hIn hcompat S ordConnected_Ioo hJI hJ hsurvS hsJ _

end Gluing

/-! ## (κ4a-i): survival of a neighbourhood, open -/

/-- **Child (κ4a-i): a neighbourhood of a limit level point survives through the window**
(Bamler III lines 7131, 7140–7143). The binders of (α3a′). For a level point `q'` of `yinf` in
the component of `q`, in the closure of the linked level points, there is an open `U ∋ q'` in
`c` such that every `q₁ ∈ U` survives, at time `-1/2`, back to every `t ∈ (-3/4, -1/2)`, on some
regular chart over `[t, -1/2]` (the chart may depend on `q₁` and `t`).

*Truth check.* `hsurv` gives this for the level points only; the content is that nearby
non-level points survive too. In the true limit `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²`
(`Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2`): the singular set near the window
is `ℝ²`-invariant and of codimension `≤ 2`, hence empty. With `Rm = 0` the level component
through `q'` is complete (`hfib`) and flows isometrically (`hsurv`) to complete slices
`ℛ'⁰_t × ℝ²`, so the component of `ℛ_{(-3/4,-1/2)}` through the worldline of `q'` is a constant
flat flow; it contains `c(U × {-1/2 - δ})` for a small connected `U ∋ q'` (that set is connected
and meets the worldline of `q'`), and all its points survive the whole window. Counterexample
attempts: singular points `s_t` approaching the worldline of `q'` as `t ↓ -3/4` (they would form
`ℝ²`-invariant, codimension-two singular sets: excluded); a neckpinch at `-3/4` (the window is
open there); cone tips (codimension two: excluded); a finite cover of `ℝ⁴ \ P` as carrier (the
survival is read in spacetime: harmless). Not vacuous (flat `ℝ⁴`: `U = c`). Size: over 400; it
needs the product structure of `ℛ_{(-3/4,-1/2)}` (the constant-flow child (i) of the plan). -/
def CentredLimitWindowLevelNbhdSurvivalStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun n => Lc.chart ((κ ∘ κ') n) x)
          (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS a) x)
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS b) x) =
          if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin 2) → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponent R.flow
        (windowCentrePoint c₀ q₀ hc₀d hc₀t), windowVec yS x = 0 ∧
          WindowFiberLink c hq q'' (x : SliceManifold R.flow (-5 / 8) 4)} →
      ∃ U : Set c.Carrier, IsOpen U ∧ q' ∈ U ∧ ∀ q₁ ∈ U, ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
        ∃ (c' : R.flow.RegularChart) (b' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (b', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)

/-! ## The assembly -/

/-- **(κ4a) over (κ4a-i)**, with the gluing (κ4a-ii) `exists_regularChart_Ioc_of_nbhd_survival`
proved: slice transitions are time independent by `H`-concentration, `-1/2` is an interior
time of `c`, and the neighbourhood of (κ4a-i) glues to one chart over `(-3/4, -1/2]`. -/
theorem centredLimitWindowLevelChart_of_children
    (hi : CentredLimitWindowLevelNbhdSurvivalStatement.{u} E) :
    CentredLimitWindowLevelChartStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift q' hq' hz' hcl'
  obtain ⟨U, hU, hq'U, hsU⟩ := hi hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift q' hq' hz' hcl'
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hI : R.times.OrdConnected := by
    rw [hlim.2.1]
    exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hlim.2.1]
    exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  exact exists_regularChart_Ioc_of_nbhd_survival hI hIn hTI c (by norm_num) hint U hU hq'U hsU

end RicciFlow.Bamler.Structure
