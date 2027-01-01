/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevPointedLimit
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionChildren
import RicciFlow.Bamler.Structure.ConeLimitGenConeProof
import RicciFlow.Bamler.Structure.ConeLimitGenConeTimeScaling

/-! # The flat development with a dense cone image

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7183–7298. A sibling split of `weakBckwdsFlatDevelopmentWA_of_children`
(`WeakBckwdsDevChildren.lean`).

**Why.** The children (2) of that split quantify over *every* row-maximal `L`. Row
maximality pins the static part of `L`, not its cone layer: a cone layer whose link is one
component of the genuine link satisfies every field of `SplitConeLimitGen`, and its cone
image misses a sector. So `WeakBckwdsDevNoExpansionConeDenseStatement` is true only through
the conclusion of the lemma. Here child (0) also produces the density of the cone image, from
the genuine cone layer, and (2) takes it as a hypothesis.

**How density is obtained.** Not by the link-volume identity `vol N = 2π e^{W∞}` (which is
not formalized in this generality). The cone layer of the producer is built from the unit
link `{q = 1, y = 0}` and the joint flow of `∇q / 2` and the `∇yₐ`; its image is all of
`{q > 0}` (`UnitLinkManifoldGen.image_coneMap`). And `{q > 0}` is dense
(`SplitStaticLimitGen.dense_radialPotential_pos`): on an open set where `q = 0` (`q ≥ 0`),
`0 = ∇²q = 2 (g - Σ dyₐ²)`, impossible at a nonzero common kernel vector of the `k < n`
covectors `dyₐ`.

* `weakBckwdsDevPointedLimit'`: child (0′), proved.
* `weakBckwdsDevNoExpansion'_of_children`: child (2′) over Curv, Capture and FarLimit.
* `weakBckwdsFlatDevelopmentWA_of_children'`: the parent over (0′), (1), (2′), (3), (4),
  (5); `weakBckwdsFlatDevelopmentWA_of_children''` with (0′) and (2′) filled in.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## `{q > 0}` is dense -/

/-- **`{q > 0}` is dense** in a static split limit with the radial identities, `k < n`. If
`q = 0` on an open set about `p`, then `∇²q(p) = 0`, so `g(v, v) = Σ dyₐ(v)²` at `p`; a
nonzero `v` in the common kernel of the `k < n` covectors `dyₐ` contradicts positivity. -/
theorem SplitStaticLimitGen.dense_radialPotential_pos {n k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t) (hk : k < n)
    (hR : L.HasRadialIdentities) : Dense {x : L.Limit | 0 < L.radialPotential x} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨p, hp⟩
  by_contra hcon
  have hzero : ∀ x ∈ U, L.radialPotential x = 0 := fun x hx =>
    le_antisymm (not_lt.mp fun h => hcon ⟨x, hx, h⟩) (hR x).1
  have hev : L.radialPotential =ᶠ[𝓝 p] (0 : ℝ) • L.radialPotential := by
    filter_upwards [hU.mem_nhds hp] with x hx
    simp [hzero x hx]
  have hH : hessFun L.metric L.radialPotential p = 0 := by
    rw [hessFun_congr L.metric hev, hessFun_smul, zero_smul]
    rfl
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let Λ : TangentSpace (𝓡 n) p →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun a =>
      ((mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (L.coordinate a) p : TangentSpace (𝓡 n) p →L[ℝ] ℝ)).toLinearMap
  have hfin : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (TangentSpace (𝓡 n) p) := by
    rw [Module.finrank_fin_fun]
    change k < Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    rw [finrank_euclideanSpace_fin]
    exact hk
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt hfin)
  have hwa : ∀ a, L.dCoord a p w = 0 := fun a =>
    congrFun (LinearMap.mem_ker (f := Λ).mp hw) a
  have h1 := L.hessFun_radialPotential hR p w w
  rw [hH] at h1
  simp only [hwa, mul_zero, Finset.sum_const_zero, sub_zero] at h1
  have h3 := L.metric.pos p w hw0
  change (0 : ℝ) = _ at h1
  linarith

/-! ## Child (0′): a row-maximal cone limit with dense cone image -/

/-- **Child (0′): a row-maximal cone limit with dense cone image** (Bamler III, lines
7186–7204). As `WeakBckwdsDevPointedLimitStatement`, and the image of `{r > 0}` under the
cone map is dense (the regular slice `C(N) × ℝ^{n-2}` possibly minus its axis). -/
def WeakBckwdsDevPointedLimitStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  WorkingAssumptionStatement.{u} E 2 →
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∃ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal ∧
    Dense (L.cone '' {p | 0 < p.2.1})

/-- **A row-maximal cone limit with dense cone image, pole time zero.** The cone layer is
assembled from the unit link and the joint flow, so its image is `{q > 0}`. -/
theorem rowMaximalConeLimitGen_two_zero' {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (h2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2) (A : ℝ)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows (n - 2) A X δ y)
    (htime : ∀ i, (X i).time = 0)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) :
    ∃ C : SplitConeLimitGen n (n - 2) 1 X y t, C.toSplitStaticLimitGen.IsRowMaximal ∧
      Dense (C.cone '' {p | 0 < p.2.1}) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨L, hL⟩ := rowMaximalStaticSliceGen_two_proved (E := E) n hdim (by omega) (by omega)
    hWA A X δ y hrows htime hself (hrows.kernelSlabPairLimit htime) t hage
  have hR := radialIdentitiesGen_proved (E := E) hdim (by omega) A X δ y hrows hself t hage L
  have hS := rowProperShellsGen_proved (E := E) (Δ := 2) hdim (by omega) (by omega) hWA A X δ
    y hrows htime hself t hage L hL hR
  have hmk : 1 + (n - 2) + 1 = n := by omega
  obtain ⟨Dl⟩ := unitLinkManifoldGen (E := E) (m := 1) hmk X y t L hR hS
  obtain ⟨F⟩ := radialTranslationFlow_of_commutingFlowActionGen (E := E) (m := 1)
    RicciFlow.Analysis.Manifold.FlowPreservesFieldProof.commutingFlowAction hmk X y t L hR hS
  obtain ⟨P, hP⟩ : ∃ P : HessianConeChartGen.{u} n (n - 2) 1 L,
      P.cone '' {p | 0 < p.2.1} = {x | 0 < L.radialPotential x} :=
    ⟨Dl.toHessianConeChartGen F (coneFlowIsometryGen (E := E) hmk X y t L hR Dl F),
      Dl.image_coneMap F⟩
  refine ⟨{ L with
    Link := P.Link
    linkMetric := P.linkMetric
    link_nonempty := P.link_nonempty
    link_curvature := P.link_curvature_of_einstein coneLinkEinsteinGen_one hdim hmk
      (by norm_num)
    link_orientation := fun h =>
      Classical.choice (coneLinkOrientationGen_proved hdim hmk X y t L P h)
    cone := P.cone
    cone_injOn := P.cone_injOn
    cone_isOpen := P.cone_isOpen
    cone_continuousOn := P.cone_continuousOn
    cone_potential := P.cone_potential
    cone_coordinate := P.cone_coordinate
    cone_smooth := P.cone_smooth
    cone_isometry := P.cone_isometry
    cone_measure := coneMeasureGen_proved hdim hmk X y t L P }, hL, ?_⟩
  change Dense (P.cone '' {p | 0 < p.2.1})
  rw [hP]
  exact L.dense_radialPotential_pos (by omega) hR

/-- **A row-maximal cone limit with dense cone image** for split static, selfsimilar rows:
the time normalization of `rowMaximalConeLimitGen_two_zero'`; the cone map is unchanged. -/
theorem rowMaximalConeLimitGen_two' {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (h2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2) (A : ℝ)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows (n - 2) A X δ y)
    (hself : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint)
    (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) :
    ∃ C : SplitConeLimitGen n (n - 2) 1 X y t, C.toSplitStaticLimitGen.IsRowMaximal ∧
      Dense (C.cone '' {p | 0 < p.2.1}) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hslab := hrows.hasRegularKernelSlab
  have hstart : ∀ i, (X i).kernelStart ≤ (X i).time - 1 := fun i => by
    have h1 := hrows.kernel_start i
    have h2 : 4 ≤ (δ i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (hrows.tolerance_pos i)]
      simpa only [one_div] using hrows.tolerance_le i
    simp only [splittingStart, one_pow, mul_one] at h1
    linarith only [h1, h2]
  have hε : ∀ i, δ i ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨hrows.tolerance_pos i, (hrows.tolerance_le i).trans_lt (by norm_num)⟩
  let Z : ℕ → ClosedUnitRicciSource.{u} E := fun i => (X i).timeShift (hslab i)
  let y' : ∀ i, Fin (n - 2) → ℝ → (Z i).data.M → ℝ := fun i =>
    rescaledSplittingCoordinates 1 (X i).time (y i)
  let t' : ℕ → ℝ := fun i => t i - (X i).time
  have hrowsZ : SplitStaticRows (n - 2) A Z δ y' :=
    { tolerance_pos := hrows.tolerance_pos
      tolerance_tendsto := hrows.tolerance_tendsto
      tolerance_le := hrows.tolerance_le
      kernel_start := fun i => by
        change ((X i).timeShift (hslab i)).kernelStart ≤
          splittingStart ((X i).timeShift (hslab i)).time (δ i) 1
        rw [ClosedUnitRicciSource.timeShift_kernelStart, ClosedUnitRicciSource.timeShift_time]
        have h1 := hrows.kernel_start i
        simp only [splittingStart] at h1 ⊢
        linarith only [h1]
      regular := fun i => (X i).timeShift_regular (hslab i)
      entropy := fun i => by
        change -A ≤ ((X i).timeShift (hslab i)).entropy
        rw [(X i).timeShift_entropy (hslab i) (hstart i)]
        exact hrows.entropy i
      split := fun i => (X i).timeShift_split (hslab i) (hε i) (hrows.split i)
      static := fun i => (X i).timeShift_almostStatic (hslab i) (hrows.static i) }
  have hselfZ : ∀ i, IsAlmostSelfsimilar (Z i).data.S (Z i).kernel (Z i).time (δ i) 1
      (Z i).data.basepoint := fun i =>
    (X i).timeShift_selfsimilar (hslab i) (hrows.kernel_start i) (hself i)
  have hageZ : ∀ i, (Z i).time - t' i ∈ Icc (1 : ℝ) 2 := fun i => by
    change (0 : ℝ) - (t i - (X i).time) ∈ Icc (1 : ℝ) 2
    rw [zero_sub, neg_sub]
    exact hage i
  obtain ⟨L, hL, hLd⟩ := rowMaximalConeLimitGen_two_zero' hdim h2 hWA A Z δ y' hrowsZ
    (fun i => rfl) hselfZ t' hageZ
  have hmeas : ∀ i, conjugateKernelMeasure (Z i).data.S.base.metric (Z i).kernel (Z i).time
      (Z i).data.basepoint (t' i) =
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) := fun i =>
    (X i).timeShift_conjugateKernelMeasure (hslab i) (t i) (X i).data.basepoint
  refine ⟨{ L with
    entropy_converges := L.entropy_converges.congr fun i =>
      (X (L.subsequence i)).timeShift_entropy (hslab _) (hstart _)
    age_converges := L.age_converges.congr fun i => by
      change (0 : ℝ) - (t (L.subsequence i) - (X (L.subsequence i)).time) = _
      ring
    metric_converges := fun c hc K hK hKc => by
      obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hK hKc
      refine ⟨η, hη, fun p => ?_⟩
      convert hconv p using 1
      funext i
      exact ((X (L.subsequence i)).timeShift_rowMetricCoord (hslab _) (t _)
        (L.chart i) c).symm
    potential_converges := fun c hc => by
      convert L.potential_converges c hc using 1
      funext i z
      exact ((X (L.subsequence i)).timeShift_kernelPotential (hslab _) (t _) _ _).symm
    coordinate_converges := fun a c hc => by
      convert L.coordinate_converges a c hc using 1
      funext i z
      exact (rescaledSplittingCoordinates_one_sub _ (y _) a (t _) _).symm
    tests := fun h h0 h1 => by
      have hL := L.tests h h0 h1
      simp only [hmeas] at hL
      exact hL }, ⟨hL.1, ?_⟩, hLd⟩
  intro ρ hρ G x hcr hpot
  exact hL.2 ρ hρ G x
    (fun i => (hcr i).trans_eq
      ((X (L.subsequence i)).timeShift_curvatureRadius (hslab _) (t _) (x i)).symm)
    (fun i => ((X (L.subsequence i)).timeShift_kernelPotential (hslab _) (t _) _ _).trans_le
      (hpot i))

/-- **Child (0′), proved.** As `weakBckwdsDevPointedLimit`, over
`rowMaximalConeLimitGen_two'`; shifting the subsequence keeps the cone map. -/
theorem weakBckwdsDevPointedLimit' : WeakBckwdsDevPointedLimitStatement'.{u} E := by
  intro hWA n hdim h2 Y X D ε y U ψ hrows t hage
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hrows.window_tendsto.eventually_ge_atTop 5).and
    (hrows.tolerance_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  let δ : ℕ → ℝ := fun i => max (ε (i + N)) (D (i + N))⁻¹
  have hD5 : ∀ i, 5 ≤ D (i + N) := fun i => (hN (i + N) (by omega)).1
  have hq : ∀ i, ε (i + N) ≤ 1 / 4 := fun i => (hN (i + N) (by omega)).2
  have hDpos : ∀ i, 0 < D (i + N) := fun i => by linarith [hD5 i]
  have hδpos : ∀ i, 0 < δ i := fun i => lt_max_of_lt_left (hrows.tolerance_pos _)
  have hδε : ∀ i, ε (i + N) ≤ δ i := fun i => le_max_left _ _
  have hδD : ∀ i, (δ i)⁻¹ ≤ D (i + N) := fun i =>
    (inv_le_comm₀ (hδpos i) (hDpos i)).2 (le_max_right _ _)
  have hδq : ∀ i, δ i ≤ 1 / 4 := by
    intro i
    have h4 : (D (i + N))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [hD5 i])
    exact max_le (hq i) (by linarith)
  have hδ1 : ∀ i, δ i < 1 := fun i => by linarith [hδq i]
  have hσ : Tendsto (fun i => i + N) atTop atTop := tendsto_add_atTop_nat N
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := (hrows.tolerance_tendsto.comp hσ).max
      (tendsto_inv_atTop_zero.comp (hrows.window_tendsto.comp hσ))
    rw [max_self] at h
    exact h
  have hrows' : SplitStaticRows (n - 2) Y (fun i => X (i + N)) δ (fun i => y (i + N)) :=
    { tolerance_pos := hδpos
      tolerance_tendsto := hδlim
      tolerance_le := hδq
      kernel_start := fun i => by
        simp only [splittingStart, one_pow, mul_one]
        linarith [hδD i, hrows.kernel_start (i + N)]
      regular := fun i => hrows.regular _
      entropy := fun i => hrows.entropy _
      split := fun i => (hrows.split _).restrict_radius (hrows.tolerance_pos _) one_pos le_rfl
        (by simpa only [one_pow, mul_one] using hδε i)
      static := fun i => ((isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).1
        (hrows.static _)).mono (hδε i) (hδ1 i) }
  obtain ⟨C, hC, hCd⟩ := rowMaximalConeLimitGen_two' hdim h2 hWA Y (fun i => X (i + N)) δ
    (fun i => y (i + N)) hrows' (fun i => (hrows.selfsimilar _).mono (hδε i) (hδ1 i))
    (fun i => t (i + N)) (fun i => hage _)
  exact ⟨{ C with
    subsequence := fun i => C.subsequence i + N
    strictMono := fun _ _ hab => Nat.add_lt_add_right (C.strictMono hab) N
    link_orientation := fun o => C.link_orientation fun i => o (i + N) }, hC, hCd⟩

/-- Child (0′) gives child (0). -/
theorem weakBckwdsDevPointedLimit_of_prime (h : WeakBckwdsDevPointedLimitStatement'.{u} E) :
    WeakBckwdsDevPointedLimitStatement.{u} E := by
  intro hWA n hdim h2 Y X D ε y U ψ hrows t hage
  obtain ⟨L, hL, -⟩ := h hWA n hdim h2 Y X D ε y U ψ hrows t hage
  exact ⟨L, hL⟩

/-! ## Child (2′): no expansion, given a dense cone image -/

/-- **Child (2′): Claim `Cl_x_pp_no_expansion` with a dense cone image** (Bamler III, lines
7240–7290). As `WeakBckwdsDevNoExpansionStatement`, for those row-maximal `L` whose cone
image is dense (as produced by child (0′)). -/
def WeakBckwdsDevNoExpansionStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  Dense (L.cone '' {p | 0 < p.2.1}) →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
      x₀ ∈ L.sector θ₀ ∧ Tendsto z atTop (𝓝 x₀) ∧
      (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
        L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η

/-- **Child (2′) over Curv, Capture and FarLimit.** As
`weakBckwdsDevNoExpansion_of_children`, with the density hypothesis in place of the
ConeDense child. -/
theorem weakBckwdsDevNoExpansion'_of_children
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E) :
    WeakBckwdsDevNoExpansionStatement'.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL hdense
  obtain ⟨A₁, h₁⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hb n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₃, h₃⟩ := hd n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨max A₁ (max A₂ A₃), fun A hA R x' hx' => ?_⟩
  have hA₁ : A₁ ≤ A := (le_max_left _ _).trans hA
  have hA₂ : A₂ ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hA₃ : A₃ ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA
  obtain ⟨K, hKc, hKev⟩ := h₂ A hA₂ R x' hx'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hKev
  choose w hwK hw using fun i : ℕ => hN (i + N) (Nat.le_add_left N i)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) L.Limit
  obtain ⟨x₀, -, φ, hφ, hφlim⟩ := hKc.tendsto_subseq hwK
  let ξ : ℕ → ℕ := fun j => φ j + N
  have hξ : StrictMono ξ := fun a b hab => Nat.add_lt_add_right (hφ hab) N
  have hch : ∀ᶠ j in atTop, (w ∘ φ) j ∈ L.domain (ξ j) ∧
      L.chart (ξ j) ((w ∘ φ) j) = x' (L.subsequence (ξ j)) :=
    Eventually.of_forall fun j => hw (φ j)
  obtain ⟨p, hp, hpx⟩ := L.exists_cone_eq_of_mem_closure (hdense x₀)
    (h₃ A hA₃ R x' hx' ξ hξ (w ∘ φ) x₀ hφlim hch)
  refine ⟨ξ, hξ, p.1, x₀, w ∘ φ, ⟨p, ⟨mem_connectedComponent, hp⟩, hpx⟩, hφlim, hch, ?_⟩
  intro η hη
  exact hξ.tendsto_atTop.eventually (h₁ A hA₁ R x' hx' η hη)

/-! ## The closure -/

/-- **`WeakBckwdsFlatDevelopmentWAStatement` over (0′), (1), (2′), (3), (4), (5).** As
`weakBckwdsFlatDevelopmentWA_of_children`, passing the density of (0′) to (2′). -/
theorem weakBckwdsFlatDevelopmentWA_of_children'
    (h0 : WeakBckwdsDevPointedLimitStatement'.{u} E)
    (h1 : WeakBckwdsDevFarPointStatement.{u} E)
    (h2 : WeakBckwdsDevNoExpansionStatement'.{u} E)
    (h3 : WeakBckwdsDevChartsDevelopStatement.{u} E)
    (h4 : WeakBckwdsDevGlueStatement.{u})
    (h5 : WeakBckwdsDevSectorOpenStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E := by
  intro hWA n hdim h2n Y X D ε y U ψ hrows t ht
  obtain ⟨L, hL, hdense⟩ := h0 hWA n hdim h2n Y X D ε y U ψ hrows t ht
  obtain ⟨A₀, hA₀⟩ := h2 n hdim h2n Y X D ε y U ψ hrows t ht L hL hdense
  obtain ⟨R, hR⟩ := h1 n hdim h2n Y X D ε y U ψ hrows t ht A₀
  classical
  let P : ∀ i, (X i).data.M → Prop := fun i q =>
    weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint q ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A₀ q ∧ ∀ j, y i j (X i).time q = 0
  let x' : ∀ i, (X i).data.M := fun i =>
    if h : ∃ q, P i q then h.choose else (X i).data.basepoint
  have hx' : ∀ᶠ i in atTop, P i (x' i) := by
    filter_upwards [hR] with i hi
    change P i (if h : ∃ q, P i q then h.choose else (X i).data.basepoint)
    split
    · next h => exact h.choose_spec
    · next h => exact absurd hi h
  obtain ⟨ξ, hξ, θ₀, x₀, z, hsec, hz, hch, hcurv⟩ := hA₀ A₀ le_rfl R x' hx'
  have hdist : ∀ᶠ i in atTop,
      weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R :=
    hx'.mono fun _ h => h.1
  have hloc := h3 n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch
    hcurv
  obtain ⟨F, hF⟩ := h4 n L.Limit L.metric (L.sector θ₀) (h5 n h2n X y t L θ₀)
    (L.isPreconnected_sector θ₀) x₀ hsec hloc
  exact ⟨L, θ₀, F, hF⟩

/-- **`WeakBckwdsFlatDevelopmentWAStatement` with (0′) and (2′) filled in**: over (1),
Curv, Capture, FarLimit, (3), (4) and (5). -/
theorem weakBckwdsFlatDevelopmentWA_of_children''
    (h1 : WeakBckwdsDevFarPointStatement.{u} E)
    (ha : WeakBckwdsDevNoExpansionCurvStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureStatement.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitStatement.{u} E)
    (h3 : WeakBckwdsDevChartsDevelopStatement.{u} E)
    (h4 : WeakBckwdsDevGlueStatement.{u})
    (h5 : WeakBckwdsDevSectorOpenStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_children' weakBckwdsDevPointedLimit' h1
    (weakBckwdsDevNoExpansion'_of_children ha hb hd) h3 h4 h5

end RicciFlow.Bamler.Structure
