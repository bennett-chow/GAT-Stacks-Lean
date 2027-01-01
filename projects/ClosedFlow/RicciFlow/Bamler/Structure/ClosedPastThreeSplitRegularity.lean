/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.EpsRegCodimTwo
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo
import RicciFlow.Analysis.Heat.Evolving.KernelOverlapUniqueness
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Bamler.Structure.StrongSplittingScaling
import RicciFlow.Bamler.Regularity.EntropyRegularityScaling

/-! # Prop 16.1 in the closed-past receiver frame

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition
`Prop_eps_reg_codim_2` (line 5862) and the Corollary after it (line 5873).

`ClosedPastThreeSplitUnitRegularityStatement E N` has exactly the binders of the
Geometrization4D receiver `ClosedPastThreeSplitUnitRegularity`
(`VolumeDichotomy/ClosedPastRadiusMomentThreeSplit.lean`): a model space `E` of
dimension four, a fixed closed connected manifold `N`, an analytic solution
(`IsSolutionOn`) on an order-connected domain, a kernel supplied only on the slab
`[a, T]`, and the conclusion `r_Rm ≥ η / 2` at unit scale.

The proof of Prop 16.1 itself is `canonicalCodimTwoRegularity_of_children`
(`EpsRegCodimTwo.lean`), in the canonical frame: model
`EuclideanSpace ℝ (Fin n)`, the flow law `IsRicciFlowOn` on the whole domain and
the full kernel on the whole domain. This file bridges the two frames.

* `NativeCodimTwoRegularity E`: the canonical statement with model `E`.
* `nativeCodimTwoRegularity_euclidean`: canonical gives native for `E = ℝⁿ`.
* Child `CodimTwoModelTransportStatement`: canonical gives native for any `E` of
  the same dimension (transport along a linear isometry `E ≃ ℝⁿ`).
* Child `PoleRicciFlowExtensionStatement`: an analytic solution is a Ricci flow,
  in the sense of `IsRicciFlowOn` (smooth local extension in time), on the part of
  its domain after any domain time. `IsSolutionOn` gives time smoothness only on
  `D.regular`; at a non-regular final time this is Hamilton's extension theorem.
* `nativeCodimTwo_slab_bound` (proved): the native statement and the pole child
  give Prop 16.1 for analytic solutions with a slab kernel. The domain is cut just
  before the splitting window, the full kernel is constructed there, and the
  slab kernel, Nash entropy, splitting and curvature radius are transferred.
* `closedPastThreeSplitUnitRegularity_of_native`, `epsRegCodimTwoDomain_of_native`,
  `workingAssumptionTwo_of_native` (proved), and their `_of_children` forms over
  the two open geometric children of Prop 16.1.
* `codimTwoScaleNormalization` (proved): the child `CodimTwoScaleNormalizationStatement`
  of `EpsRegCodimTwo.lean` (parabolic rescaling about the pole).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal Topology
universe u uE uN
namespace RicciFlow.Bamler.Structure

/-! ## The receiver statement -/

/-- Bamler III, `Prop_eps_reg_codim_2` (line 5862), at dimension four and unit scale,
with exactly the binders of the receiver's `ClosedPastThreeSplitUnitRegularity`. -/
def ClosedPastThreeSplitUnitRegularityStatement (E : Type uE) (N : Type uN)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] : Prop :=
  ∀ [CompactSpace N] [ConnectedSpace N], Module.finrank ℝ E = 4 → ∀ A : ℝ, 0 ≤ A →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc (0:ℝ) η₀, ∀ {D : RealTimeInterval}
      (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D), IsSolutionOn S →
      D.carrier.OrdConnected → interior D.carrier ⊆ D.regular →
      ∀ (K : KernelFunction N) (a T : ℝ) (p : N),
        Icc (splittingStart T η 1) T ⊆ D.carrier →
        a ≤ splittingStart T η 1 → IsEvolvingHeatKernel S.base.metric a T K →
        -A ≤ pointedNashEntropy S.base.metric K (T-1) T p →
        IsStronglySplit S.base.metric K T η 1 p 3 →
        ENNReal.ofReal (η/2) ≤ curvatureRadius S p T

/-! ## The native frame and its children -/

section Native
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `CanonicalCodimTwoRegularity` with the model space `E` in place of `ℝⁿ`. -/
def NativeCodimTwoRegularity (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∀ Y : ℝ, ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T r : ℝ), 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        IsStronglySplit S.base.metric K T ε r p ((Module.finrank ℝ E : ℤ) - 1) →
        ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T

/-- **Child (model transport).** Prop 16.1 in the canonical model `ℝⁿ` gives it for
every model space of dimension `n`. Source: none needed; every construction in the
statement (metric, Levi-Civita curvature, heat kernel, Nash entropy, gradients,
Laplacian, volume, distance) is invariant under the linear isometry `E ≃ ℝⁿ`
applied to the charts. -/
def CodimTwoModelTransportStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → CanonicalCodimTwoRegularity.{u} n → NativeCodimTwoRegularity.{u} E

/-- **Child (Ricci flow up to the final time).** An analytic solution on an
order-connected domain whose interior times are regular is a Ricci flow, in the
sense of `IsRicciFlowOn` (smooth local extension in time), on the part of the domain
strictly after any of its times. Every such time but a final one is regular; at a
final time `b`, the curvature is continuous up to `b` on a closed manifold, so
the flow extends smoothly past `b` (Hamilton), and the extension agrees with `g(b)`
by continuity of the metric. -/
def PoleRicciFlowExtensionStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (D : RealTimeInterval)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D), IsSolutionOn S →
    OrdConnected D.carrier → interior D.carrier ⊆ D.regular → ∀ c ∈ D.carrier,
    RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric (D.carrier ∩ Ioi c)

/-- In the canonical model the native statement is the canonical one. -/
theorem nativeCodimTwoRegularity_euclidean (n : ℕ) (h : CanonicalCodimTwoRegularity.{u} n) :
    NativeCodimTwoRegularity.{u} (EuclideanSpace ℝ (Fin n)) := by
  intro Y
  obtain ⟨ε, hε, H⟩ := h Y
  refine ⟨ε, hε, fun M _ _ _ _ _ D S hD hreg hflow K hK p T r hr hwin hN hsplit => ?_⟩
  rw [finrank_euclideanSpace_fin] at hsplit
  exact H M D S hD hreg hflow K hK p T r hr hwin hN hsplit

end Native

/-! ## Scale normalization (the first line of the proof of Prop 16.1) -/

/-- **Child `CodimTwoScaleNormalizationStatement` filled.** Proof of
`Prop_eps_reg_codim_2`, first line ("we may assume that `t₀ = 0` and `r = 1`"):
parabolic rescaling by `r⁻²` about the pole preserves the Ricci flow, the full
kernel, the splitting window, the Nash entropy and strong splitting, and
multiplies `r_Rm` by `r⁻¹`. -/
theorem codimTwoScaleNormalization (n : ℕ) : CodimTwoScaleNormalizationStatement.{u} n := by
  intro hunit Y
  obtain ⟨ε, hε, H⟩ := hunit Y
  refine ⟨ε, hε, ?_⟩
  intro M _ _ _ _ _ D S hD hreg hflow K hK p T r hr hwin hN hsplit
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  let c := (r ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr hr2
  have hstart : splittingStart T ε r < T :=
    (splitting_time_order hε.1 hε.2 hr).1.trans (splitting_time_order hε.1 hε.2 hr).2
  have hTD : T ∈ D.carrier := hwin ⟨hstart.le, le_rfl⟩
  have hinv : 1 < ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2
  have hslab : Icc (T - r ^ 2) T ⊆ D.carrier := by
    refine (Icc_subset_Icc ?_ le_rfl).trans hwin
    simp only [splittingStart]
    nlinarith
  have hlt : T - r ^ 2 < T := by linarith
  let Shat := parabolicSolution S T c hc hTD
  let Khat := rescaledKernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K c T
  have hKhat : IsEvolvingHeatKernelOn Shat.base.metric (parabolicInterval D T c hTD).carrier
      Khat :=
    hK.parabolic_rescale hflow.metric_local_extension c hc T
  have hflowhat : RicciFlow.Geometry.Flow.IsRicciFlowOn Shat.base.metric
      (parabolicInterval D T c hTD).carrier :=
    hflow.parabolic c hc T
  have hcr : c * r ^ 2 = 1 := inv_mul_cancel₀ hr2.ne'
  have h0 : c * (T - T) = 0 := by ring
  have h1 : c * (T - r ^ 2 - T) = 0 - 1 := by linear_combination -hcr
  have hsqrt : Real.sqrt c * r = 1 := by
    rw [Real.sqrt_inv, Real.sqrt_sq hr.le, inv_mul_cancel₀ hr.ne']
  have hwinhat : Icc (splittingStart 0 ε 1) 0 ⊆ (parabolicInterval D T c hTD).carrier := by
    apply parabolicInterval_Icc_subset_carrier T c hc hTD
    have hs : T + splittingStart 0 ε 1 / c = splittingStart T ε r := by
      simp only [splittingStart, c, one_pow, mul_one, zero_sub, div_inv_eq_mul]
      ring
    rw [hs, zero_div, add_zero]
    exact hwin
  have hentropy : pointedNashEntropy Shat.base.metric Khat (0 - 1) 0 p =
      pointedNashEntropy S.base.metric K (T - r ^ 2) T p := by
    have h := pointedNashEntropy_parabolic_rescale (hK (T - r ^ 2) T hlt hslab) le_rfl hlt
      le_rfl c hc T p
    rw [h0, h1] at h
    exact h
  have hsplithat : IsStronglySplit Shat.base.metric Khat 0 ε 1 p ((n : ℤ) - 1) := by
    have h := hsplit.rescaled hc T hε hr
    rw [h0, hsqrt] at h
    exact h
  have hb := H M (parabolicInterval D T c hTD) Shat
    (parabolicInterval_ordConnected hD T c hc hTD)
    (parabolicInterval_interior_subset_regular hreg T c hc hTD) hflowhat Khat hKhat p 0
    hwinhat (by rw [hentropy]; exact hN) hsplithat
  have hradius : curvatureRadius Shat p 0 =
      ENNReal.ofReal (Real.sqrt c) * curvatureRadius S p T := by
    rw [curvatureRadius_parabolicSolution]
    simp only [parabolicTime, zero_div, add_zero]
  rw [hradius] at hb
  calc ENNReal.ofReal (ε * r) = ENNReal.ofReal r * ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hr.le, mul_comm]
    _ ≤ ENNReal.ofReal r * (ENNReal.ofReal (Real.sqrt c) * curvatureRadius S p T) :=
        mul_le_mul_right hb _
    _ = curvatureRadius S p T := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_comm r, hsqrt, ENNReal.ofReal_one,
          one_mul]

/-- **Prop 16.1 in the canonical frame over its two geometric children**; the scale
normalization child is filled. -/
theorem canonicalCodimTwoRegularity_of_geometric_children {n : ℕ}
    (hStatic : CodimTwoAlmostStaticStatement.{u} n)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} n) :
    CanonicalCodimTwoRegularity.{u} n :=
  canonicalCodimTwoRegularity_of_children (codimTwoScaleNormalization n) hStatic hCone

/-! ## Transfer lemmas -/

section Transfer
variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Strong splitting only sees the pole rows of the kernel on the splitting band. -/
theorem IsStronglySplit.of_kernel_row_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K L : KernelFunction M}
    {T ε r : ℝ} {p : M} {k : ℤ} (h : IsStronglySplit g K T ε r p k)
    (hrow : ∀ s ∈ Icc (splittingStart T ε r) (splittingEnd T ε r), ∀ y,
      K p T y s = L p T y s) :
    IsStronglySplit g L T ε r p k := by
  obtain ⟨y, hy⟩ := h
  have hμ : ∀ s ∈ Icc (splittingStart T ε r) (splittingEnd T ε r),
      conjugateKernelMeasure g L T p s = conjugateKernelMeasure g K T p s := fun s hs =>
    (conjugateKernelMeasure_eq_of_kernel_row_eq g (hrow s hs)).symm
  refine ⟨y, ⟨hy.smooth, hy.heat, fun i j => ?_, fun i t ht => ?_⟩⟩
  · have hEq : splittingGramError g L T ε r p y i j = splittingGramError g K T ε r p y i j := by
      unfold splittingGramError
      congr 1
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc ?_
      intro t ht
      simp only [hμ t ht]
    rw [hEq]
    exact hy.gram i j
  · rw [hμ t ht]
    exact hy.mean i t ht

end Transfer

/-- A lower radius bound on a smaller time set gives the same bound on a larger one
when the two agree on the relevant two-sided time window. -/
theorem parabolicBoundRadius_le_of_window {X : Type*} {d : ℝ → X → X → ℝ≥0∞}
    {F : ℝ → X → ℝ} {I J : Set ℝ} {x : X} {t ρ : ℝ}
    (hcut : ∀ s ∈ I, |s - t| ≤ ρ ^ 2 → s ∈ J)
    (h : ENNReal.ofReal ρ ≤ parabolicBoundRadius d F J x t) :
    ENNReal.ofReal ρ ≤ parabolicBoundRadius d F I x t := by
  refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
  have hzt : z ≠ ⊤ := ne_top_of_lt hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact bot_le
  have hσ : 0 < z.toReal := ENNReal.toReal_pos hz0 hzt
  have hzσ : z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hzt).symm
  have hσρ : z.toReal < ρ := by
    rw [hzσ] at hz
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hσ.le).mp hz
  have hJσ : IsParabolicBoundRadius d F J x t z.toReal :=
    isParabolicBoundRadius_of_lt hσ ((hzσ ▸ hz).trans_le h)
  have hIσ : IsParabolicBoundRadius d F I x t z.toReal := by
    refine ⟨hσ, fun s hs hst y hy => hJσ.2 s (hcut s hs (hst.trans ?_)) hst y hy⟩
    exact pow_le_pow_left₀ hσ.le hσρ.le 2
  rw [hzσ]
  exact hIσ.le_radius

/-- The part of a time domain strictly after `c`, with the same regular times there. -/
def codimTwoCutDomain (D : RealTimeInterval) (c T : ℝ) (hT : T ∈ D.carrier)
    (hcT : c < T) : RealTimeInterval where
  carrier := D.carrier ∩ Ioi c
  regular := D.regular ∩ Ioi c
  initial := T
  initial_mem := ⟨hT, hcT⟩
  regular_subset := inter_subset_inter_left _ D.regular_subset
  regular_isOpen := D.regular_isOpen.inter isOpen_Ioi
  regular_mem_nhds := fun ht => inter_mem (D.regular_mem_nhds ht.1) (Ioi_mem_nhds ht.2)

/-! ## The native frame gives Prop 16.1 for analytic solutions with slab kernels -/

section Slab
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Prop 16.1 for analytic solutions with a slab kernel**, from the native frame
and the pole child, at every scale and every tolerance below the threshold. -/
theorem nativeCodimTwo_slab_bound [NeZero (Module.finrank ℝ E)]
    (hnat : NativeCodimTwoRegularity.{u} E) (hB : PoleRicciFlowExtensionStatement.{u} E)
    (Y : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M] (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D), IsSolutionOn S →
        OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
        ∀ (K : KernelFunction M) (a T r : ℝ) (p : M), 0 < r →
          Icc (splittingStart T ε r) T ⊆ D.carrier → a ≤ splittingStart T ε r →
          IsEvolvingHeatKernel S.base.metric a T K →
          -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
          IsStronglySplit S.base.metric K T ε r p ((Module.finrank ℝ E : ℤ) - 1) →
          ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T := by
  obtain ⟨ε₁, hε₁, H⟩ := hnat Y
  refine ⟨ε₁ / 2, by linarith [hε₁.1], ?_⟩
  intro ε hε M _ _ _ _ _ _ D S hS hD hreg K a T r p hr hwin ha hK hN hsplit
  have hε0 : 0 < ε := hε.1
  have hεε₁ : ε < ε₁ := by linarith [hε.2, hε₁.1]
  have hε1 : ε < 1 := hεε₁.trans hε₁.2
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hinv : ε₁⁻¹ < ε⁻¹ := (inv_lt_inv₀ hε₁.1 hε0).mpr hεε₁
  have hinv₁ : 1 < ε₁⁻¹ := (one_lt_inv₀ hε₁.1).mpr hε₁.2
  set c := splittingStart T ε r with hc
  set c₁ := splittingStart T ε₁ r with hc₁
  have hcc₁ : c < c₁ := by
    simp only [hc, hc₁, splittingStart]
    nlinarith
  have hc₁T : c₁ < T :=
    (splitting_time_order hε₁.1 hε₁.2 hr).1.trans (splitting_time_order hε₁.1 hε₁.2 hr).2
  have hcT : c < T := hcc₁.trans hc₁T
  have hTD : T ∈ D.carrier := hwin ⟨hcT.le, le_rfl⟩
  have hcD : c ∈ D.carrier := hwin ⟨le_rfl, hcT.le⟩
  let D' := codimTwoCutDomain D c T hTD hcT
  let S' : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D' := ⟨S.base⟩
  have hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric (D.carrier ∩ Ioi c) :=
    hB M D S hS hD hreg c hcD
  have hD' : OrdConnected (D.carrier ∩ Ioi c) := hD.inter ordConnected_Ioi
  have hreg' : interior (D.carrier ∩ Ioi c) ⊆ D.regular ∩ Ioi c := by
    rw [interior_inter, isOpen_Ioi.interior_eq]
    exact inter_subset_inter_left _ hreg
  let K' : KernelFunction M := intervalHeatKernel S.base.metric hD' hflow.metric_local_extension
  have hK' : IsEvolvingHeatKernelOn S.base.metric (D.carrier ∩ Ioi c) K' :=
    isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric hD' hflow.metric_local_extension
  have hwin₁ : Icc c₁ T ⊆ D.carrier ∩ Ioi c := fun s hs =>
    ⟨hwin ⟨hcc₁.le.trans hs.1, hs.2⟩, hcc₁.trans_le hs.1⟩
  have hK'slab : IsEvolvingHeatKernel S.base.metric c₁ T K' := hK' c₁ T hc₁T hwin₁
  have hrow : ∀ s, c₁ ≤ s → s < T → ∀ y, K p T y s = K' p T y s := fun s hs hsT y =>
    hK.eqOn_overlap hK'slab (x := ((T, p), (s, y)))
      ⟨max_le ((ha.trans hcc₁.le).trans hs) hs, hsT, le_min le_rfl le_rfl⟩
  have hc₁r : c₁ ≤ T - r ^ 2 := by
    simp only [hc₁, splittingStart]
    nlinarith
  have hN' : -Y ≤ pointedNashEntropy S.base.metric K' (T - r ^ 2) T p := by
    rw [← pointedNashEntropy_eq_of_kernel_row_eq S.base.metric
      (hrow (T - r ^ 2) hc₁r (by linarith))]
    exact hN
  have hsplit' : IsStronglySplit S.base.metric K' T ε₁ r p
      ((Module.finrank ℝ E : ℤ) - 1) := by
    refine (hsplit.mono hε0 hεε₁.le).of_kernel_row_eq fun s hs y => hrow s hs.1 ?_ y
    exact hs.2.trans_lt (splitting_time_order hε₁.1 hε₁.2 hr).2
  have hb : ENNReal.ofReal (ε₁ * r) ≤ curvatureRadius S' p T :=
    H M D' S' hD' hreg' hflow K' hK' p T r hr hwin₁ hN' hsplit'
  have hb' : ENNReal.ofReal (ε₁ * r) ≤ curvatureRadius S p T := by
    unfold curvatureRadius at hb ⊢
    refine parabolicBoundRadius_le_of_window (J := D.carrier ∩ Ioi c) ?_ hb
    intro s hs hst
    refine ⟨hs, ?_⟩
    have h1 : T - (ε₁ * r) ^ 2 ≤ s := by linarith [(abs_le.mp hst).1]
    have h2 : c < T - (ε₁ * r) ^ 2 := by
      simp only [hc, splittingStart]
      have hε₁sq : ε₁ ^ 2 < 1 := by nlinarith [hε₁.1, hε₁.2]
      nlinarith
    exact h2.trans_le h1
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hεε₁.le hr.le)).trans hb'

/-- **Prop 16.1 in the receiver frame**, from the native frame and the pole child. -/
theorem closedPastThreeSplitUnitRegularity_of_native {N : Type u} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (hnat : Module.finrank ℝ E = 4 → NativeCodimTwoRegularity.{u} E)
    (hB : PoleRicciFlowExtensionStatement.{u} E) :
    ClosedPastThreeSplitUnitRegularityStatement E N := by
  intro _ _ hdim A _
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨ε₀, hε₀, H⟩ := nativeCodimTwo_slab_bound (hnat hdim) hB A
  refine ⟨ε₀, hε₀, fun η hη D S hS hD hreg K a T p hwin ha hK hN hsplit => ?_⟩
  have hk : ((Module.finrank ℝ E : ℕ) : ℤ) - 1 = 3 := by rw [hdim]; norm_num
  have hN1 : -A ≤ pointedNashEntropy S.base.metric K (T - 1 ^ 2) T p := by
    rw [one_pow]
    exact hN
  have h := H η hη N D S hS hD hreg K a T 1 p one_pos hwin ha hK hN1
    (by rw [hk]; exact hsplit)
  rw [mul_one] at h
  exact (ENNReal.ofReal_le_ofReal (by linarith [hη.1])).trans h

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **Prop 16.1 on closed unit sources** (`EpsRegCodimTwoDomainStatement`), from the
native frame and the pole child. -/
theorem epsRegCodimTwoDomain_of_native [NeZero (Module.finrank ℝ E)]
    (hnat : NativeCodimTwoRegularity.{u} E) (hB : PoleRicciFlowExtensionStatement.{u} E) :
    EpsRegCodimTwoDomainStatement.{u} E := by
  intro Y
  obtain ⟨ε₀, hε₀, H⟩ := nativeCodimTwo_slab_bound hnat hB Y
  refine ⟨ε₀, hε₀, fun ε hε X r hr hstart hwin hN hsplit => ?_⟩
  exact H ε hε X.data.M X.domain X.data.S X.data.isSolution X.interval X.regular X.kernel
    X.kernelStart X.time r X.data.basepoint hr hwin hstart X.isKernel hN hsplit

/-- **Cor 16.2 on closed unit sources** (`WorkingAssumptionStatement 2`), from the
native frame and the pole child. -/
theorem workingAssumptionTwo_of_native [NeZero (Module.finrank ℝ E)]
    (hnat : NativeCodimTwoRegularity.{u} E) (hB : PoleRicciFlowExtensionStatement.{u} E) :
    WorkingAssumptionStatement.{u} E 2 :=
  workingAssumptionTwo_of_children (epsRegCodimTwoDomain_of_native hnat hB)

/-! ## Over the children of Prop 16.1 -/

/-- **Prop 16.1 in the receiver frame over its children.** -/
theorem closedPastThreeSplitUnitRegularity_of_children {N : Type u} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (hTransport : CodimTwoModelTransportStatement.{u} E 4)
    (hB : PoleRicciFlowExtensionStatement.{u} E)
    (hStatic : CodimTwoAlmostStaticStatement.{u} 4)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} 4) :
    ClosedPastThreeSplitUnitRegularityStatement E N :=
  closedPastThreeSplitUnitRegularity_of_native
    (fun hdim =>
      hTransport hdim (canonicalCodimTwoRegularity_of_geometric_children hStatic hCone))
    hB

/-- **Prop 16.1 on closed unit sources over its children**, in dimension four. -/
theorem epsRegCodimTwoDomain_of_children (hdim : Module.finrank ℝ E = 4)
    (hTransport : CodimTwoModelTransportStatement.{u} E 4)
    (hB : PoleRicciFlowExtensionStatement.{u} E)
    (hStatic : CodimTwoAlmostStaticStatement.{u} 4)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} 4) :
    EpsRegCodimTwoDomainStatement.{u} E :=
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  epsRegCodimTwoDomain_of_native
    (hTransport hdim (canonicalCodimTwoRegularity_of_geometric_children hStatic hCone)) hB

/-- **Cor 16.2 on closed unit sources over the children**, in dimension four. -/
theorem workingAssumptionTwo_of_codimTwo_children (hdim : Module.finrank ℝ E = 4)
    (hTransport : CodimTwoModelTransportStatement.{u} E 4)
    (hB : PoleRicciFlowExtensionStatement.{u} E)
    (hStatic : CodimTwoAlmostStaticStatement.{u} 4)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} 4) :
    WorkingAssumptionStatement.{u} E 2 :=
  workingAssumptionTwo_of_children
    (epsRegCodimTwoDomain_of_children hdim hTransport hB hStatic hCone)

end Slab

/-- **Prop 16.1 in the receiver frame with the canonical model**, over the children
of Prop 16.1 and the pole child only; no model transport is needed. -/
theorem closedPastThreeSplitUnitRegularity_euclidean_of_children {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ N] [T2Space N]
    (hB : PoleRicciFlowExtensionStatement.{u} (EuclideanSpace ℝ (Fin 4)))
    (hStatic : CodimTwoAlmostStaticStatement.{u} 4)
    (hCone : CodimTwoStaticConeContradictionStatement.{u} 4) :
    ClosedPastThreeSplitUnitRegularityStatement (EuclideanSpace ℝ (Fin 4)) N :=
  closedPastThreeSplitUnitRegularity_of_native
    (fun _ => nativeCodimTwoRegularity_euclidean 4
      (canonicalCodimTwoRegularity_of_geometric_children hStatic hCone)) hB

end RicciFlow.Bamler.Structure
