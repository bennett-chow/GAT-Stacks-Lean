/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowTransplantRegularityProof

/-! # Theorem 15.50 (iv): the transplanted row pairing approximates the doubly tested pairing

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.
`thm1550RowTransplantConvergence_of_children` proves the frozen child
`Thm1550RowTransplantConvergenceStatement E k` (`Thm1550KernelWeakTranslationChildren.lean`) over
two new row children:

* `Thm1550RowSliceTransferStatement E k` (rows, one chart slice): integrals over the row slice
  of the transplant `e = w ∘ ψ⁻¹` against continuous weights are, up to `ε · sup |weight|` on
  `ψ(supp w)`, the chart integrals of `w` against the weights read through `ψ`; the same for
  `⟨∇e, ∇y⟩` against `⟨∇y∞, ∇w⟩`, and `e Δy → 0` (`Δy∞ = 0`);
* `Thm1550RowKernelSupportBoundStatement E` (rows): the row kernels read on two compact chart
  sets are eventually bounded (the kernel tie and the continuity of the limit kernel).

*The assembly.* With `U = P_{t₀,t₁} f`, `B = P_{t₀,t₁}(⟨∇y, ∇f⟩)` (kernel integrals, `t₀ < t₁`),
the transfer on the slice `s₀` against `K_k(ψ c₁(q, s₁), ·)` gives, for `q ∈ supp w`,
`U(ψ c₁ q) ≈ ∫_p v K_k` and `B(ψ c₁ q) ≈ ∫_p ⟨∇y∞, ∇v⟩ K_k` up to `δ K_max`; the transfer on the
slice `s₁` against `U`, `B` turns the row pairing into `∫_q (⟨∇y∞, ∇w⟩ U ∘ ψ + w B ∘ ψ)` up to
`δ K_max (‖v‖₁ + ‖⟨∇y∞, ∇v⟩‖₁ + 1)`; the doubly tested pairing is
`∫_q (⟨∇y∞, ∇w⟩ ∫_p v K_k + w ∫_p ⟨∇y∞, ∇v⟩ K_k)` (its integrand is continuous: a parametric
integral of a jointly continuous function supported in `supp w × supp v`). An empty chart `c₁`
makes both pairings `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (rows): transfer of slice integrals through the slice maps.** In the setting of
`Thm1550RowTransplantConvergenceStatement` (no kernel tie needed), for a chart slice `c(·, s)` in
`ℛ_{(a,0)}`, a component `l` and a test function `w` on it, with `ψ = ψ_{ξ j} c(·, s)`,
`e = w ∘ ψ⁻¹` (`thm1550Transplant`), `g = g_{φ ξ j}(T + s)`, `y = y^{φ ξ j}_l(T + s)`: for every
`ε > 0`, eventually, for all continuous `Φ, Ψ` on the row with `|Φ|, |Ψ| ≤ B` on `ψ(supp w)`,
1. `|∫ ((⟨∇e, ∇y⟩ + e Δy) Φ + e Ψ) dg - ∫ (⟨∇y∞, ∇w⟩ Φ ∘ ψ + w Ψ ∘ ψ) dg∞_s| ≤ ε B`;
2. `|∫ Φ e dg - ∫ w Φ ∘ ψ dg∞_s| ≤ ε B`;
3. `|∫ Φ ⟨∇y, ∇e⟩ dg - ∫ ⟨∇y∞, ∇w⟩ Φ ∘ ψ dg∞_s| ≤ ε B`.

*Route (≈ 350 lines; split into a generic and a row part if longer).* For large `j` the slice map
is an injective local diffeomorphism near `supp w` (`thm1550RTR_eventually_embedding`); the change
of variables (`riemannianVolumeMeasure_map_of_injective_local_isometry` for the pulled-back
metric `ψ^* g` and `riemannianVolumeMeasure_eq_withDensity` against `g∞_s`) gives
`∫ F dg = ∫_q F(ψ q) J_j(q) dg∞_s` for `F` vanishing off `ψ(supp w)`, with `J_j → 1` uniformly on
`supp w` (`slice_metric`, `C⁰`). Through `ψ`, `e ↦ w`, `⟨∇e, ∇y⟩_g ↦ ⟨∇w, ∇(y ∘ ψ)⟩_{ψ^* g}` and
`Δ_g y ↦ Δ_{ψ^* g}(y ∘ ψ)` (local isometry); these tend to `⟨∇w, ∇y∞⟩`, resp. `Δ y∞ = 0`
(`Thm1550Hessian`, `laplacian_eq_zero_of_hessTensorAt_eq_zero`), uniformly on `supp w`, by the
`C²` convergence of `y ∘ ψ` (`Thm1550Converges`, second clause) and the `C¹` convergence of the
coordinate metrics (`slice_metric`, `p = 1`). The errors are `≤ B · (‖w‖₁ + ‖∇w‖₁ + ‖w‖₁) · o(1)`.

*Truth check.* Every integrand vanishes off `ψ(supp w)` (`e` and `∇e` do), so only the values of
`Φ, Ψ` there enter. `B ≥ 0` is needed when `supp w = ∅` (both sides are `0`). `T + s` lies in the
splitting band for large `j` (`s < 0`), where `y` is smooth. Constant rows `ℝ^k × N` with the
identity maps make all errors `0`. Verdict: true. -/
def Thm1550RowSliceTransferStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Hessian R.flow a yinf →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        (∀ p, c.toSpaceTime (p, ⟨s, hs⟩) ∈ thm1550Reg R.flow a) →
        ∀ (l : Fin k) (w : c.Carrier → ℝ), ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ w →
          HasCompactSupport w → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ (Φ Ψ : (Z (φ (ξ j))).M → ℝ) (B : ℝ), Continuous Φ → Continuous Ψ → 0 ≤ B →
          (∀ q ∈ tsupport w, |Φ (thm1550SliceMap D (ξ j) c hs q)| ≤ B ∧
            |Ψ (thm1550SliceMap D (ξ j) c hs q)| ≤ B) →
          |(∫ x, ((((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)).inner x
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (thm1550Transplant (thm1550SliceMap D (ξ j) c hs) (tsupport w) w) x)
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) x) +
              thm1550Transplant (thm1550SliceMap D (ξ j) c hs) (tsupport w) w x *
                sliceLaplacian (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)
                  (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) x) * Φ x +
              thm1550Transplant (thm1550SliceMap D (ξ j) c hs) (tsupport w) w x * Ψ x)
              ∂sliceVolume (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)) -
            ∫ q, ((c.metric s).inner q
                (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) q)
                (gradientFun (c.metric s) w q) * Φ (thm1550SliceMap D (ξ j) c hs q) +
              w q * Ψ (thm1550SliceMap D (ξ j) c hs q))
              ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)| ≤ ε * B ∧
          |(∫ x, Φ x * thm1550Transplant (thm1550SliceMap D (ξ j) c hs) (tsupport w) w x
              ∂sliceVolume (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)) -
            ∫ q, w q * Φ (thm1550SliceMap D (ξ j) c hs q)
              ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)| ≤ ε * B ∧
          |(∫ x, Φ x * (((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)).inner x
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s)) x)
                (gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s))
                  (thm1550Transplant (thm1550SliceMap D (ξ j) c hs) (tsupport w) w) x))
              ∂sliceVolume (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)) -
            ∫ q, (c.metric s).inner q
                (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) q)
                (gradientFun (c.metric s) w q) * Φ (thm1550SliceMap D (ξ j) c hs q)
              ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)| ≤ ε * B

variable (E) in
/-- **Child (rows): the row kernels are bounded on compact chart sets.** With the binders that
concern the maps and the kernel tie: for compact `K₁ ⊆ c₁`, `K₀ ⊆ c₀` there is `B ≥ 0` with,
eventually, `|K_{φ ξ j}(ψ c₁(q, s₁), T + s₁; ψ c₀(p, s₀), T + s₀)| ≤ B` on `K₁ × K₀`.

*Route (60–100 lines).* The image of `K₁ × K₀` under `(q, p) ↦ (c₁(q, s₁), c₀(p, s₀))` is a
compact subset of `ℛ* × ℛ*` (`thm1550Reg_subset_limitRowStar`) with `s₀ < s₁`; the tie gives
`|K_j - K∞| < 1` there eventually, and `K∞` is continuous on the chart product
(`contMDiffOn_regularPartHeatKernel_chartProd`, interior chart times by
`thm1550Reg_mem_interior_times`, `T = 0`), hence bounded on the compact.

*Truth check.* Empty `K₁` or `K₀`: any `B ≥ 0`. Verdict: true. -/
def Thm1550RowKernelSupportBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → D.Thm1550KernelTie →
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ c₁.times) (h₀ : s₀ ∈ c₀.times),
        s₀ < s₁ → (∀ p, c₁.toSpaceTime (p, ⟨s₁, h₁⟩) ∈ thm1550Reg R.flow a) →
        (∀ p, c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ thm1550Reg R.flow a) →
        ∀ (K₁ : Set c₁.Carrier) (K₀ : Set c₀.Carrier), IsCompact K₁ → IsCompact K₀ →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ q ∈ K₁, ∀ p ∈ K₀,
          |thm1550RowChartKernel D (ξ j) h₁ h₀ q p| ≤ B

/-! ## Generic helpers -/

/-- A function continuous on an open `V` and vanishing off a closed `S ⊆ V` is continuous. -/
theorem thm1550RTC_continuous_of_continuousOn {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {V S : Set X} (hV : IsOpen V) (hS : IsClosed S) (hSV : S ⊆ V) (hf : ContinuousOn f V)
    (h0 : ∀ x ∉ S, f x = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ V
  · exact hf.continuousAt (hV.mem_nhds hx)
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hS.isOpen_compl.mem_nhds fun h => hx (hSV h)] with z hz
    exact (h0 z hz).symm

section Kernel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The kernel at two fixed times `a ≤ t₀ < t₁ ≤ b` is jointly continuous in space. -/
theorem thm1550RTC_continuous_kernel {K : KernelFunction M} {a b t₀ t₁ : ℝ}
    (hK : KernelSmoothOn (I := 𝓘(ℝ, E)) K a b) (ha : a ≤ t₀) (h01 : t₀ < t₁) (hb : t₁ ≤ b) :
    Continuous fun xx : M × M => K xx.1 t₁ xx.2 t₀ := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, x'⟩
  let ι : M × M → (ℝ × M) × (ℝ × M) := fun xx => ((t₁, xx.1), (t₀, xx.2))
  have hι : Continuous ι :=
    (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  have hdom : ∀ xx, ι xx ∈ kernelDomain M a b := fun _ => ⟨ha, h01, hb⟩
  obtain ⟨U, hU, F, hF, heq⟩ := hK (ι (x, x')) (hdom _)
  have h1 : ContinuousAt (F ∘ ι) (x, x') :=
    (hF.continuousOn.continuousAt hU).comp hι.continuousAt
  refine h1.congr ?_
  filter_upwards [hι.continuousAt.preimage_mem_nhds hU] with xx hxx
  exact heq ⟨hxx, hdom xx⟩

variable [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
/-- A kernel evolution of continuous data is continuous at a later time of the slab. -/
theorem thm1550RTC_continuous_kernelEvolution {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {K : KernelFunction M} {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K) (hs : s ∈ Ico a b)
    (ht : t ∈ Ioc s b) {f : M → ℝ} (hf : Continuous f) :
    Continuous (kernelEvolution g K s f t) := by
  have h := hK.smoothPositiveTimeData s hs f hf
  have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x => Function.uncurry (kernelEvolution g K s f) (t, x)) :=
    contMDiffOn_univ.mp (h.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩))
  exact h2.continuous

end Kernel

section Gradient

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]

/-- The gradient vanishes off the topological support. -/
theorem thm1550RTC_gradientFun_eq_zero (g : SmoothRiemannianMetric (𝓡 d) N) {w : N → ℝ}
    {q : N} (hq : q ∉ tsupport w) : gradientFun g w q = 0 := by
  have hz : w =ᶠ[𝓝 q] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hq
  exact gradientFun_eq_zero_of_mfderiv_eq_zero g w
    (by rw [hz.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero])

end Gradient

/-- The pairing of the gradients of two smooth functions is continuous. -/
theorem thm1550RTC_continuous_inner_gradient {F H N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (g : SmoothRiemannianMetric I N) {w y : N → ℝ}
    (hy : ContMDiff I 𝓘(ℝ, ℝ) ∞ y) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) :
    Continuous fun q => g.inner q (gradientFun g y q) (gradientFun g w q) := by
  let X : ContMDiffSection I F ∞ (TangentSpace I : N → Type _) :=
    ⟨fun q => gradientFun g y q, gradientFun_smooth g hy⟩
  let W : ContMDiffSection I F ∞ (TangentSpace I : N → Type _) :=
    ⟨fun q => gradientFun g w q, gradientFun_smooth g hw⟩
  exact (contMDiff_metric_inner g X W).continuous

/-! ## The measure-theoretic assembly -/

section Assembly

variable {X₁ X₀ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₀] [T2Space X₁] [T2Space X₀]
  [MeasurableSpace X₁] [MeasurableSpace X₀] [OpensMeasurableSpace X₁] [OpensMeasurableSpace X₀]
  [FirstCountableTopology X₁] [LocallyCompactSpace X₁] [LocallyCompactSpace X₀]
  {μ₁ : Measure X₁} {μ₀ : Measure X₀} [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₀]

/-- **The assembly at one row.** Let `F(q, p) = (a q v p + w q b p) RK(q, p)` with `a, w`
supported in the compact `S₁`, `v, b` in the compact `S₀`, all continuous, `RK` continuous on an
open `V₁ × V₀ ⊇ S₁ × S₀` and bounded by `K` there. If the row functions `UU, BB` (continuous on
`V₁`) are within `δ K` of `∫ v RK(q, ·)`, `∫ b RK(q, ·)` on `S₁`, and the row pairing `P` is
within `δ B` of `∫ (a UU + w BB)` whenever `|UU|, |BB| ≤ B` on `S₁`, then
`|∫∫ F - P| ≤ δ (K (‖v‖₁ + ‖b‖₁ + 1) + K (‖a‖₁ + ‖w‖₁))`. -/
theorem thm1550RTC_assembly {a w UU BB : X₁ → ℝ} {v b : X₀ → ℝ} {RK : X₁ → X₀ → ℝ}
    {S₁ V₁ : Set X₁} {S₀ V₀ : Set X₀} {Kmax δ P : ℝ}
    (hS₁ : IsCompact S₁) (hS₀ : IsCompact S₀) (hV₁ : IsOpen V₁) (hV₀ : IsOpen V₀)
    (hSV₁ : S₁ ⊆ V₁) (hSV₀ : S₀ ⊆ V₀)
    (ha : Continuous a) (hw : Continuous w) (hv : Continuous v) (hb : Continuous b)
    (ha0 : ∀ q ∉ S₁, a q = 0) (hw0 : ∀ q ∉ S₁, w q = 0) (hv0 : ∀ p ∉ S₀, v p = 0)
    (hb0 : ∀ p ∉ S₀, b p = 0)
    (hRK : ContinuousOn (Function.uncurry RK) (V₁ ×ˢ V₀))
    (hUU : ContinuousOn UU V₁) (hBB : ContinuousOn BB V₁)
    (hK0 : 0 ≤ Kmax) (hK : ∀ q ∈ S₁, ∀ p ∈ S₀, |RK q p| ≤ Kmax) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hU : ∀ q ∈ S₁, |UU q - ∫ p, v p * RK q p ∂μ₀| ≤ δ * Kmax ∧
      |BB q - ∫ p, b p * RK q p ∂μ₀| ≤ δ * Kmax)
    (hP : ∀ B : ℝ, 0 ≤ B → (∀ q ∈ S₁, |UU q| ≤ B ∧ |BB q| ≤ B) →
      |P - ∫ q, (a q * UU q + w q * BB q) ∂μ₁| ≤ δ * B) :
    |(∫ q, ∫ p, (a q * v p + w q * b p) * RK q p ∂μ₀ ∂μ₁) - P| ≤
      δ * (Kmax * ((∫ p, |v p| ∂μ₀) + (∫ p, |b p| ∂μ₀) + 1) +
        Kmax * ((∫ q, |a q| ∂μ₁) + ∫ q, |w q| ∂μ₁)) := by
  have hcs₁ : ∀ f : X₁ → ℝ, Continuous f → (∀ q ∉ S₁, f q = 0) → Integrable f μ₁ :=
    fun f hf hf0 => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hS₁ hf0)
  have hcs₀ : ∀ f : X₀ → ℝ, Continuous f → (∀ p ∉ S₀, f p = 0) → Integrable f μ₀ :=
    fun f hf hf0 => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hS₀ hf0)
  have hIa := hcs₁ _ ha.abs fun q hq => by simp [ha0 q hq]
  have hIw := hcs₁ _ hw.abs fun q hq => by simp [hw0 q hq]
  have hIv := hcs₀ _ hv.abs fun p hp => by simp [hv0 p hp]
  have hIb := hcs₀ _ hb.abs fun p hp => by simp [hb0 p hp]
  have hIa0 : 0 ≤ ∫ q, |a q| ∂μ₁ := integral_nonneg fun _ => abs_nonneg _
  have hIw0 : 0 ≤ ∫ q, |w q| ∂μ₁ := integral_nonneg fun _ => abs_nonneg _
  have hIv0 : 0 ≤ ∫ p, |v p| ∂μ₀ := integral_nonneg fun _ => abs_nonneg _
  have hIb0 : 0 ≤ ∫ p, |b p| ∂μ₀ := integral_nonneg fun _ => abs_nonneg _
  have hRKp : ∀ q ∈ V₁, ContinuousOn (RK q) V₀ := fun q hq =>
    hRK.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hq, hp⟩
  -- integrability in `p`
  have hpint : ∀ q ∈ V₁, ∀ k : X₀ → ℝ, Continuous k → (∀ p ∉ S₀, k p = 0) →
      Integrable (fun p => k p * RK q p) μ₀ := fun q hq k hk hk0 =>
    hcs₀ _ (thm1550RTC_continuous_of_continuousOn hV₀ hS₀.isClosed hSV₀
      (hk.continuousOn.mul (hRKp q hq)) fun p hp => by simp [hk0 p hp]) fun p hp => by
        simp [hk0 p hp]
  -- the bound on the inner integrals
  have hUt : ∀ q ∈ S₁, ∀ k : X₀ → ℝ, (∀ p ∉ S₀, k p = 0) → Integrable (fun p => |k p|) μ₀ →
      |∫ p, k p * RK q p ∂μ₀| ≤ Kmax * ∫ p, |k p| ∂μ₀ := by
    intro q hq k hk0 hki
    have h := norm_integral_le_of_norm_le (f := fun p => k p * RK q p) (hki.mul_const Kmax)
      (Eventually.of_forall fun p => by
        by_cases hp : p ∈ S₀
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hK q hq p hp) (abs_nonneg _)
        · simp [hk0 p hp])
    rw [integral_mul_const, Real.norm_eq_abs] at h
    linarith
  set B₁ := Kmax * ((∫ p, |v p| ∂μ₀) + (∫ p, |b p| ∂μ₀) + 1) with hB₁
  have hB₁e : B₁ = Kmax * (∫ p, |v p| ∂μ₀) + Kmax * (∫ p, |b p| ∂μ₀) + Kmax := by
    rw [hB₁]; ring
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hbd : ∀ q ∈ S₁, |UU q| ≤ B₁ ∧ |BB q| ≤ B₁ := by
    intro q hq
    obtain ⟨h1, h2⟩ := hU q hq
    have h3 := hUt q hq v hv0 hIv
    have h4 := hUt q hq b hb0 hIb
    have h5 := abs_sub_abs_le_abs_sub (UU q) (∫ p, v p * RK q p ∂μ₀)
    have h6 := abs_sub_abs_le_abs_sub (BB q) (∫ p, b p * RK q p ∂μ₀)
    have h7 : δ * Kmax ≤ Kmax := mul_le_of_le_one_left hK0 hδ1
    have h8 : 0 ≤ Kmax * ∫ p, |b p| ∂μ₀ := mul_nonneg hK0 hIb0
    have h9 : 0 ≤ Kmax * ∫ p, |v p| ∂μ₀ := mul_nonneg hK0 hIv0
    constructor <;> linarith
  have hP₁ := hP B₁ hB₁0 hbd
  -- the doubly tested pairing
  have hFc : Continuous (Function.uncurry fun q p => (a q * v p + w q * b p) * RK q p) := by
    refine thm1550RTC_continuous_of_continuousOn (hV₁.prod hV₀)
      (hS₁.isClosed.prod hS₀.isClosed) (prod_mono hSV₁ hSV₀) ?_ ?_
    · exact (((ha.comp continuous_fst).mul (hv.comp continuous_snd)).add
        ((hw.comp continuous_fst).mul (hb.comp continuous_snd))).continuousOn.mul hRK
    · rintro ⟨q, p⟩ hqp
      simp only [mem_prod, not_and_or] at hqp
      rcases hqp with hq | hp
      · simp [ha0 q hq, hw0 q hq]
      · simp [hv0 p hp, hb0 p hp]
  set H : X₁ → ℝ := fun q => ∫ p, (a q * v p + w q * b p) * RK q p ∂μ₀ with hH
  have hHc : Continuous H := by
    have h := continuous_parametric_integral_of_continuous (μ := μ₀) hFc hS₀
    refine h.congr fun q => ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      simp [hv0 p hp, hb0 p hp]
  have hH0 : ∀ q ∉ S₁, H q = 0 := fun q hq => by simp [H, ha0 q hq, hw0 q hq]
  have hsplit : ∀ q ∈ V₁,
      H q = a q * ∫ p, v p * RK q p ∂μ₀ + w q * ∫ p, b p * RK q p ∂μ₀ := by
    intro q hq
    have hvK := hpint q hq v hv hv0
    have hbK := hpint q hq b hb hb0
    calc H q = ∫ p, (a q * (v p * RK q p) + w q * (b p * RK q p)) ∂μ₀ :=
          integral_congr_ae (Eventually.of_forall fun p => by ring)
      _ = _ := by
        rw [integral_add (hvK.const_mul _) (hbK.const_mul _), integral_const_mul,
          integral_const_mul]
  set Gq : X₁ → ℝ := fun q => a q * UU q + w q * BB q with hGq
  have hGc : Continuous Gq := thm1550RTC_continuous_of_continuousOn hV₁ hS₁.isClosed hSV₁
    ((ha.continuousOn.mul hUU).add (hw.continuousOn.mul hBB))
    fun q hq => by simp [Gq, ha0 q hq, hw0 q hq]
  have hHi : Integrable H μ₁ := hcs₁ H hHc hH0
  have hGi : Integrable Gq μ₁ := hcs₁ Gq hGc fun q hq => by simp [Gq, ha0 q hq, hw0 q hq]
  have hDWQ : |∫ q, H q ∂μ₁ - ∫ q, Gq q ∂μ₁| ≤
      ((∫ q, |a q| ∂μ₁) + ∫ q, |w q| ∂μ₁) * (δ * Kmax) := by
    rw [← integral_sub hHi hGi]
    have h := norm_integral_le_of_norm_le (f := fun q => H q - Gq q)
      (g := fun q => (|a q| + |w q|) * (δ * Kmax))
      ((hIa.add hIw).mul_const (δ * Kmax)) (Eventually.of_forall fun q => by
        by_cases hq : q ∈ S₁
        · obtain ⟨h1, h2⟩ := hU q hq
          have e1 : H q - Gq q = a q * ((∫ p, v p * RK q p ∂μ₀) - UU q) +
              w q * ((∫ p, b p * RK q p ∂μ₀) - BB q) := by
            rw [hsplit q (hSV₁ hq)]
            simp only [Gq]
            ring
          rw [Real.norm_eq_abs, e1]
          calc _ ≤ |a q * ((∫ p, v p * RK q p ∂μ₀) - UU q)| +
                |w q * ((∫ p, b p * RK q p ∂μ₀) - BB q)| := abs_add_le _ _
            _ = |a q| * |(∫ p, v p * RK q p ∂μ₀) - UU q| +
                |w q| * |(∫ p, b p * RK q p ∂μ₀) - BB q| := by rw [abs_mul, abs_mul]
            _ ≤ |a q| * (δ * Kmax) + |w q| * (δ * Kmax) := by
              gcongr
              · rw [abs_sub_comm]; exact h1
              · rw [abs_sub_comm]; exact h2
            _ = (|a q| + |w q|) * (δ * Kmax) := by ring
        · simp only [hH0 q hq, Gq, ha0 q hq, hw0 q hq, zero_mul, add_zero, sub_zero, norm_zero]
          exact mul_nonneg (by positivity) (mul_nonneg hδ0 hK0))
    rw [integral_mul_const, integral_add hIa hIw, Real.norm_eq_abs] at h
    exact h
  have h1 := abs_sub_le (∫ q, H q ∂μ₁) (∫ q, Gq q ∂μ₁) P
  rw [abs_sub_comm (∫ q, Gq q ∂μ₁)] at h1
  have h2 : ((∫ q, |a q| ∂μ₁) + ∫ q, |w q| ∂μ₁) * (δ * Kmax) =
      δ * (Kmax * ((∫ q, |a q| ∂μ₁) + ∫ q, |w q| ∂μ₁)) := by ring
  have h3 : δ * B₁ + δ * (Kmax * ((∫ q, |a q| ∂μ₁) + ∫ q, |w q| ∂μ₁)) =
      δ * (B₁ + Kmax * ((∫ q, |a q| ∂μ₁) + ∫ q, |w q| ∂μ₁)) := by ring
  have h4 : |(∫ q, H q ∂μ₁) - P| ≤ δ * (B₁ + Kmax * ((∫ q, |a q| ∂μ₁) + ∫ q, |w q| ∂μ₁)) := by
    linarith
  exact h4

end Assembly

/-! ## The assembly -/

/-- **`Thm1550RowTransplantConvergenceStatement` over the slice transfer and the kernel bound**
(see the module docstring). -/
theorem thm1550RowTransplantConvergence_of_children {k : ℕ}
    (hT : Thm1550RowSliceTransferStatement.{u} E k)
    (hKB : Thm1550RowKernelSupportBoundStatement.{u} E) :
    Thm1550RowTransplantConvergenceStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv _ hhess _ htie
    c₁ c₀ s₁ s₀ h₁ h₀ h01 hpts₁ hpts₀ l w v hw hwc hv hvc
  -- an empty chart `c₁`: both pairings vanish
  rcases isEmpty_or_nonempty c₁.Carrier with hE | ⟨⟨q₁⟩⟩
  · have h0 : riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁) = 0 :=
      Measure.eq_zero_of_isEmpty _
    refine tendsto_const_nhds.congr fun j => ?_
    have he : thm1550Transplant (thm1550SliceMap D (ξ j) c₁ h₁) (tsupport w) w = fun _ => 0 :=
      funext fun x => thm1550Transplant_eq_zero_of_notMem fun h => hE.false h.choose
    have hg0 : ∀ x, gradientFun ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s₁))
        (fun _ : (Z (φ (ξ j))).M => (0 : ℝ)) x = 0 := fun x =>
      gradientFun_eq_zero_of_mfderiv_eq_zero _ _ mfderiv_const
    simp only [thm1550ChartDoubleWeak, h0, integral_zero_measure, thm1550HeatHessianDefectPair,
      he, hg0, map_zero, zero_apply, zero_mul, add_zero, integral_zero, sub_zero]
  have hs₁0 : s₁ < 0 := (hpts₁ q₁).2.2
  have hstar := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  have hξt := hξ.tendsto_atTop
  obtain ⟨V₁, hV₁o, hwV₁, hev₁⟩ :=
    thm1550RTR_eventually_embedding D c₁ h₁ (fun q => hstar (hpts₁ q)) hwc
  obtain ⟨V₀, hV₀o, hvV₀, hev₀⟩ :=
    thm1550RTR_eventually_embedding D c₀ h₀ (fun q => hstar (hpts₀ q)) hvc
  obtain ⟨Λ, G₁, -, -, hreg⟩ := thm1550RowTransplantRegularity Y Z hlim φ R C hZ a M hlt hS hI
    hIn hcompat D ξ hξ c₁ c₀ s₁ s₀ h₁ h₀ h01 hpts₁ hpts₀ w v hw hwc hv hvc
  obtain ⟨Kmax, hK0, hKev⟩ := hKB Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ htie c₁ c₀
    s₁ s₀ h₁ h₀ h01 hpts₁ hpts₀ (tsupport w) (tsupport v) hwc hvc
  -- the limit side
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : BorelSpace c₁.Carrier := ⟨rfl⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c₀.dim))
    c₀.Carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c₁.dim))
    c₁.Carrier
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c₀.dim)) c₀.Carrier
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c₁.dim)) c₁.Carrier
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  obtain ⟨hsm₁, -⟩ := hconv.2 c₁ s₁ h₁ hpts₁
  obtain ⟨hsm₀, -⟩ := hconv.2 c₀ s₀ h₀ hpts₀
  set a₁ : c₁.Carrier → ℝ := fun q => (c₁.metric s₁).inner q
    (gradientFun (c₁.metric s₁) (fun q => yinf l (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))) q)
    (gradientFun (c₁.metric s₁) w q) with ha₁
  set b₀ : c₀.Carrier → ℝ := fun p => (c₀.metric s₀).inner p
    (gradientFun (c₀.metric s₀) (fun p => yinf l (c₀.toSpaceTime (p, ⟨s₀, h₀⟩))) p)
    (gradientFun (c₀.metric s₀) v p) with hb₀
  have ha₁c : Continuous a₁ := thm1550RTC_continuous_inner_gradient _ (hsm₁ l) hw
  have hb₀c : Continuous b₀ := thm1550RTC_continuous_inner_gradient _ (hsm₀ l) hv
  have hw0 : ∀ q ∉ tsupport w, w q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport hq
  have hv0 : ∀ p ∉ tsupport v, v p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have ha₁0 : ∀ q ∉ tsupport w, a₁ q = 0 := fun q hq => by
    simp only [ha₁, thm1550RTC_gradientFun_eq_zero _ hq, map_zero]
  have hb₀0 : ∀ p ∉ tsupport v, b₀ p = 0 := fun p hp => by
    simp only [hb₀, thm1550RTC_gradientFun_eq_zero _ hp, map_zero]
  -- the tolerance `δ`
  set Cst := Kmax * ((∫ p, |v p| ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) +
      (∫ p, |b₀ p| ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) + 1) +
    Kmax * ((∫ q, |a₁ q| ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) +
      ∫ q, |w q| ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) with hCst
  have hCst0 : 0 ≤ Cst := by
    have h1 : 0 ≤ ∫ p, |v p| ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) :=
      integral_nonneg fun _ => abs_nonneg _
    have h2 : 0 ≤ ∫ p, |b₀ p| ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) :=
      integral_nonneg fun _ => abs_nonneg _
    have h3 : 0 ≤ ∫ q, |a₁ q| ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁) :=
      integral_nonneg fun _ => abs_nonneg _
    have h4 : 0 ≤ ∫ q, |w q| ∂riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁) :=
      integral_nonneg fun _ => abs_nonneg _
    rw [hCst]
    positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min 1 (ε / (2 * (Cst + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * Cst < ε := by
    have h1 : δ * Cst ≤ ε / (2 * (Cst + 1)) * (Cst + 1) := by
      have := min_le_right 1 (ε / (2 * (Cst + 1)))
      nlinarith
    have h2 : ε / (2 * (Cst + 1)) * (Cst + 1) = ε / 2 := by field_simp
    linarith
  have hT₁ := hT Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hhess
    c₁ s₁ h₁ hpts₁ l w hw hwc δ hδ0
  have hT₀ := hT Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hhess
    c₀ s₀ h₀ hpts₀ l v hv hvc δ hδ0
  obtain ⟨e₀, he₀, hes₀, he₁, -⟩ := thm1550KWT_exists_band h01 hs₁0 one_pos
  have hlimX : Tendsto (fun j => (Z (φ (ξ j))).tolerance) atTop (𝓝 0) :=
    hlim.comp (hZ.1.comp hξ).tendsto_atTop
  filter_upwards [hT₁, hT₀, hξt.eventually hev₁, hξt.eventually hev₀, hreg, hKev,
    hlimX.eventually (ge_mem_nhds he₀.1)] with j hT₁j hT₀j ⟨hsm1, _, _, _⟩ ⟨hsm0, _, _, _⟩
    ⟨_, hfs, _, _⟩ hKj htol
  -- the row side
  have hpos := (Z (φ (ξ j))).tolerance_mem.1
  have hinv : e₀⁻¹ ≤ (Z (φ (ξ j))).tolerance⁻¹ := inv_anti₀ hpos htol
  have hb0 : splittingStart (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1 ≤
      (Z (φ (ξ j))).T + s₀ := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hbe : (Z (φ (ξ j))).T + s₀ ≤
      splittingEnd (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1 := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hker : IsEvolvingHeatKernel (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s₀)
      (Z (φ (ξ j))).T (Z (φ (ξ j))).K :=
    (Z (φ (ξ j))).kernel _ _ (by linarith)
      ((Icc_subset_Icc_left hb0).trans (Z (φ (ξ j))).window)
  have hY₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s₀)) :=
    splitting_component_contMDiff ((hy (φ (ξ j))).smooth l) ⟨hb0, hbe⟩
  have hKc : Continuous fun xx : (Z (φ (ξ j))).M × (Z (φ (ξ j))).M =>
      (Z (φ (ξ j))).K xx.1 ((Z (φ (ξ j))).T + s₁) xx.2 ((Z (φ (ξ j))).T + s₀) :=
    thm1550RTC_continuous_kernel hker.smooth le_rfl (by linarith) (by linarith)
  have ht10 : (Z (φ (ξ j))).T + s₁ ≠ (Z (φ (ξ j))).T + s₀ := by linarith
  have hUc := thm1550RTC_continuous_kernelEvolution (t := (Z (φ (ξ j))).T + s₁) hker
    ⟨le_rfl, by linarith⟩
    ⟨by linarith, by linarith⟩ hfs.continuous
  have hBfc := thm1550RTC_continuous_kernelEvolution (t := (Z (φ (ξ j))).T + s₁) hker
    ⟨le_rfl, by linarith⟩
    ⟨by linarith, by linarith⟩ (thm1550RTC_continuous_inner_gradient
      ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s₀)) hY₀ hfs)
  have hkE : ∀ (ψ' : (Z (φ (ξ j))).M → ℝ) (x : (Z (φ (ξ j))).M),
      kernelEvolution (Z (φ (ξ j))).S.base.metric (Z (φ (ξ j))).K ((Z (φ (ξ j))).T + s₀) ψ'
        ((Z (φ (ξ j))).T + s₁) x =
      ∫ x', (Z (φ (ξ j))).K x ((Z (φ (ξ j))).T + s₁) x' ((Z (φ (ξ j))).T + s₀) * ψ' x'
        ∂sliceVolume (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s₀) := fun ψ' x => by
    unfold kernelEvolution
    simp only [ht10, ↓reduceIte]
  have hRK : ContinuousOn (Function.uncurry (thm1550RowChartKernel D (ξ j) h₁ h₀))
      (V₁ ×ˢ V₀) := by
    have h : ContinuousOn ((fun xx : (Z (φ (ξ j))).M × (Z (φ (ξ j))).M =>
        (Z (φ (ξ j))).K xx.1 ((Z (φ (ξ j))).T + s₁) xx.2 ((Z (φ (ξ j))).T + s₀)) ∘
        fun qp : c₁.Carrier × c₀.Carrier =>
          (thm1550SliceMap D (ξ j) c₁ h₁ qp.1, thm1550SliceMap D (ξ j) c₀ h₀ qp.2))
        (V₁ ×ˢ V₀) :=
      hKc.comp_continuousOn ((hsm1.continuousOn.comp continuousOn_fst fun _ h => h.1).prodMk
        (hsm0.continuousOn.comp continuousOn_snd fun _ h => h.2))
    exact h
  have hA := thm1550RTC_assembly
    (μ₁ := riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁))
    (μ₀ := riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀))
    (P := thm1550HeatHessianDefectPair (Z (φ (ξ j))).S.base.metric (Z (φ (ξ j))).K
      (y (φ (ξ j)) l) (thm1550Transplant (thm1550SliceMap D (ξ j) c₁ h₁) (tsupport w) w)
      (thm1550Transplant (thm1550SliceMap D (ξ j) c₀ h₀) (tsupport v) v)
      ((Z (φ (ξ j))).T + s₀) ((Z (φ (ξ j))).T + s₁))
    hwc hvc hV₁o hV₀o hwV₁ hvV₀ ha₁c hw.continuous hv.continuous hb₀c ha₁0 hw0 hv0 hb₀0 hRK
    (hUc.comp_continuousOn hsm1.continuousOn) (hBfc.comp_continuousOn hsm1.continuousOn)
    hK0 hKj hδ0.le hδ1 (fun q hq => by
      have hΦc : Continuous fun x' => (Z (φ (ξ j))).K (thm1550SliceMap D (ξ j) c₁ h₁ q)
          ((Z (φ (ξ j))).T + s₁) x' ((Z (φ (ξ j))).T + s₀) :=
        hKc.comp (continuous_const.prodMk continuous_id)
      obtain ⟨-, h2, h3⟩ := hT₀j _ _ Kmax hΦc hΦc hK0 fun p hp => ⟨hKj q hq p hp, hKj q hq p hp⟩
      simp only [Function.comp_apply, hkE]
      exact ⟨h2, h3⟩)
    (fun B hB hbd => (hT₁j _ _ B hUc hBfc hB hbd).1)
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt hA hδε

/-! ## The kernel bound -/

/-- **`Thm1550RowKernelSupportBoundStatement`**: the kernel tie on the compact image of
`K₁ × K₀` and the continuity of the limit kernel on the chart product
(`contMDiffOn_regularPartHeatKernel_chartProd`). -/
theorem thm1550RowKernelSupportBound : Thm1550RowKernelSupportBoundStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M _ hS hI hIn hcompat D ξ hξ htie c₁ c₀ s₁ s₀ h₁ h₀ h01 hpts₁
    hpts₀ K₁ K₀ hK₁ hK₀
  rcases K₁.eq_empty_or_nonempty with rfl | ⟨q₁, -⟩
  · exact ⟨0, le_rfl, Eventually.of_forall fun _ q hq => absurd hq (notMem_empty q)⟩
  rcases K₀.eq_empty_or_nonempty with rfl | ⟨q₀, -⟩
  · exact ⟨0, le_rfl, Eventually.of_forall fun _ _ _ p hp => absurd hp (notMem_empty p)⟩
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hi₁ := thm1550Reg_mem_interior_times hRt c₁ h₁ q₁ (hpts₁ q₁)
  have hi₀ := thm1550Reg_mem_interior_times hRt c₀ h₀ q₀ (hpts₀ q₀)
  have hs₁0 : s₁ < 0 := (hpts₁ q₁).2.2
  have hO₁ : s₁ ∈ c₁.openTimes :=
    ⟨interior_subset hi₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hi₁)⟩
  have hO₀ : s₀ ∈ c₀.openTimes :=
    ⟨interior_subset hi₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hi₀)⟩
  -- the limit kernel on the chart product
  set G : c₁.Carrier → c₀.Carrier → ℝ := fun q p => R.flow.regularPartHeatKernel
    (c₁.toSpaceTime (q, ⟨s₁, h₁⟩)) (c₀.toSpaceTime (p, ⟨s₀, h₀⟩)) with hGdef
  have hGs : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry G) := by
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hRo hRl c₁ c₀ h0
    have hι : ContMDiff ((𝓡 c₁.dim).prod (𝓡 c₀.dim))
        ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))) ∞
        (fun q : c₁.Carrier × c₀.Carrier => ((s₁, q.1), (s₀, q.2))) :=
      (contMDiff_const.prodMk contMDiff_fst).prodMk (contMDiff_const.prodMk contMDiff_snd)
    refine ContMDiff.congr (hj.comp_contMDiff hι fun _ => ⟨hO₁, hO₀, h01, hs₁0⟩) fun q => ?_
    simp only [Function.comp_apply, hGdef, c₁.chartValue_of_mem _ h₁, c₀.chartValue_of_mem _ h₀]
    rfl
  obtain ⟨Cb, hCb⟩ := (hK₁.prod hK₀).exists_bound_of_continuousOn hGs.continuous.continuousOn
  -- the tie on the compact image
  have hstar := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  set ι : c₁.Carrier × c₀.Carrier → R.flow.SpaceTime × R.flow.SpaceTime :=
    fun qp => (c₁.toSpaceTime (qp.1, ⟨s₁, h₁⟩), c₀.toSpaceTime (qp.2, ⟨s₀, h₀⟩)) with hι
  have hιc : Continuous ι :=
    (c₁.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
      (c₀.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_snd.prodMk continuous_const))
  have hP := htie (ι '' (K₁ ×ˢ K₀)) ((hK₁.prod hK₀).image hιc) (by
    rintro _ ⟨qp, -, rfl⟩
    exact ⟨hstar (hpts₁ qp.1), hstar (hpts₀ qp.2), by simpa [hι] using h01⟩) 1 one_pos
  refine ⟨max Cb 0 + 1, by positivity, ?_⟩
  filter_upwards [hξ.tendsto_atTop.eventually hP] with j hj q hq p hp
  have h1 := hj (ι (q, p)) ⟨(q, p), ⟨hq, hp⟩, rfl⟩
  have h2 := hCb (q, p) ⟨hq, hp⟩
  simp only [hι, RegularChart.toSpaceTime_time] at h1
  rw [Real.norm_eq_abs] at h2
  have h3 : |thm1550RowChartKernel D (ξ j) h₁ h₀ q p - G q p| < 1 := h1
  have h4 := abs_sub_abs_le_abs_sub (thm1550RowChartKernel D (ξ j) h₁ h₀ q p) (G q p)
  have h5 : Function.uncurry G (q, p) = G q p := rfl
  rw [h5] at h2
  linarith [le_max_left Cb 0]

/-- **`Thm1550RowTransplantConvergenceStatement` over the slice transfer alone.** -/
theorem thm1550RowTransplantConvergence_of_sliceTransfer {k : ℕ}
    (hT : Thm1550RowSliceTransferStatement.{u} E k) :
    Thm1550RowTransplantConvergenceStatement.{u} E k :=
  thm1550RowTransplantConvergence_of_children hT thm1550RowKernelSupportBound

end RicciFlow.Bamler.Structure
