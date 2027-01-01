/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560KernelTimeDerivProof
import RicciFlow.Bamler.Structure.LimitRowLocalCharts
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Theorem 15.60, conclusion (2) (`eq_K_dt_invariant`), over the local charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, paragraphs 2–3 (TeX lines 5482–5510), with Bamler II, Theorem 9.21 in
the local-chart form `LimitRowLocalChartsAlongStatement` (Lane C glue bypass,
`the project notes`).

Add-only sibling of `thm1560KernelIdentity_of_glue` (`Thm1560RicciFlatKernelProof.lean`) and
`thm1560KernelTimeDeriv_of_weak` (`Thm1560KernelTimeDerivProof.lean`). The glue enters the
current route only through the open weak child `Thm1560KernelWeakLeftStatement` (its input
`LimitRowSpacetimeMapsAlong'`) and `star_subset_regular` (map-free, `ℛ* ⊆ ℛ`). Here the weak
child is localised:

* `Thm1560KernelWeakLeftChartStatement E` (new child): the weak identity
  `∫ v ∂_{𝔱,x₁} K(x₁; ·) dg_{s₀} = ∫ Δv K(x₁; ·) dg_{s₀}` for `x₁` in one chart `W_α` and
  `v` supported in the slice of one chart `W_β` of local charts along `κ`.
* `integral_mul_eq_of_local_pieces`: a finite smooth partition of unity on `tsupport v`
  subordinate to the slices of the `W_β`, and linearity of both sides (the Laplacian of a
  finite sum, `laplacian_finset_sum_at`), reduce the weak identity to the pieces.
* `thm1560KernelWeakLeft_of_chart`, `thm1560KernelTimeDeriv_of_localCharts`,
  `thm1560KernelIdentity_of_localCharts`: the copies of the current route.

*Why the chart child is true:* it is the special case of `Thm1560KernelWeakLeftStatement`
(the paper's display, first three lines) for test functions supported in one chart; in the
paper's argument only the maps `ψ^α_k`, `ψ^β_k` of the two charts and `kernel_pairs α β`
are used on the support.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Localisation by a partition of unity -/

/-- **A weak identity holds if it holds on the pieces of an open cover.** Let `D₁`, `K` be
continuous, `U ⊆ ⋃ W_i` with `W_i` open, and suppose `∫ w D₁ = ∫ Δw K` for every compactly
supported smooth `w` with `tsupport w ⊆ U ∩ W_i`. Then the same holds for every compactly
supported smooth `v` with `tsupport v ⊆ U`: cover `tsupport v` by finitely many `W_i`, take a
smooth partition of unity `ρ_i` on `tsupport v` subordinate to them, and sum the identities for
`ρ_i v` (both sides are linear in `v`, `Δ Σ = Σ Δ`). -/
theorem integral_mul_eq_of_local_pieces {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 n) N) {D₁ K : N → ℝ}
    (hD₁ : Continuous D₁) (hK : Continuous K) {ι : Type*} (W : ι → Set N)
    (hW : ∀ i, IsOpen (W i)) {U : Set N} (hUW : U ⊆ ⋃ i, W i)
    (hloc : ∀ i, ∀ w : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
      tsupport w ⊆ U ∩ W i →
      ∫ p, w p * D₁ p ∂riemannianVolumeMeasure (𝓡 n) N g =
        ∫ p, laplacian (LeviCivita g) g w p * K p ∂riemannianVolumeMeasure (𝓡 n) N g)
    {v : N → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hvc : HasCompactSupport v)
    (hvU : tsupport v ⊆ U) :
    ∫ p, v p * D₁ p ∂riemannianVolumeMeasure (𝓡 n) N g =
      ∫ p, laplacian (LeviCivita g) g v p * K p ∂riemannianVolumeMeasure (𝓡 n) N g := by
  classical
  have : BorelSpace N := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 n) N g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨t, ht⟩ := hvc.elim_finite_subcover (fun i => W i) hW (hvU.trans hUW)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) (isClosed_tsupport v)
    (fun i : t => W i.1) (fun i => hW i.1) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  obtain ⟨w, hw⟩ : ∃ w : t → N → ℝ, w = fun i p => ρ i p * v p := ⟨_, rfl⟩
  have hws : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i) := fun i => by
    rw [hw]
    exact (ρ i).contMDiff.mul hv
  have hwc : ∀ i, HasCompactSupport (w i) := fun i => by
    rw [hw]
    exact hvc.mul_left
  have hwt : ∀ i, tsupport (w i) ⊆ U ∩ W i.1 := fun i x hx => by
    rw [hw] at hx
    exact ⟨hvU (tsupport_mul_subset_right hx), hρ i (tsupport_mul_subset_left hx)⟩
  have hsum : v = fun p => ∑ i, w i p := by
    funext p
    rw [hw]
    by_cases hp : p ∈ tsupport v
    · have h1 := ρ.sum_eq_one hp
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Finset.sum_mul, h1, one_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hp, mul_zero, Finset.sum_const_zero]
  have hlapc : ∀ i, HasCompactSupport (laplacian (LeviCivita g) g (w i)) := fun i => by
    apply (hwc i).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport (w i))
    intro q hq
    by_contra hqv
    exact hq ((laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (notMem_tsupport_iff_eventuallyEq.mp hqv)).1)
  have hlap : laplacian (LeviCivita g) g v =
      fun p => ∑ i, laplacian (LeviCivita g) g (w i) p := by
    funext p
    rw [hsum]
    exact laplacian_finset_sum_at (LeviCivita g) g Finset.univ
      (fun i _ => Eventually.of_forall fun y => (hws i).mdifferentiable (by simp) y)
      (fun i _ => gradientFun_mdiffAt g (hws i) p)
  calc ∫ p, v p * D₁ p ∂riemannianVolumeMeasure (𝓡 n) N g
      = ∫ p, ∑ i, w i p * D₁ p ∂riemannianVolumeMeasure (𝓡 n) N g := by
        rw [hsum]
        simp only [Finset.sum_mul]
    _ = ∑ i, ∫ p, w i p * D₁ p ∂riemannianVolumeMeasure (𝓡 n) N g :=
        integral_finsetSum _ fun i _ =>
          ((hws i).continuous.mul hD₁).integrable_of_hasCompactSupport (hwc i).mul_right
    _ = ∑ i, ∫ p, laplacian (LeviCivita g) g (w i) p * K p
          ∂riemannianVolumeMeasure (𝓡 n) N g :=
        Finset.sum_congr rfl fun i _ => hloc i.1 (w i) (hws i) (hwc i) (hwt i)
    _ = ∫ p, ∑ i, laplacian (LeviCivita g) g (w i) p * K p
          ∂riemannianVolumeMeasure (𝓡 n) N g :=
        (integral_finsetSum _ fun i _ =>
          ((contMDiff_laplacian_leviCivita g (hws i)).continuous.mul hK
            ).integrable_of_hasCompactSupport (hlapc i).mul_right).symm
    _ = ∫ p, laplacian (LeviCivita g) g v p * K p ∂riemannianVolumeMeasure (𝓡 n) N g := by
        rw [hlap]
        simp only [Finset.sum_mul]

/-! ## The chart child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (weak form of `∂_{𝔱,x₁} K(x₁; ·) = Δ K(x₁; ·)`, in one pair of charts).** Source:
proof of Theorem 15.60, paragraphs 2–3 and the first three lines of the display (TeX lines
5482–5503), with Bamler II, Theorem 9.21 in local-chart form. For local charts along `κ`,
`x₁ = c₁(p₁, s₁)` in the chart `W_α` at an interior chart time `s₁ > s₀`, and every compactly
supported smooth `v` on the chart slice `c₀(·, s₀)` supported where the slice lies in the chart
`W_β`: `∫ v ∂_{𝔱,x₁} K(x₁; ·) dg_{s₀} = ∫ Δv K(x₁; ·) dg_{s₀}`.

*Why true:* it is the special case of `Thm1560KernelWeakLeftStatement` (see there) for test
functions supported in one chart slice (`W_β ⊆ ℛ*`); the transplanted heat flows are built with
`ψ^β_k` on the support of `v` and read at `x₁` through `ψ^α_k`, so the maps enter only through
`W_α`, `W_β` and `kernel_pairs α β`. -/
def Thm1560KernelWeakLeftChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → ∀ α β : A.ι,
      ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
        (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → ∀ p₁ : c₁.Carrier,
        c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈ A.dom α →
        ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          tsupport v ⊆ {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈ A.dom β} →
          ∫ p, v p * deriv (fun σ => c₁.chartValue (fun x => R.flow.regularPartHeatKernel x
              (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁
            ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) =
          ∫ p, sliceLaplacian c₀.metric s₀ v p * R.flow.regularPartHeatKernel
              (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
              (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))
            ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)

/-! ## The weak identity on `ℛ*` from the chart child -/

/-- **The weak identity for test functions supported in the `ℛ*`-slice**, over the chart
child: `x₁ ∈ ℛ*` lies in some chart `W_α`, the `ℛ*`-slice is covered by the slices of the
`W_β`, and `integral_mul_eq_of_local_pieces` sums the chart identities. -/
theorem thm1560KernelWeakLeft_of_chart (hW : Thm1560KernelWeakLeftChartStatement.{u} E)
    [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) (hB : Thm1560RicciEnergyVanishes Z)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ)
    (hflat : Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a))
    (c₁ c₀ : R.flow.RegularChart) {s₁ s₀ : ℝ} (h₁ : s₁ ∈ interior c₁.times)
    (h₀ : s₀ ∈ interior c₀.times) (h01 : s₀ < s₁) (p₁ : c₁.Carrier)
    (hx₁ : c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈
      limitRowStar Z φ R C M a hI hIn hcompat)
    (v : c₀.Carrier → ℝ) (hv : ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v) (hvc : HasCompactSupport v)
    (hvU : tsupport v ⊆ {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈
      limitRowStar Z φ R C M a hI hIn hcompat}) :
    ∫ p, v p * deriv (fun σ => c₁.chartValue (fun x => R.flow.regularPartHeatKernel x
        (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁
      ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) =
    ∫ p, sliceLaplacian c₀.metric s₀ v p * R.flow.regularPartHeatKernel
        (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
        (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))
      ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) := by
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hs₁0 : s₁ < 0 := by
    obtain ⟨hsw, -⟩ := hx₁
    exact hsw.2
  obtain ⟨α, hα⟩ := mem_iUnion.1 (A.cover hx₁)
  have hι : Continuous fun p : c₀.Carrier => c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) :=
    c₀.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  let x₁ := c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)
  have hs₀x : s₀ < x₁.time := h01
  have hD1 := continuous_deriv_chartValue_kernel_left hRo hRl c₁ c₀ h₁ h₀ h0 hs₁0 h01 p₁
  obtain ⟨hk, -⟩ := hasDerivAt_chartValue_kernel_right_eq hRo hRl x₁ c₀ h₀ hs₀x
  have hK : Continuous fun p : c₀.Carrier =>
      R.flow.regularPartHeatKernel x₁ (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩)) :=
    hk.continuous.congr fun p => c₀.chartValue_of_mem _ (interior_subset h₀) p
  exact integral_mul_eq_of_local_pieces (c₀.metric s₀) (D₁ := fun p => deriv (fun σ =>
      c₁.chartValue (fun x => R.flow.regularPartHeatKernel x
        (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁)
    (K := fun p => R.flow.regularPartHeatKernel x₁
      (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) hD1 hK
    (fun β => {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈ A.dom β})
    (fun β => (A.dom_open β).preimage hι)
    (fun p hp => by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (A.cover hp)
      exact mem_iUnion.2 ⟨β, hβ⟩)
    (fun β w hw hwc hwt => hW Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hflat α β
      c₁ c₀ s₁ s₀ h₁ h₀ h01 p₁ hα w hw hwc fun q hq => (hwt hq).2)
    hv hvc hvU

/-! ## The copies of the current route -/

/-- **`eq_K_dt_invariant` on `ℛ*`, given the two derivatives, over the local charts** (copy of
`thm1560KernelTimeDeriv_of_weak`, with the weak identity from `thm1560KernelWeakLeft_of_chart`
and `ℛ* ⊆ ℛ` from `limitRowStar_subset_regularPart`). -/
theorem thm1560KernelTimeDeriv_of_localCharts
    (hW : Thm1560KernelWeakLeftChartStatement.{u} E)
    [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) (hB : Thm1560RicciEnergyVanishes Z)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ)
    (hflat : Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a))
    (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
    (h₀ : s₀ ∈ interior c₀.times) (h01 : s₀ < s₁) (p₁ : c₁.Carrier) (p₀ : c₀.Carrier)
    (hx₁ : c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈
      limitRowStar Z φ R C M a hI hIn hcompat)
    (hx₀ : c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩) ∈
      limitRowStar Z φ R C M a hI hIn hcompat)
    (d₁ d₀ : ℝ)
    (hd₁ : HasDerivAt (fun σ => c₁.chartValue (fun x => R.flow.regularPartHeatKernel x
      (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩))) σ p₁) d₁ s₁)
    (hd₀ : HasDerivAt (fun σ => c₀.chartValue (fun y => R.flow.regularPartHeatKernel
      (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)) y) σ p₀) d₀ s₀) :
    d₁ + d₀ = 0 := by
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hs₁0 : s₁ < 0 := by
    obtain ⟨hsw, -⟩ := hx₁
    exact hsw.2
  have hι : Continuous fun p : c₀.Carrier => c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) :=
    c₀.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  let U : Set c₀.Carrier := {p | c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩) ∈
    limitRowStar Z φ R C M a hI hIn hcompat}
  have hU : IsOpen U := (isOpen_limitRowStar hRt hS hI hIn hcompat).preimage hι
  have hscal : ∀ p ∈ U, metricScalarAt (c₀.metric s₀) p = 0 := by
    intro p hp
    have hreg := limitRowStar_subset_regularPart hRt hS hI hIn hcompat hp
    obtain ⟨hsw, -⟩ := hp
    exact metricScalarAt_eq_zero_of_metricRicciAt_eq_zero _
      (hflat c₀ s₀ (interior_subset h₀) p ⟨hreg, hsw.1, hsw.2⟩)
  let x₁ := c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)
  have hs₀x : s₀ < x₁.time := h01
  let D1 : c₀.Carrier → ℝ := fun p => deriv (fun σ => c₁.chartValue (fun x =>
    R.flow.regularPartHeatKernel x (c₀.toSpaceTime (p, ⟨s₀, interior_subset h₀⟩))) σ p₁) s₁
  let D0 : c₀.Carrier → ℝ := fun p =>
    deriv (fun σ => c₀.chartValue (R.flow.regularPartHeatKernel x₁) σ p) s₀
  have hD1 : Continuous D1 :=
    continuous_deriv_chartValue_kernel_left hRo hRl c₁ c₀ h₁ h₀ h0 hs₁0 h01 p₁
  obtain ⟨hk, hder⟩ := hasDerivAt_chartValue_kernel_right_eq hRo hRl x₁ c₀ h₀ hs₀x
  have hD0 : ContinuousOn D0 U := by
    have hc : Continuous fun p => -(sliceLaplacian c₀.metric s₀
        (c₀.chartValue (R.flow.regularPartHeatKernel x₁) s₀) p) :=
      (contMDiff_laplacian_leviCivita (c₀.metric s₀) hk).continuous.neg
    refine hc.continuousOn.congr fun p hp => ?_
    simp only [D0, (hder p).deriv, hscal p hp, zero_mul, sub_zero]
  have hint : ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v →
      HasCompactSupport v → tsupport v ⊆ U →
      ∫ p, v p * (D1 + D0) p ∂riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀) =
        0 := by
    intro v hv hvc hvU
    have : BorelSpace c₀.Carrier := ⟨rfl⟩
    have : IsFiniteMeasureOnCompacts
        (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
    have hi1 : Integrable (fun p => v p * D1 p)
        (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
      (hv.continuous.mul hD1).integrable_of_hasCompactSupport hvc.mul_right
    have hi0 : Integrable (fun p => v p * D0 p)
        (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
      (continuous_mul_of_tsupport_subset hU hv.continuous hD0 hvU).integrable_of_hasCompactSupport
        hvc.mul_right
    simp only [Pi.add_apply, mul_add]
    rw [integral_add hi1 hi0]
    rw [thm1560KernelWeakLeft_of_chart hW hlim hB hZ hlt hS hκ A hflat c₁ c₀ h₁ h₀ h01 p₁ hx₁
      v hv hvc hvU]
    rw [integral_mul_deriv_chartValue_kernel_right hRo hRl x₁ c₀ h₀ hs₀x hv hvc
      (fun p hp => hscal p (hvU hp))]
    simp only [c₀.chartValue_of_mem _ (interior_subset h₀)]
    exact add_neg_cancel _
  have key := eq_zero_of_forall_integral_mul_eq_zero (c₀.metric s₀) hU
    (hD1.continuousOn.add hD0) hint hx₀
  rw [← hd₁.deriv, ← hd₀.deriv]
  exact key

/-- **Theorem 15.60, conclusion (2) (`eq_K_dt_invariant` on `ℛ_{(a,0)}`), over the local
charts, `ℛ ⊆ ℛ*` and the chart child** (copy of `thm1560KernelIdentity_of_glue`). -/
theorem thm1560KernelIdentity_of_localCharts (hlc : LimitRowLocalChartsAlongStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hW : Thm1560KernelWeakLeftChartStatement.{u} E) :
    Thm1560KernelIdentityStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hflat c₁ c₀ s₁ s₀ h₁ h₀ h01 p₁ p₀ hx₁ hx₀
  have ha : a < 0 := hx₁.2.1.trans hx₁.2.2
  have hI := fun o => hS.ordConnected_times o
  have hIn := limitRowWindow_nontrivial ha hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  obtain ⟨ns, hns, ⟨A⟩⟩ := hlc Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat id strictMono_id
  obtain ⟨d₁, hd₁⟩ := exists_hasDerivAt_chartValue_kernel_left hRo hRl hx₀.1 c₁ h₁ h0
    hx₁.2.2 h01 p₁
  obtain ⟨d₀, hd₀⟩ := exists_hasDerivAt_chartValue_kernel_right hRo hRl
    (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)) c₀ h₀ h01 p₀
  exact ⟨d₁, d₀, hd₁, hd₀, thm1560KernelTimeDeriv_of_localCharts hW hlim hB hZ hlt hS
    (strictMono_id.comp hns) A hflat c₁ c₀ s₁ s₀ h₁ h₀ h01 p₁ p₀
    (thm1550Reg_subset_limitRowStar hstar hlim hZ hS hI hIn hcompat hx₁)
    (thm1550Reg_subset_limitRowStar hstar hlim hZ hS hI hIn hcompat hx₀) d₁ d₀ hd₁ hd₀⟩

end RicciFlow.Bamler.Structure
