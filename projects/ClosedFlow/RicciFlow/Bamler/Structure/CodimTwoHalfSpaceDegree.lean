/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoStaticConeGeneric
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Image
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LocalInvertibility
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Algebra
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The half-space degree contradiction (step 4 of Prop 16.1)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_2`, lines 5947–5976.

`CodimTwoHalfSpaceDegreeStatementGen E n` (model-generic) and
`CodimTwoHalfSpaceDegreeStatement n` (at `ℝⁿ`) are closed over two named
children, both general facts about smooth maps of a closed `n`-manifold into
`ℝⁿ = ℝ × ℝᵏ`:

* `SmoothMapEvenFiberStatement` (the mod-2 degree): almost every value has a
  finite fibre of even cardinality.
* `SmoothMapImageVolumeStatement` (area formula with Hadamard's inequality):
  the Lebesgue measure of the image of a measurable set is at most the integral
  of `|∇u₀| ∏ |∇uⱼ|` against the Riemannian volume.

Everything else is proved here. `Gₘ = φ ∘ ψ ∘ (s, y ↦ (s², y))⁻¹` converges
smoothly to the identity on `{q > 0}`, so it is eventually injective on a convex
compact set containing the tight part and covers a fixed box `B`; by the even
fibre count almost every value of `B` has a second preimage outside the chart
image `V`. On `φ⁻¹(B)` the potential is bounded, so the kernel density is
bounded below; Hölder with the `L^{4n}`/`L²` gradient bounds gives
`|B| ≲ ν(V^c)^{(n+1)/4n} ≤ η^{(n+1)/4n}` for every `η > 0`, contradicting `|B| > 0`.
The injectivity of the charts (`chart_injOn`) is not needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (mod-2 degree).** A smooth map from a closed manifold modelled on
`E`, `dim E = n = k + 1`, to `ℝ × ℝᵏ` has, at almost every value, a finite fibre
of even cardinality. Source of truth: by Sard almost every value is regular; at
a regular value the fibre is finite, its parity is the mod-2 degree, which is
the same at all regular values (`ℝⁿ` is connected) and vanishes at a value
outside the compact image (Milnor, *Topology from the differentiable
viewpoint*, §4). -/
def SmoothMapEvenFiberStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n k : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M],
    Module.finrank ℝ E = n → k + 1 = n → ∀ φ : M → ℝ × (Fin k → ℝ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × (Fin k → ℝ)) ∞ φ →
    ∀ᵐ v ∂(volume : Measure (ℝ × (Fin k → ℝ))),
      (φ ⁻¹' {v}).Finite ∧ Even (φ ⁻¹' {v}).ncard

/-- **Child (area formula with Hadamard's inequality).** For smooth
`u₀, u₁, …, u_k` on a closed Riemannian manifold modelled on `E`,
`dim E = n = k + 1`, the Lebesgue measure of the image of a measurable set `S`
under `(u₀, u)` is at most `∫_S |∇u₀| ∏ⱼ |∇uⱼ| dvol_g`. Source of truth: in a
chart the area inequality `|φ(S)| ≤ ∫_S |det Dφ|` (Federer 3.2.3),
`|det Dφ| / √det g = √det(⟨∇uₐ, ∇u_b⟩_g)`, and Hadamard's inequality bounds the
Gram determinant by `∏ |∇uₐ|²`. -/
def SmoothMapImageVolumeStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n k : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M],
    letI : MeasurableSpace M := borel M
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M),
    Module.finrank ℝ E = n → k + 1 = n → ∀ (u₀ : M → ℝ) (u : Fin k → M → ℝ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u₀ → (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u j)) →
    ∀ S : Set M, MeasurableSet S →
    volume ((fun x => (u₀ x, fun j => u j x)) '' S) ≤
      ∫⁻ x in S, ENNReal.ofReal
        (Real.sqrt (g.inner x (gradientFun g u₀ x) (gradientFun g u₀ x)) *
          ∏ j, Real.sqrt (g.inner x (gradientFun g (u j) x) (gradientFun g (u j) x)))
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g

/-! ## Euclidean helpers -/

/-- The limit map `(s, y) ↦ (s², y)` of `φᵢ ∘ ψᵢ` on the half-space. -/
def halfSpaceModel (k : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin k)) : ℝ × (Fin k → ℝ) :=
  (z.1 ^ 2, fun j => z.2 j)

/-- The inverse `(q, y) ↦ (√q, y)` of `halfSpaceModel` on `{q > 0}`. -/
def halfSpaceModelInv (k : ℕ) (v : ℝ × (Fin k → ℝ)) : ℝ × EuclideanSpace ℝ (Fin k) :=
  (Real.sqrt v.1, WithLp.toLp 2 v.2)

theorem halfSpaceModelInv_model {k : ℕ} {z : ℝ × EuclideanSpace ℝ (Fin k)} (hz : 0 < z.1) :
    halfSpaceModelInv k (halfSpaceModel k z) = z := by
  simp [halfSpaceModelInv, halfSpaceModel, Real.sqrt_sq hz.le]

theorem halfSpaceModel_inv {k : ℕ} {v : ℝ × (Fin k → ℝ)} (hv : 0 < v.1) :
    halfSpaceModel k (halfSpaceModelInv k v) = v := by
  simp [halfSpaceModelInv, halfSpaceModel, Real.sq_sqrt hv.le]

theorem contDiff_halfSpaceModel (k : ℕ) : ContDiff ℝ ∞ (halfSpaceModel k) :=
  (contDiff_fst.pow 2).prodMk (contDiff_pi.mpr fun _ => (contDiff_piLp_apply 2).comp contDiff_snd)

theorem contDiffOn_halfSpaceModelInv (k : ℕ) :
    ContDiffOn ℝ ∞ (halfSpaceModelInv k) {v | 0 < v.1} :=
  (contDiffOn_fst.sqrt fun _ hv => (ne_of_gt hv)).prodMk
    (PiLp.contDiff_toLp.comp contDiff_snd).contDiffOn

theorem mapsTo_halfSpaceModelInv (k : ℕ) :
    MapsTo (halfSpaceModelInv k) {v | 0 < v.1} {z | 0 < z.1} :=
  fun _ hv => Real.sqrt_pos.mpr hv

theorem mapsTo_halfSpaceModel (k : ℕ) :
    MapsTo (halfSpaceModel k) {z | 0 < z.1} {v | 0 < v.1} :=
  fun z hz => show 0 < z.1 ^ 2 from pow_pos hz 2

/-- A compact subset of `{v₁ > 0}` lies in a convex compact subset of it. -/
theorem exists_convex_compact_superset {k : ℕ} {C : Set (ℝ × (Fin k → ℝ))}
    (hC : IsCompact C) (hCU : C ⊆ {v | 0 < v.1}) :
    ∃ K, IsCompact K ∧ Convex ℝ K ∧ C ⊆ K ∧ K ⊆ {v | 0 < v.1} := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isCompact_empty, convex_empty, empty_subset _, empty_subset _⟩
  obtain ⟨w, hw, hmin⟩ := hC.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hconv : Convex ℝ {v : ℝ × (Fin k → ℝ) | w.1 ≤ v.1} := by
    intro x hx z hz a b ha hb hab
    have hx' : w.1 ≤ x.1 := hx
    have hz' : w.1 ≤ z.1 := hz
    change w.1 ≤ a * x.1 + b * z.1
    calc w.1 = a * w.1 + b * w.1 := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x.1 + b * z.1 := by gcongr
  refine ⟨{v | w.1 ≤ v.1} ∩ Metric.closedBall 0 R,
    (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const continuous_fst),
    hconv.inter (convex_closedBall 0 R), fun v hv => ⟨hmin hv, hR hv⟩, ?_⟩
  intro v hv
  exact lt_of_lt_of_le (hCU hw) (show w.1 ≤ v.1 from hv.1)

/-- A convergent sequence of constants converges smoothly on compacts. -/
theorem mapCInfConvergence_const_seq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} {c : ℕ → ℝ} {c₀ : ℝ} (h : Tendsto c atTop (𝓝 c₀)) :
    MapCInfConvergenceOnCompacts U (fun i (_ : P) => c i) (fun _ => c₀) := by
  intro K _ _ p ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine ⟨N, fun i hi r _ x _ => ?_⟩
  unfold mapDerivNorm
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [norm_iteratedFDeriv_zero]
    exact (by simpa [dist_eq_norm] using hN i hi : ‖c i - c₀‖ < ε).le
  · simp [iteratedFDeriv_const_of_ne hr.ne', hε.le]

/-- A finite fibre of even cardinality meeting `V` in exactly one point has a
point outside `V`. -/
theorem exists_not_mem_of_even_fiber {α β : Type*} (φ : α → β) (V : Set α) {v : β} {x₀ : α}
    (hx₀ : x₀ ∈ V) (hφ : φ x₀ = v) (huniq : ∀ x ∈ V, φ x = v → x = x₀)
    (heven : Even (φ ⁻¹' {v}).ncard) : ∃ x, x ∉ V ∧ φ x = v := by
  by_contra hcon
  push Not at hcon
  have hfib : φ ⁻¹' {v} = {x₀} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      by_cases hxV : x ∈ V
      · exact huniq x hxV hx
      · exact absurd hx (hcon x hxV)
    · rintro rfl
      exact hφ
  rw [hfib, ncard_singleton] at heven
  exact Nat.not_even_one heven

/-- If `x ≤ ηʳ A` for every `η > 0`, with `A` finite and `r > 0`, then `x = 0`. -/
theorem eq_zero_of_le_rpow_mul {x A : ℝ≥0∞} (hA : A ≠ ⊤) {r : ℝ} (hr : 0 < r)
    (h : ∀ η : ℝ, 0 < η → x ≤ ENNReal.ofReal η ^ r * A) : x = 0 := by
  have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := ((ENNReal.continuous_rpow_const (y := r)).tendsto 0).comp h1
  rw [ENNReal.zero_rpow_of_pos hr] at h2
  have h3 : Tendsto (fun η : ℝ => ENNReal.ofReal η ^ r * A) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hA)
  exact nonpos_iff_eq_zero.mp
    (ge_of_tendsto h3 (eventually_nhdsWithin_of_forall fun η hη => h η hη))

/-! ## Measure helpers -/

/-- A density bounded below by `c` on `S` compares the set integrals. -/
theorem const_mul_setLIntegral_le_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ρ h : α → ℝ≥0∞} (hρ : Measurable ρ) (hh : Measurable h) {S : Set α}
    (hS : MeasurableSet S) {c : ℝ≥0∞} (hc : ∀ x ∈ S, c ≤ ρ x) :
    c * ∫⁻ x in S, h x ∂μ ≤ ∫⁻ x in S, h x ∂(μ.withDensity ρ) := by
  rw [setLIntegral_withDensity_eq_setLIntegral_mul μ hρ hh hS, ← lintegral_const_mul c hh]
  refine lintegral_mono_ae ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun x hx => ?_))
  exact mul_le_mul' (hc x hx) le_rfl

/-- Hölder for `√a ∏ⱼ √bⱼ` with exponents `1/2`, `1/(4n)` (on `b^{2n}`) and the
remaining `(n+1)/(4n)` on the total mass, where `n = k + 1`. -/
theorem lintegral_sqrt_mul_prod_sqrt_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {k n : ℕ} (hkn : k + 1 = n) {a : α → ℝ} {b : Fin k → α → ℝ}
    (ha : Measurable a) (hb : ∀ j, Measurable (b j))
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ j x, 0 ≤ b j x) :
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (a x) * ∏ j, Real.sqrt (b j x)) ∂μ ≤
      μ univ ^ (((n : ℝ) + 1) / (4 * n)) * (∫⁻ x, ENNReal.ofReal (a x) ∂μ) ^ (1 / 2 : ℝ) *
        ∏ j, (∫⁻ x, ENNReal.ofReal (b j x ^ (2 * n)) ∂μ) ^ (1 / (4 * (n : ℝ))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkR : (k : ℝ) = n - 1 := by
    have : ((k + 1 : ℕ) : ℝ) = n := by exact_mod_cast hkn
    push_cast at this
    linarith
  let f : Option (Option (Fin k)) → α → ℝ≥0∞ := fun o =>
    Option.elim o (fun _ => 1) fun o' =>
      Option.elim o' (fun x => ENNReal.ofReal (a x)) fun j x => ENNReal.ofReal (b j x ^ (2 * n))
  let p : Option (Option (Fin k)) → ℝ := fun o =>
    Option.elim o (((n : ℝ) + 1) / (4 * n)) fun o' =>
      Option.elim o' (1 / 2) fun _ => 1 / (4 * (n : ℝ))
  have hf : ∀ o ∈ (Finset.univ : Finset (Option (Option (Fin k)))), AEMeasurable (f o) μ := by
    rintro (_ | _ | j) _
    · exact measurable_const.aemeasurable
    · exact ha.ennreal_ofReal.aemeasurable
    · exact ((hb j).pow_const _).ennreal_ofReal.aemeasurable
  have hp : ∑ o ∈ (Finset.univ : Finset (Option (Option (Fin k)))), p o = 1 := by
    simp only [p, Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hkR]
    field_simp
    ring
  have h2p : ∀ o ∈ (Finset.univ : Finset (Option (Option (Fin k)))), 0 ≤ p o := by
    rintro (_ | _ | j) _ <;> simp only [p, Option.elim_none, Option.elim_some] <;> positivity
  have key := ENNReal.lintegral_prod_norm_pow_le Finset.univ hf hp h2p
  simp only [Fintype.prod_option, f, p, Option.elim_none, Option.elim_some, lintegral_one,
    ENNReal.one_rpow, one_mul] at key
  refine le_trans (le_of_eq ?_) (key.trans_eq (by ring))
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_prod_of_nonneg
      (fun j _ => Real.sqrt_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (ha0 x) (by norm_num), ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (hb0 j x) _) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (hb0 j x), Real.sqrt_eq_rpow]
  congr 2
  push_cast
  field_simp
  ring

section Gen
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## Row facts at a window time -/

namespace CodimTwoBadRowGen

variable {n : ℕ} {Y : ℝ}

/-- The source's `φ = (q, y)` at time `t`, with `q` first. -/
def degreeMap (X : CodimTwoBadRowGen.{u} E n Y) (y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ)
    (t : ℝ) (x : X.M) : ℝ × (Fin (codimTwoSplitDim n) → ℝ) :=
  (X.radial y t x, fun j => y j t x)

theorem lt_of_mem_window (X : CodimTwoBadRowGen.{u} E n Y) {t : ℝ}
    (ht : t ∈ Icc (splittingStart X.T X.tolerance 1) (splittingEnd X.T X.tolerance 1)) :
    t < X.T := by
  have h0 := X.tolerance_mem.1
  have h2 := ht.2
  simp only [splittingEnd, one_pow, mul_one] at h2
  linarith

theorem mem_window_of_age (X : CodimTwoBadRowGen.{u} E n Y) {age : ℝ} (hage : age ∈ Ioo (1 : ℝ) 2)
    (htol : X.tolerance < 1 / 2) :
    X.T - age ∈ Icc (splittingStart X.T X.tolerance 1) (splittingEnd X.T X.tolerance 1) := by
  have h0 := X.tolerance_mem.1
  have hinv : 2 < X.tolerance⁻¹ := by
    rw [inv_eq_one_div]
    exact (lt_div_iff₀ h0).mpr (by linarith)
  simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
  constructor <;> linarith [hage.1, hage.2]

theorem isEvolvingHeatKernel_of_mem_window (X : CodimTwoBadRowGen.{u} E n Y) {t : ℝ}
    (ht : t ∈ Icc (splittingStart X.T X.tolerance 1) (splittingEnd X.T X.tolerance 1)) :
    IsEvolvingHeatKernel X.S.base.metric t X.T X.K :=
  X.kernel t X.T (X.lt_of_mem_window ht) fun _ hs => X.window ⟨ht.1.trans hs.1, hs.2⟩

theorem potential_contMDiff (X : CodimTwoBadRowGen.{u} E n Y) {t : ℝ}
    (ht : t ∈ Icc (splittingStart X.T X.tolerance 1) (splittingEnd X.T X.tolerance 1)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (X.potential t) :=
  kernelPotential_contMDiff (X.isEvolvingHeatKernel_of_mem_window ht) le_rfl
    (X.lt_of_mem_window ht) le_rfl X.p

theorem degreeMap_contMDiff (X : CodimTwoBadRowGen.{u} E n Y)
    {y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ}
    (hy : IsStrongSplittingMap X.S.base.metric X.K X.T X.tolerance 1 X.p y) {t : ℝ}
    (ht : t ∈ Icc (splittingStart X.T X.tolerance 1) (splittingEnd X.T X.tolerance 1)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × (Fin (codimTwoSplitDim n) → ℝ)) ∞
      (X.degreeMap y t) := by
  have hyj : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t) :=
    fun j => splitting_component_contMDiff (hy.smooth j) ht
  have hbase : ContMDiff 𝓘(ℝ, E)
      𝓘(ℝ, ℝ × (Fin (codimTwoSplitDim n) → ℝ)) ∞
      (fun x => (X.potential t x, fun j => y j t x)) :=
    (X.potential_contMDiff ht).prodMk_space (contMDiff_pi_space.mpr hyj)
  have hH : ContDiff ℝ ∞ (fun w : ℝ × (Fin (codimTwoSplitDim n) → ℝ) =>
      (4 * (X.T - t) * (w.1 - X.unitEntropy) - ∑ j, w.2 j ^ 2, w.2)) :=
    ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).sub
      (ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).comp contDiff_snd).pow 2)).prodMk
      contDiff_snd
  exact hH.contMDiff.comp hbase

theorem radial_contMDiff (X : CodimTwoBadRowGen.{u} E n Y)
    {y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ}
    (hy : IsStrongSplittingMap X.S.base.metric X.K X.T X.tolerance 1 X.p y) {t : ℝ}
    (ht : t ∈ Icc (splittingStart X.T X.tolerance 1) (splittingEnd X.T X.tolerance 1)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (X.radial y t) :=
  contDiff_fst.contMDiff.comp (X.degreeMap_contMDiff hy ht)

/-- On `{f ≤ F}` the kernel density is at least `e^{-F} (4π(T - t))^{-n/2}`. -/
theorem exp_le_kernel (X : CodimTwoBadRowGen.{u} E n Y) (hE : Module.finrank ℝ E = n) {t : ℝ}
    (ht : t ∈ Icc (splittingStart X.T X.tolerance 1) (splittingEnd X.T X.tolerance 1))
    {x : X.M} {F : ℝ} (hF : X.potential t x ≤ F) :
    Real.exp (-F - (n : ℝ) / 2 * Real.log (4 * Real.pi * (X.T - t))) ≤ X.K X.p X.T x t := by
  have hpos : 0 < X.K X.p X.T x t :=
    (X.isEvolvingHeatKernel_of_mem_window ht).positive t X.T le_rfl (X.lt_of_mem_window ht)
      le_rfl X.p x
  have heq : X.K X.p X.T x t = Real.exp (-(X.potential t x) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * (X.T - t))) := by
    simp only [potential, kernelPotential, hE]
    rw [show ∀ a b : ℝ, -(-a - b) - b = a from fun a b => by ring, Real.exp_log hpos]
  rw [heq]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The integrand `|∇q| ∏ⱼ |∇yʲ|` of the area formula. -/
def gradDensity (X : CodimTwoBadRowGen.{u} E n Y) (y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ)
    (t : ℝ) (x : X.M) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (X.gradSq t (X.radial y t) x) *
    ∏ j, Real.sqrt (X.gradSq t (y j t) x))

private theorem inner_self_nonneg' (X : CodimTwoBadRowGen.{u} E n Y) (t : ℝ) (x : X.M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ (X.S.base.metric t).inner x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact ((X.S.base.metric t).pos x v hv).le

/-- **The estimate on one row.** If almost every value in `B` has a preimage
outside `V`, the potential is at most `F` on `φ⁻¹(B)`, and the gradient bounds
hold, then `e^{-F} (4π(T-t))^{-n/2} |B| ≤ ν(V^c)^{(n+1)/4n} C^{1/2} ∏ C^{1/4n}`. -/
theorem density_mul_volume_le (hArea : SmoothMapImageVolumeStatement.{u, uE})
    (X : CodimTwoBadRowGen.{u} E n Y) (hE : Module.finrank ℝ E = n)
    {y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ}
    (hy : IsStrongSplittingMap X.S.base.metric X.K X.T X.tolerance 1 X.p y) {t : ℝ}
    (ht : t ∈ Icc (splittingStart X.T X.tolerance 1) (splittingEnd X.T X.tolerance 1))
    (hk : codimTwoSplitDim n + 1 = n) {B : Set (ℝ × (Fin (codimTwoSplitDim n) → ℝ))}
    (hB : MeasurableSet B) {V : Set X.M} (hV : MeasurableSet V)
    (hcover : ∀ᵐ v ∂volume, v ∈ B → ∃ x, x ∉ V ∧ X.degreeMap y t x = v)
    {F η C : ℝ} (hF : ∀ x, X.degreeMap y t x ∈ B → X.potential t x ≤ F)
    (hν : X.sliceMeasure t Vᶜ ≤ ENNReal.ofReal η)
    (hgy : ∀ j, ∫⁻ x, ENNReal.ofReal (X.gradSq t (y j t) x ^ (2 * n)) ∂X.sliceMeasure t ≤
      ENNReal.ofReal C)
    (hgq : ∫⁻ x, ENNReal.ofReal (X.gradSq t (X.radial y t) x) ∂X.sliceMeasure t ≤
      ENNReal.ofReal C) :
    ENNReal.ofReal (Real.exp (-F - (n : ℝ) / 2 * Real.log (4 * Real.pi * (X.T - t)))) *
        volume B ≤
      ENNReal.ofReal η ^ (((n : ℝ) + 1) / (4 * n)) *
        (ENNReal.ofReal C ^ (1 / 2 : ℝ) *
          ∏ _j : Fin (codimTwoSplitDim n), ENNReal.ofReal C ^ (1 / (4 * (n : ℝ)))) := by
  have hφc : Continuous (X.degreeMap y t) := (X.degreeMap_contMDiff hy ht).continuous
  have hSm : MeasurableSet (X.degreeMap y t ⁻¹' B ∩ Vᶜ) := (hφc.measurable hB).inter hV.compl
  have hmeas : ∀ u : X.M → ℝ, Measurable (X.gradSq t u) :=
    fun u => measurable_inner_gradientFun (X.S.base.metric t) u u
  have hhm : Measurable (X.gradDensity y t) :=
    (((hmeas _).sqrt).mul (Finset.measurable_prod _ fun j _ => (hmeas _).sqrt)).ennreal_ofReal
  -- step 1: the image covers `B` up to a null set
  have h1 : volume B ≤ volume (X.degreeMap y t '' (X.degreeMap y t ⁻¹' B ∩ Vᶜ)) := by
    refine measure_mono_ae ?_
    filter_upwards [hcover] with v hv hvB
    obtain ⟨x, hxV, hxv⟩ := hv hvB
    exact ⟨x, ⟨show X.degreeMap y t x ∈ B from hxv ▸ hvB, hxV⟩, hxv⟩
  -- step 2: the area formula
  have h2 : volume (X.degreeMap y t '' (X.degreeMap y t ⁻¹' B ∩ Vᶜ)) ≤
      ∫⁻ x in X.degreeMap y t ⁻¹' B ∩ Vᶜ, X.gradDensity y t x ∂sliceVolume X.S.base.metric t :=
    hArea E n (codimTwoSplitDim n) X.M (X.S.base.metric t) hE hk (X.radial y t) (fun j => y j t)
      (X.radial_contMDiff hy ht) (fun j => splitting_component_contMDiff (hy.smooth j) ht) _ hSm
  -- step 3: the density is bounded below on `S`
  have hlt := X.lt_of_mem_window ht
  have hKc : Continuous fun x => X.K X.p X.T x t :=
    ((X.isEvolvingHeatKernel_of_mem_window ht).smooth.contMDiff_spatial le_rfl hlt
      le_rfl).continuous.comp (continuous_const.prodMk continuous_id)
  have h3 : ENNReal.ofReal (Real.exp (-F - (n : ℝ) / 2 * Real.log (4 * Real.pi * (X.T - t)))) *
      ∫⁻ x in X.degreeMap y t ⁻¹' B ∩ Vᶜ, X.gradDensity y t x ∂sliceVolume X.S.base.metric t ≤
      ∫⁻ x in X.degreeMap y t ⁻¹' B ∩ Vᶜ, X.gradDensity y t x ∂X.sliceMeasure t := by
    rw [sliceMeasure, conjugateKernelMeasure_of_lt _ _ hlt]
    exact const_mul_setLIntegral_le_withDensity _ hKc.measurable.ennreal_ofReal hhm hSm
      fun x hx => ENNReal.ofReal_le_ofReal (X.exp_le_kernel hE ht (hF x hx.1))
  -- step 4: Hölder
  have h4 := lintegral_sqrt_mul_prod_sqrt_le
    ((X.sliceMeasure t).restrict (X.degreeMap y t ⁻¹' B ∩ Vᶜ)) hk
    (a := X.gradSq t (X.radial y t)) (b := fun j => X.gradSq t (y j t))
    (hmeas _) (fun j => hmeas _) (fun x => X.inner_self_nonneg' t x _)
    (fun j x => X.inner_self_nonneg' t x _)
  have hmass : (X.sliceMeasure t).restrict (X.degreeMap y t ⁻¹' B ∩ Vᶜ) univ ≤
      ENNReal.ofReal η := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans hν
  have hrestr : ∀ f : X.M → ℝ≥0∞,
      ∫⁻ x, f x ∂(X.sliceMeasure t).restrict (X.degreeMap y t ⁻¹' B ∩ Vᶜ) ≤
      ∫⁻ x, f x ∂X.sliceMeasure t := fun f => lintegral_mono' Measure.restrict_le_self le_rfl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h5 : ∫⁻ x in X.degreeMap y t ⁻¹' B ∩ Vᶜ, X.gradDensity y t x ∂X.sliceMeasure t ≤
      ENNReal.ofReal η ^ (((n : ℝ) + 1) / (4 * n)) *
        (ENNReal.ofReal C ^ (1 / 2 : ℝ) *
          ∏ _j : Fin (codimTwoSplitDim n), ENNReal.ofReal C ^ (1 / (4 * (n : ℝ)))) := by
    refine h4.trans ?_
    rw [mul_assoc]
    refine mul_le_mul' (ENNReal.rpow_le_rpow hmass (by positivity))
      (mul_le_mul' (ENNReal.rpow_le_rpow ((hrestr _).trans hgq) (by norm_num))
        (Finset.prod_le_prod fun j _ =>
          ENNReal.rpow_le_rpow ((hrestr _).trans (hgy j)) (by positivity)))
  exact (mul_le_mul' le_rfl (h1.trans h2)).trans (h3.trans h5)

end CodimTwoBadRowGen

/-! ## Assembly -/

/-- **The half-space degree contradiction (lines 5947–5976), generic model, over
its two children.** -/
theorem codimTwoHalfSpaceDegreeGen_of_children (n : ℕ)
    (hDeg : SmoothMapEvenFiberStatement.{u, uE})
    (hArea : SmoothMapImageVolumeStatement.{u, uE}) :
    CodimTwoHalfSpaceDegreeStatementGen.{u} E n := by
  intro hE Y X y htol hy L hcard
  -- dimension: no bad rows in dimension `≤ 1`
  have hn : 2 ≤ n := by
    by_contra h
    have hb := (X 0).bad
    rw [curvatureRadius_eq_top_of_finrank_le_one (X 0).S (by omega) _ _] at hb
    exact absurd hb (not_lt.mpr le_top)
  have hk : codimTwoSplitDim n + 1 = n := by
    change ((n : ℤ) - 1).toNat + 1 = n
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
    omega
  -- the unique link point
  obtain ⟨a⟩ := L.link_nonempty
  have honly : ∀ a' : L.Link, a' = a := fun a' => Fintype.card_le_one_iff.mp hcard.le a' a
  -- the window holds from some index on
  have htolL : Tendsto (fun i => (X (L.subsequence i)).tolerance) atTop (𝓝 0) :=
    htol.comp L.strictMono.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htolL.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2)))
  have hwin : ∀ m : ℕ, (X (L.subsequence (m + N))).T - L.age ∈
      Icc (splittingStart (X (L.subsequence (m + N))).T (X (L.subsequence (m + N))).tolerance 1)
        (splittingEnd (X (L.subsequence (m + N))).T
          (X (L.subsequence (m + N))).tolerance 1) :=
    fun m => (X (L.subsequence (m + N))).mem_window_of_age L.age_mem (hN _ (by omega))
  have hsh : StrictMono fun m : ℕ => m + N := fun _ _ h => Nat.add_lt_add_right h N
  have hage0 : 0 < L.age := by linarith [L.age_mem.1]
  set Us : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))) := {z | 0 < z.1} with hUs_def
  set Ut : Set (ℝ × (Fin (codimTwoSplitDim n) → ℝ)) := {v | 0 < v.1} with hUt_def
  have hUs : IsOpen Us := isOpen_lt continuous_const continuous_fst
  have hUt : IsOpen Ut := isOpen_lt continuous_const continuous_fst
  -- the composites `Φₘ = φ ∘ ψ` and their smoothness
  let Φ : ℕ → ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)) →
      ℝ × (Fin (codimTwoSplitDim n) → ℝ) := fun m z =>
    (X (L.subsequence (m + N))).degreeMap (y (L.subsequence (m + N)))
      ((X (L.subsequence (m + N))).T - L.age) (L.chart (m + N) a z)
  have hsmooth : ∀ m {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : (X (L.subsequence
      (m + N))).M → G), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ f →
      ContDiffOn ℝ ∞ (fun z => f (L.chart (m + N) a z)) Us := fun m _ _ _ f hf =>
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (L.chart_smooth (m + N) a))
  have hΦc : ∀ m, ContDiffOn ℝ ∞ (Φ m) Us := fun m =>
    hsmooth m _ ((X _).degreeMap_contMDiff (hy _) (hwin m))
  -- convergence of `Φₘ` to `(s, y) ↦ (s², y)`
  have hFc := (L.potential_converges a).comp_subseq hsh
  have hYc := fun j => (L.coordinate_converges a j).comp_subseq hsh
  have hWc : MapCInfConvergenceOnCompacts Us
      (fun m (_ : ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))) =>
        (X (L.subsequence (m + N))).unitEntropy)
      (fun _ => L.entropy) :=
    mapCInfConvergence_const_seq (L.entropy_converges.comp (tendsto_add_atTop_nat N))
  have hFsm : ∀ m, ContDiffOn ℝ ∞ (fun z => (X (L.subsequence (m + N))).potential
      ((X (L.subsequence (m + N))).T - L.age) (L.chart (m + N) a z)) Us :=
    fun m => hsmooth m _ ((X _).potential_contMDiff (hwin m))
  have hYsm : ∀ j m, ContDiffOn ℝ ∞ (fun z => y (L.subsequence (m + N)) j
      ((X (L.subsequence (m + N))).T - L.age) (L.chart (m + N) a z)) Us :=
    fun j m => hsmooth m _ (splitting_component_contMDiff ((hy _).smooth j) (hwin m))
  have hFinf : ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)) =>
        L.entropy + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * L.age))
      Us :=
    (contDiff_const.add (((contDiff_fst.pow 2).add
      ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const _)).contDiffOn
  have hYinf : ∀ j : Fin (codimTwoSplitDim n),
      ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)) => z.2 j) Us :=
    fun _ => ((contDiff_piLp_apply 2).comp contDiff_snd).contDiffOn
  have hYpi := mapCInfConvergence_pi hUs hYc hYsm hYinf
  have hWY := mapCInfConvergence_prodMk hUs hWc hYpi (fun _ => contDiffOn_const)
    contDiffOn_const (fun m => contDiffOn_pi.mpr fun j => hYsm j m)
    (contDiffOn_pi.mpr hYinf)
  have hΨ := mapCInfConvergence_prodMk hUs hFc hWY hFsm hFinf
    (fun m => contDiffOn_const.prodMk (contDiffOn_pi.mpr fun j => hYsm j m))
    (contDiffOn_const.prodMk (contDiffOn_pi.mpr hYinf))
  let H : ℝ × ℝ × (Fin (codimTwoSplitDim n) → ℝ) → ℝ × (Fin (codimTwoSplitDim n) → ℝ) := fun w =>
    (4 * L.age * (w.1 - w.2.1) - ∑ j, w.2.2 j ^ 2, w.2.2)
  have hH : ContDiff ℝ ∞ H :=
    ((contDiff_const.mul (contDiff_fst.sub (contDiff_fst.comp contDiff_snd))).sub
      (ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).comp
        (contDiff_snd.comp contDiff_snd)).pow 2)).prodMk (contDiff_snd.comp contDiff_snd)
  have hΦH := hΨ.comp hUs isOpen_univ (mapCInfConvergence_const (U := univ) H)
    (fun m => (hFsm m).prodMk (contDiffOn_const.prodMk (contDiffOn_pi.mpr fun j => hYsm j m)))
    (hFinf.prodMk (contDiffOn_const.prodMk (contDiffOn_pi.mpr hYinf)))
    (fun _ => hH.contDiffOn) hH.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  have hΦconv : MapCInfConvergenceOnCompacts Us Φ (halfSpaceModel (codimTwoSplitDim n)) := by
    refine hΦH.congr hUs (fun m z _ => ?_) (fun z _ => ?_)
    · simp only [Φ, H, CodimTwoBadRowGen.degreeMap, CodimTwoBadRowGen.radial, sub_sub_cancel]
    · simp only [H, halfSpaceModel, EuclideanSpace.real_norm_sq_eq]
      refine Prod.ext ?_ rfl
      field_simp
      ring
  -- `Gₘ = Φₘ ∘ (model)⁻¹` converges to the identity on `{v₁ > 0}`
  let G : ℕ → ℝ × (Fin (codimTwoSplitDim n) → ℝ) → ℝ × (Fin (codimTwoSplitDim n) → ℝ) :=
    fun m v => Φ m (halfSpaceModelInv (codimTwoSplitDim n) v)
  have hGc : ∀ m, ContDiffOn ℝ ∞ (G m) Ut := fun m =>
    (hΦc m).comp (contDiffOn_halfSpaceModelInv (codimTwoSplitDim n))
      (mapsTo_halfSpaceModelInv (codimTwoSplitDim n))
  have hGconv : MapCInfConvergenceOnCompacts Ut G id := by
    have h := hΦconv.precomp hUt hUs (contDiffOn_halfSpaceModelInv (codimTwoSplitDim n))
      (mapsTo_halfSpaceModelInv (codimTwoSplitDim n)) hΦc
      (contDiff_halfSpaceModel (codimTwoSplitDim n)).contDiffOn
    exact h.congr hUt (fun _ _ _ => rfl) fun v hv => (halfSpaceModel_inv hv).symm
  -- the box `B` and a compact `L₀` whose image covers its closure
  let B : Set (ℝ × (Fin (codimTwoSplitDim n) → ℝ)) :=
    Ioo (1 : ℝ) 2 ×ˢ univ.pi fun _ => Ioo (-1 : ℝ) 1
  let Bc : Set (ℝ × (Fin (codimTwoSplitDim n) → ℝ)) :=
    Icc (1 : ℝ) 2 ×ˢ univ.pi fun _ => Icc (-1 : ℝ) 1
  have hBo : IsOpen B := isOpen_Ioo.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
  have hBne : B.Nonempty := ⟨(3 / 2, 0), by norm_num [B]⟩
  have hBBc : B ⊆ Bc := prod_mono Ioo_subset_Icc_self (pi_mono fun _ _ => Ioo_subset_Icc_self)
  have hBcc : IsCompact Bc := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hBcU : Bc ⊆ Ut := fun v hv => lt_of_lt_of_le one_pos hv.1.1
  obtain ⟨L₀, hL₀c, -, hL₀U, hL₀⟩ := hGconv.exists_compact_eventually_subset_image hUt
    (fun _ _ hLU => Eventually.of_forall fun m => (hGc m).mono hLU) hBcc hBcU
  -- the gradient constant and the potential bound on `φ⁻¹(B)`
  obtain ⟨C, hC⟩ := L.gradient_bound
  set F : ℝ := (L.entropy + 1) + (2 + (codimTwoSplitDim n)) / (4 * L.age) with hF_def
  have hW : ∀ᶠ i in atTop, (X (L.subsequence i)).unitEntropy ≤ L.entropy + 1 :=
    L.entropy_converges.eventually (ge_mem_nhds (by linarith))
  set c₀ : ℝ := Real.exp (-F - (n : ℝ) / 2 * Real.log (4 * Real.pi * L.age)) with hc₀
  set r : ℝ := ((n : ℝ) + 1) / (4 * n) with hr_def
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : 0 < r := by positivity
  set A : ℝ≥0∞ := ENNReal.ofReal C ^ (1 / 2 : ℝ) *
    ∏ _j : Fin (codimTwoSplitDim n), ENNReal.ofReal C ^ (1 / (4 * (n : ℝ))) with hA_def
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top) (ENNReal.prod_ne_top fun _ _ =>
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  -- the estimate for every `η > 0`
  have hmain : ∀ η : ℝ, 0 < η → ENNReal.ofReal c₀ * volume B ≤ ENNReal.ofReal η ^ r * A := by
    intro η hη
    obtain ⟨Kη, hKηc, hKηU, hKη⟩ := L.mass η hη
    have hMc : IsCompact (halfSpaceModel (codimTwoSplitDim n) '' Kη) :=
      hKηc.image (contDiff_halfSpaceModel (codimTwoSplitDim n)).continuous
    have hMU : halfSpaceModel (codimTwoSplitDim n) '' Kη ⊆ Ut := by
      rintro _ ⟨z, hz, rfl⟩
      exact mapsTo_halfSpaceModel (codimTwoSplitDim n) (hKηU hz)
    obtain ⟨K', hK'c, hK'cv, hK'sub, hK'U⟩ :=
      exists_convex_compact_superset (hL₀c.union hMc) (union_subset hL₀U hMU)
    have hinj := hGconv.eventually_injOn hUt hK'c hK'U hK'cv
      (Eventually.of_forall fun m => (hGc m).differentiableOn (by simp))
    obtain ⟨m, hmL₀, hminj, hmass, hgrad, hWm⟩ := (hL₀.and (hinj.and
      (((tendsto_add_atTop_nat N).eventually hKη).and
      (((tendsto_add_atTop_nat N).eventually hC).and
      ((tendsto_add_atTop_nat N).eventually hW))))).exists
    -- the row `i = m + N`
    set R := X (L.subsequence (m + N)) with hR
    set ψ := L.chart (m + N) a with hψ
    set t := R.T - L.age with ht
    set V : Set R.M := ψ '' (halfSpaceModelInv (codimTwoSplitDim n) '' K') with hV
    have hK''c : IsCompact (halfSpaceModelInv (codimTwoSplitDim n) '' K') :=
      hK'c.image_of_continuousOn
        ((contDiffOn_halfSpaceModelInv (codimTwoSplitDim n)).continuousOn.mono hK'U)
    have hK''U : halfSpaceModelInv (codimTwoSplitDim n) '' K' ⊆ Us := by
      rintro _ ⟨w, hw, rfl⟩
      exact mapsTo_halfSpaceModelInv (codimTwoSplitDim n) (hK'U hw)
    have hVc : IsCompact V :=
      hK''c.image_of_continuousOn ((L.chart_smooth (m + N) a).continuousOn.mono hK''U)
    have hKηV : ψ '' Kη ⊆ V := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨z, ⟨halfSpaceModel (codimTwoSplitDim n) z, hK'sub (Or.inr ⟨z, hz, rfl⟩), ?_⟩, rfl⟩
      exact halfSpaceModelInv_model (hKηU hz)
    have hνV : R.sliceMeasure t Vᶜ ≤ ENNReal.ofReal η := by
      refine (measure_mono ?_).trans hmass
      refine compl_subset_compl.mpr ((iUnion_subset fun a' => ?_).trans hKηV)
      rw [honly a']
    -- almost every value of `B` has a preimage outside `V`
    have hcover : ∀ᵐ v ∂volume, v ∈ B → ∃ x, x ∉ V ∧ R.degreeMap (y _) t x = v := by
      filter_upwards [hDeg E n (codimTwoSplitDim n) R.M hE hk (R.degreeMap (y _) t)
        (R.degreeMap_contMDiff (hy _) (hwin m))] with v hv hvB
      obtain ⟨w, hwL, hwv⟩ := hmL₀ (hBBc hvB)
      refine exists_not_mem_of_even_fiber _ V ⟨_, ⟨w, hK'sub (Or.inl hwL), rfl⟩, rfl⟩ hwv
        ?_ hv.2
      rintro x ⟨_, ⟨w', hw', rfl⟩, rfl⟩ hx
      have : w' = w := hminj hw' (hK'sub (Or.inl hwL)) (hx.trans hwv.symm)
      rw [this]
    -- the potential is bounded on `φ⁻¹(B)`
    have hFb : ∀ x, R.degreeMap (y _) t x ∈ B → R.potential t x ≤ F := by
      intro x hx
      obtain ⟨⟨_, hq2⟩, hyB⟩ := hx
      have hsq : ∑ j, y (L.subsequence (m + N)) j t x ^ 2 ≤ (codimTwoSplitDim n) := by
        calc ∑ j, y (L.subsequence (m + N)) j t x ^ 2
            ≤ ∑ _j : Fin (codimTwoSplitDim n), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => by
                have hj : y (L.subsequence (m + N)) j t x ∈ Ioo (-1 : ℝ) 1 := hyB j (mem_univ j)
                obtain ⟨hj1, hj2⟩ := hj
                nlinarith
          _ = (codimTwoSplitDim n) := by simp
      have hq : R.radial (y _) t x = 4 * L.age * (R.potential t x - R.unitEntropy) -
          ∑ j, y (L.subsequence (m + N)) j t x ^ 2 := by
        simp only [CodimTwoBadRowGen.radial, ht, sub_sub_cancel]
      change R.radial (y _) t x < 2 at hq2
      have hdiv : R.potential t x - R.unitEntropy ≤ (2 + (codimTwoSplitDim n)) / (4 * L.age) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hWm' : R.unitEntropy ≤ L.entropy + 1 := hWm
      rw [hF_def]
      linarith
    have hrow := R.density_mul_volume_le hArea hE (hy _) (hwin m) hk hBo.measurableSet
      hVc.isClosed.measurableSet hcover hFb hνV hgrad.1 hgrad.2
    have e : R.T - ((X (L.subsequence (m + N))).T - L.age) = L.age := sub_sub_cancel _ _
    rw [e] at hrow
    exact hrow
  have hzero := eq_zero_of_le_rpow_mul hA hr hmain
  have hc0 : ENNReal.ofReal c₀ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  exact hBo.measure_ne_zero volume hBne ((mul_eq_zero.mp hzero).resolve_left hc0)

end Gen

/-- **The half-space degree contradiction at `ℝⁿ`, over its two children.** -/
theorem codimTwoHalfSpaceDegree_of_children (n : ℕ)
    (hDeg : SmoothMapEvenFiberStatement.{u, 0}) (hArea : SmoothMapImageVolumeStatement.{u, 0}) :
    CodimTwoHalfSpaceDegreeStatement.{u} n :=
  (codimTwoHalfSpaceDegreeStatementGen_euclidean_iff n).mp
    (codimTwoHalfSpaceDegreeGen_of_children n hDeg hArea)

end RicciFlow.Bamler.Structure
