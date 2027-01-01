/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityTranslationRoute
import RicciFlow.Bamler.Structure.Thm1560RicciEnergyDetectsProof
import RicciFlow.Bamler.Structure.Box210ChartPiece

/-! # Equicontinuity of the kernel potentials along glued maps

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a));
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5748 (`eq_def_q_i_codim_2`).

`LimitRowSpacetimeMapsAlong'.potential_equicont` (proved, no children): for glued maps `D` along
the whole sequence, at `y₀ ∈ ℛ*` with `t(y₀) ∈ [-2, -1]` and for `δ > 0`, there is a
neighbourhood `O` of `y₀` such that, eventually in `m`, at every `y₁ ∈ O ∩ ℛ*` the row potential
`fₘ = -log vₘ - (n/2) log(4π|t|)` and the term `4|t|(fₘ - Wₘ)` of the radial function, read along
`D.map m`, are within `δ` of their values at `y₀`, provided the row entropies `Wₘ` are bounded.

The route. A compact chart box `Q ⊆ ℛ*` around `y₀` (`exists_compact_box_limitRowStar`) is a
neighbourhood of `y₀` (the chart is an open embedding). On `Q` the row densities are bounded
below (`density_lower`) and converge uniformly to `D.densityLimit` (`density_tendsto`). The limit
density agrees with the continuous `v^∞ = limitRowStarDensity` on `ℛ*` (`ktrDensityLimit_eq`,
`continuousAt_limitRowStarDensity`), so it is continuous at `y₀`. With the time continuous and
`log` Lipschitz above the floor, the potentials are equicontinuous at `y₀`.

No statement here takes `hBoot`, `Box210` nullity, an all-`φ`/all-`Δ` hypothesis, `Thm214Nash`,
`ℛ = ℛ*`, worldline persistence, `SurvivalFloorExit`, an endpoint floor or the static-limit
times clause.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Real estimates -/

/-- **The potential and the radial term are Lipschitz in the density and the time.** With
`fᵢ = -log aᵢ - N log(4π(-tᵢ))`, densities `aᵢ ≥ c₀ > 0` and times near `t₀ ∈ [-2, -1]`. -/
theorem potential_radialTerm_close {N c₀ B W a₀ a₁ t₀ t₁ e₁ e₂ f₀ f₁ : ℝ} (hN : 0 ≤ N)
    (hc₀ : 0 < c₀) (ha₀ : c₀ ≤ a₀) (ha₁ : c₀ ≤ a₁) (ha : |a₁ - a₀| ≤ e₁)
    (ht₀ : t₀ ∈ Icc (-2 : ℝ) (-1)) (ht : |t₁ - t₀| ≤ e₂) (he₂ : e₂ ≤ 1 / 2)
    (hf₀ : f₀ = -Real.log a₀ - N * Real.log (4 * Real.pi * -t₀))
    (hf₁ : f₁ = -Real.log a₁ - N * Real.log (4 * Real.pi * -t₁)) (hB : |f₀ - W| ≤ B) :
    |f₁ - f₀| ≤ e₁ / c₀ + 2 * N * e₂ ∧
      |4 * -t₁ * (f₁ - W) - 4 * -t₀ * (f₀ - W)| ≤ 10 * (e₁ / c₀ + 2 * N * e₂) + 4 * e₂ * B := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have ht' := abs_le.1 ht
  have ht1 : 1 / 2 ≤ -t₁ ∧ -t₁ ≤ 5 / 2 := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
  have hla : |Real.log a₁ - Real.log a₀| ≤ e₁ / c₀ :=
    (abs_log_sub_log_le_of_le hc₀ ha₁ ha₀).trans (div_le_div_of_nonneg_right ha hc₀.le)
  have hlt : |Real.log (4 * Real.pi * -t₁) - Real.log (4 * Real.pi * -t₀)| ≤ 2 * e₂ := by
    have h := abs_log_sub_log_le_of_le (m := 2 * Real.pi) (by positivity)
      (x := 4 * Real.pi * -t₁) (y := 4 * Real.pi * -t₀) (by nlinarith) (by nlinarith [ht₀.2])
    have e : 4 * Real.pi * -t₁ - 4 * Real.pi * -t₀ = 4 * Real.pi * (t₀ - t₁) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi), abs_sub_comm t₀ t₁] at h
    have e2 : 4 * Real.pi * |t₁ - t₀| / (2 * Real.pi) = 2 * |t₁ - t₀| := by
      field_simp
      ring
    rw [e2] at h
    linarith
  have hf : |f₁ - f₀| ≤ e₁ / c₀ + 2 * N * e₂ := by
    have hla' := abs_le.1 hla
    have hlt' := abs_le.1 hlt
    have m1 := mul_le_mul_of_nonneg_left hlt'.2 hN
    have m2 := mul_le_mul_of_nonneg_left hlt'.1 hN
    rw [hf₀, hf₁, abs_le]
    constructor <;> nlinarith
  refine ⟨hf, ?_⟩
  have e : 4 * -t₁ * (f₁ - W) - 4 * -t₀ * (f₀ - W) =
      4 * -t₁ * (f₁ - f₀) + 4 * (t₀ - t₁) * (f₀ - W) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by linarith : (0 : ℝ) < -t₁), abs_sub_comm t₀ t₁]
  have h1 : 4 * -t₁ * |f₁ - f₀| ≤ 10 * (e₁ / c₀ + 2 * N * e₂) := by
    nlinarith [abs_nonneg (f₁ - f₀)]
  have h2 : |t₁ - t₀| * |f₀ - W| ≤ e₂ * B :=
    mul_le_mul ht hB (abs_nonneg _) ((abs_nonneg _).trans ht)
  linarith

/-! ## Glued maps -/

/-- The row potential `f = -log v - (n/2) log(4π(T - s))` at the slab time `T + σ`. -/
def lrPot {Y : ℝ} (Z : LimitRow.{u} E Y) (σ : ℝ) (x : Z.M) : ℝ :=
  kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p x

/-- The row entropy `W = 𝒩_{p,T}(1)` of the radial function. -/
def lrW {Y : ℝ} (Z : LimitRow.{u} E Y) : ℝ :=
  pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p

section Glued

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **The density limit of glued maps is `v^∞` on all of `ℛ*`**: every point of `ℛ*` lies in
some domain `U_n` and in a regular chart with interior time (`ktrDensityLimit_eq`). -/
theorem LimitRowSpacetimeMapsAlong'.densityLimit_eq_of_mem_star
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) (hZ : IsLimitRowSlabLimit Z φ R C)
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ)
    {x : R.flow.SpaceTime} (hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat) :
    D.densityLimit x = limitRowStarDensity R hZ.2.1 x := by
  have hx0 : (x.time : ℝ) < 0 := by
    obtain ⟨hsw, -⟩ := hx
    exact hsw.2
  have hkey : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hZ.2.1]
    exact Iic_mem_nhds ht
  obtain ⟨c, p, hs, hint, hcp⟩ := MetricFlow.exists_regularChart_interior
    (D.star_subset_regular hx) (hkey _ hx0)
  obtain ⟨n, hn⟩ := (D.exhausts {x} isCompact_singleton (singleton_subset_iff.2 hx)).exists
  have h := ktrDensityLimit_eq hlim hZ hlt hS hκ D n c hint p (by rw [hcp]; exact hn rfl)
  rwa [hcp] at h

/-- **Equicontinuity of the potentials along glued maps** (see the module docstring). -/
theorem LimitRowSpacetimeMapsAlong'.potential_equicont
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) (hZ : IsLimitRowSlabLimit Z φ R C)
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
    {B₀ : ℝ} (hW : ∀ m, |lrW (Z (φ m))| ≤ B₀)
    {y₀ : R.flow.SpaceTime} (hy₀ : y₀ ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    (ht₀ : (y₀.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ O ∈ 𝓝 y₀, ∀ᶠ m in atTop, ∀ y₁ ∈ O, y₁ ∈ limitRowStar Z φ R C M a hI hIn hcompat →
      |4 * ((Z (φ m)).T - ((Z (φ m)).T + (y₁.time : ℝ))) *
          (lrPot (Z (φ m)) y₁.time (D.map m y₁) - lrW (Z (φ m))) -
        4 * ((Z (φ m)).T - ((Z (φ m)).T + (y₀.time : ℝ))) *
          (lrPot (Z (φ m)) y₀.time (D.map m y₀) - lrW (Z (φ m)))| < δ ∧
      |lrPot (Z (φ m)) y₁.time (D.map m y₁) - lrPot (Z (φ m)) y₀.time (D.map m y₀)| < δ := by
  classical
  have hR := hZ.2.1
  have hx0 : (y₀.time : ℝ) < 0 := by linarith [ht₀.2]
  have hkey : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
    rw [hZ.2.1]
    exact Iic_mem_nhds ht
  -- a compact chart box around `y₀` inside `ℛ*`
  obtain ⟨c, p, hs, hint, hcp⟩ := MetricFlow.exists_regularChart_interior
    (D.star_subset_regular hy₀) (hkey _ hx0)
  obtain ⟨Bc, hBc, hBn, -, η, hη, -, -, hJ, hbox⟩ :=
    exists_compact_box_limitRowStar D c hint p (by rw [hcp]; exact hy₀) univ_mem one_pos
  have hKcc : IsCompact (chartBox c Bc (y₀.time : ℝ) η) :=
    isCompact_chartBox c hBc (hJ.trans interior_subset)
  have hKcn : chartBox c Bc (y₀.time : ℝ) η ∈ 𝓝 y₀ := by
    have hpre : Subtype.val ⁻¹' Metric.closedBall (y₀.time : ℝ) η ∈
        𝓝 (⟨y₀.time, hs⟩ : c.times) :=
      continuousAt_subtype_val.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hη)
    have hT : {τ : c.times | |(τ : ℝ) - y₀.time| ≤ η} ∈ 𝓝 (⟨y₀.time, hs⟩ : c.times) := by
      filter_upwards [hpre] with τ hτ
      simpa only [mem_preimage, Metric.mem_closedBall, Real.dist_eq] using hτ
    have h := c.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds (prod_mem_nhds hBn hT)
    rwa [hcp] at h
  have hy₀K : y₀ ∈ chartBox c Bc (y₀.time : ℝ) η := mem_of_mem_nhds hKcn
  -- the density floor and continuity of the limit density
  obtain ⟨η', hη', c₀, hc₀, hfloor⟩ := D.density_lower _ hKcc hbox
  have hcont : ContinuousAt D.densityLimit y₀ :=
    (continuousAt_limitRowStarDensity hR hS hI hIn hcompat hy₀).congr
      (Filter.eventually_of_mem ((isOpen_limitRowStar hR hS hI hIn hcompat).mem_nhds hy₀)
        fun x hx => (D.densityLimit_eq_of_mem_star hlim hZ hlt hS strictMono_id hx).symm)
  -- constants
  set V := D.densityLimit y₀ with hV
  set N : ℝ := (Module.finrank ℝ E : ℝ) / 2 with hN
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hW 0)
  set B : ℝ := |Real.log c₀| + |Real.log (|V| + 1)| +
    N * |Real.log (4 * Real.pi * -(y₀.time : ℝ))| + B₀ with hBdef
  have hB0 : 0 ≤ B := by
    have := mul_nonneg hN0 (abs_nonneg (Real.log (4 * Real.pi * -(y₀.time : ℝ))))
    rw [hBdef]
    linarith [abs_nonneg (Real.log c₀), abs_nonneg (Real.log (|V| + 1))]
  set e₁ : ℝ := c₀ * δ / 40 with he₁
  have he₁0 : 0 < e₁ := by rw [he₁]; positivity
  have he₁c : e₁ / c₀ = δ / 40 := by
    rw [div_eq_iff hc₀.ne', he₁]
    ring
  have hden : 0 < 40 * (N + B + 1) := by linarith
  set e₂ : ℝ := min (1 / 2) (δ / (40 * (N + B + 1))) with he₂
  have he₂0 : 0 < e₂ := lt_min (by norm_num) (div_pos hδ hden)
  have he₂h : e₂ ≤ 1 / 2 := min_le_left _ _
  have he₂δ : e₂ * (40 * (N + B + 1)) ≤ δ := (le_div_iff₀ hden).1 (min_le_right _ _)
  set ε' : ℝ := min 1 (e₁ / 3) with hε'
  have hε'0 : 0 < ε' := lt_min one_pos (div_pos he₁0 (by norm_num))
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'e : ε' ≤ e₁ / 3 := min_le_right _ _
  refine ⟨chartBox c Bc (y₀.time : ℝ) η ∩ D.densityLimit ⁻¹' Metric.ball V ε' ∩
      (fun x : R.flow.SpaceTime => (x.time : ℝ)) ⁻¹' Metric.ball (y₀.time : ℝ) e₂,
    inter_mem (inter_mem hKcn (hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hε'0)))
      ((MetricFlow.continuous_time R.flow).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ he₂0)), ?_⟩
  filter_upwards [hfloor, D.density_tendsto _ hKcc hbox ε' hε'0] with m hfl hdt y₁ hy₁ hy₁S
  simp only [id_eq] at hfl hdt
  obtain ⟨⟨hy₁K, hy₁v⟩, hy₁t⟩ := hy₁
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hy₁v hy₁t
  have ha₀ := hfl 0 ⟨by linarith, by linarith⟩ y₀ hy₀K
  have ha₁ := hfl 0 ⟨by linarith, by linarith⟩ y₁ hy₁K
  rw [add_zero] at ha₀ ha₁
  have hd₀ := abs_lt.1 (hdt y₀ hy₀K)
  have hd₁ := abs_lt.1 (hdt y₁ hy₁K)
  have hv := abs_lt.1 hy₁v
  have ha : |(Z (φ m)).K (Z (φ m)).p (Z (φ m)).T (D.map m y₁) ((Z (φ m)).T + y₁.time) -
      (Z (φ m)).K (Z (φ m)).p (Z (φ m)).T (D.map m y₀) ((Z (φ m)).T + y₀.time)| ≤ e₁ := by
    rw [abs_le]
    constructor <;> linarith
  have hlog₀ : |Real.log ((Z (φ m)).K (Z (φ m)).p (Z (φ m)).T (D.map m y₀)
      ((Z (φ m)).T + y₀.time))| ≤ |Real.log c₀| + |Real.log (|V| + 1)| := by
    have hl1 := Real.log_le_log hc₀ ha₀
    have hl2 := Real.log_le_log (hc₀.trans_le ha₀)
      (show (Z (φ m)).K (Z (φ m)).p (Z (φ m)).T (D.map m y₀) ((Z (φ m)).T + y₀.time) ≤
        |V| + 1 by linarith [le_abs_self V])
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log c₀), le_abs_self (Real.log (|V| + 1)),
      abs_nonneg (Real.log c₀), abs_nonneg (Real.log (|V| + 1))]
  have hpot : ∀ y : R.flow.SpaceTime, lrPot (Z (φ m)) y.time (D.map m y) =
      -Real.log ((Z (φ m)).K (Z (φ m)).p (Z (φ m)).T (D.map m y) ((Z (φ m)).T + y.time)) -
        N * Real.log (4 * Real.pi * -(y.time : ℝ)) := by
    intro y
    simp only [lrPot, kernelPotential, sub_add_cancel_left, hN]
  have hT : ∀ y : R.flow.SpaceTime, (Z (φ m)).T - ((Z (φ m)).T + (y.time : ℝ)) = -y.time :=
    fun y => sub_add_cancel_left _ _
  have hWm := abs_le.1 (hW m)
  have hfW : |lrPot (Z (φ m)) y₀.time (D.map m y₀) - lrW (Z (φ m))| ≤ B := by
    rw [hpot y₀]
    have hNl : |N * Real.log (4 * Real.pi * -(y₀.time : ℝ))| =
        N * |Real.log (4 * Real.pi * -(y₀.time : ℝ))| := by
      rw [abs_mul, abs_of_nonneg hN0]
    have hl := abs_le.1 hlog₀
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (N * Real.log (4 * Real.pi * -(y₀.time : ℝ))),
      le_abs_self (N * Real.log (4 * Real.pi * -(y₀.time : ℝ)))]
  obtain ⟨hF, hQ⟩ := potential_radialTerm_close hN0 hc₀ ha₀ ha₁ ha ht₀ hy₁t.le he₂h (hpot y₀)
    (hpot y₁) hfW
  rw [hT y₀, hT y₁]
  have hNe : 40 * N * e₂ ≤ δ := by nlinarith [mul_nonneg he₂0.le hB0]
  have hBe : 40 * B * e₂ ≤ δ := by nlinarith [mul_nonneg he₂0.le hN0]
  rw [he₁c] at hF hQ
  constructor <;> nlinarith

end Glued

end RicciFlow.Bamler.Structure
