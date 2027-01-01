/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LimitDefectMassSplit
import RicciFlow.Bamler.Structure.Thm1569LimitDefectTubeInit
import RicciFlow.Bamler.Structure.Thm1569LimitDefectContinuity
import RicciFlow.Bamler.Structure.Thm1569LocalFlowLineProof

/-! # Theorem 15.69, (L-mass) with measurable far cutoffs: (L-kato′), (L-tube′) (J774)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof of (15.71) on the limit
(l.5615–5709), the cutoff argument of Theorem 15.28(d) (l.5135–5200) and Lemma 15.27(a)
(`Lem_eta_r_on_RR`, l.4952). Research note `the project notes`, §2.

J766 showed that the frozen (L-tube) `Thm1569LimitDefectTubeStatement` is false as stated: the
Kato bound `Thm1569LimitDefectKatoBound` puts no measurability on the far cutoffs `φ_L`, and the
chart mass is a lower integral (see `Thm1569LimitDefectTubeInit.lean`). This file is the
add-only primed fix; the frozen statements are unchanged.

* `Thm1569LimitDefectKatoBound'`: the Kato bound with the extra field `∀ L, Measurable (φ_L)`
  (Borel structure of space-time). The intended `φ_L = η ∘ w_L` of 15.28(d) is smooth, so
  nothing is lost; `Thm1569LimitDefectKatoBound'.katoBound` forgets the field.
* (L-kato′) `Thm1569LimitDefectKatoStatement'`, (L-tube′) `Thm1569LimitDefectTubeStatement'`:
  (L-kato), (L-tube) with `Thm1569LimitDefectKatoBound'`.
* `thm1569LimitDefectMassZero_of_children''`: (L-mass) over (L-eq), (L-init), (L-bd),
  (L-kato′), (L-tube′) (J753's glue).
* `thm1569_four_coneALE_limitRoute'''`: Theorem 15.69 at `Δ = 4` in every dimension over those
  five and `hP` (via J761's `thm1569_four_coneALE_limitRoute''`).
* **(L-tube′) is proved**, `thm1569LimitDefectTube'`: Lemma 15.27(a) at `ε = 1/2` bounds the
  tube term by `C(L) r⁻³ · Cv (2r)^{7/2} = O(r^{1/2})`; Fatou with a fixed non-measurable factor
  (`lintegral_le_of_mul_tendsto_one`, J766) twice, first along `r_k = 2^{-(k+1)} → 0`
  (`η_{r_k} → 1` on the slice by (b2), `η_r ∘ c₁(·, s₁)` continuous by (b3) in the atlas chart
  `c₁.toRegularPartChart`), then along `L → ∞`.
* `thm1569LimitDefectMassZero_of_kato'` and `thm1569_four_coneALE_limitRoute''''`: the same over
  (L-eq), (L-init), (L-bd), (L-kato′) (and `hP`) only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The primed Kato bound -/

section Predicates

variable (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hI : R.times.OrdConnected)
  (hIn : R.times.Nontrivial)
  (hcompat : ∀ c₁ c₂ : R.flow.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)

/-- **The Kato/cutoff bound with measurable far cutoffs** (output of (L-kato′)):
`Thm1569LimitDefectKatoBound` with the extra field `∀ L, Measurable (φ_L)` (Borel structure of
space-time). The far cutoffs `φ_L ∈ [0, 1]`, measurable, `φ_L → 1` on `ℛ_{<0}`, and for `L ≥ 1`,
`0 < r < 1`: `m(φ_L η_r) ≤ C(L) r⁻³ |{0 < r̃ ≤ 2r} ∩ P*(x₀; A(L), Tm(L))| + Cf / L`. -/
def Thm1569LimitDefectKatoBound' (x₀ : R.flow.SpaceTime) (Rad : R.flow.SpaceTime → ℝ≥0∞)
    (η : ℝ → R.flow.regularPart → ℝ) (m : (R.flow.SpaceTime → ℝ) → ℝ≥0∞) : Prop :=
  ∃ Cf : ℝ, 0 ≤ Cf ∧ ∃ φL : ℕ → R.flow.SpaceTime → ℝ,
    (∀ L, Measurable (φL L)) ∧
    (∀ L z, φL L z ∈ Icc (0 : ℝ) 1) ∧
    (∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) < 0 →
      Tendsto (fun L => φL L z) atTop (𝓝 1)) ∧
    ∀ L : ℕ, 1 ≤ L → ∃ (A Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times) (CL : ℝ),
      ∀ r : ℝ≥0, 0 < r → (r : ℝ) < 1 →
        m (fun z => φL L z * thm1569CutoffAt R.flow η r z) ≤
          ENNReal.ofReal (CL / (r : ℝ) ^ 3) *
            (∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
                Rad x ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) ∧
                (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}) +
          ENNReal.ofReal (Cf / L)

variable {R hI hIn hcompat} in
/-- The primed Kato bound implies the frozen one (forget measurability). -/
theorem Thm1569LimitDefectKatoBound'.katoBound {x₀ : R.flow.SpaceTime}
    {Rad : R.flow.SpaceTime → ℝ≥0∞} {η : ℝ → R.flow.regularPart → ℝ}
    {m : (R.flow.SpaceTime → ℝ) → ℝ≥0∞}
    (h : Thm1569LimitDefectKatoBound' R hI hIn hcompat x₀ Rad η m) :
    Thm1569LimitDefectKatoBound R hI hIn hcompat x₀ Rad η m := by
  obtain ⟨Cf, hCf, φL, -, h01, h1, hb⟩ := h
  exact ⟨Cf, hCf, φL, h01, h1, hb⟩

end Predicates

/-! ## The primed children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (L-kato′): the Kato/cutoff inequality with measurable far cutoffs.** Exactly
`Thm1569LimitDefectKatoStatement` (TeX l.5135–5160, l.5168–5200, correction (C2)) with the
conclusion `Thm1569LimitDefectKatoBound'`.

*Why true.* As for (L-kato); the far cutoffs are `φ_L = η ∘ w_L` of 15.28(d), a smooth
function of a smooth function, hence continuous on `ℛ` (extended by `0` off the open set `ℛ`),
so Borel measurable. *Model check:* Gaussian soliton: `D ≡ 0`, take `φ_L ≡ 1`. Est. 200. -/
def Thm1569LimitDefectKatoStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time →
          ∀ v : c₀.Carrier → ℝ, ContMDiff (𝓡 c₀.dim) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
          ∀ Wt : ℝ → c₀.Carrier → ℝ,
            Thm1569IsTransport R.flow (Module.finrank ℝ E) x₀ c₀ s₀ v Wt →
          ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
            (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
            (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ) (Cb : ℝ),
          Thm1560IsLimitCutoff R hI hIn hcompat 4 C₀ Rad η → 0 ≤ Cb →
          ((∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times), s₀ < (p.2 : ℝ) →
              (p.2 : ℝ) < x₀.time →
              thm1569LimitDefectField R.flow (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀)
                  v Wt (c.toSpaceTime p) =
                thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c c₀ p.2 s₀ p.2.2
                  (interior_subset h₀) v Wt p.1) ∧
            (thm1560Spacetime R.flow hI hIn hcompat).SolvesHeatEquationOn (Ioo s₀ x₀.time)
              (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt z)) →
          (∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) = s₀ →
            Tendsto (fun w : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt w)
              (𝓝[{w : R.flow.regularPart | s₀ < ((w : R.flow.SpaceTime).time : ℝ)}] z) (𝓝 0)) →
          Thm1569LimitDefectBounds R hI hIn hcompat
              (thm1569Potential R.flow (Module.finrank ℝ E) x₀)
              (fun z : R.flow.regularPart => thm1569LimitDefectField R.flow
                (Module.finrank ℝ E) x₀ c₀ s₀ (interior_subset h₀) v Wt z) Rad s₀ s₁ Cb →
          Thm1569LimitDefectKatoBound' R hI hIn hcompat x₀ Rad η
            (thm1569LimitDefectCutoffMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
              (interior_subset h₁) (interior_subset h₀) v Wt)

variable (E) in
/-- **Child (L-tube′): the tube terms vanish, with measurable far cutoffs.** Exactly
`Thm1569LimitDefectTubeStatement` with the hypothesis `Thm1569LimitDefectKatoBound'`.
Proved below (`thm1569LimitDefectTube'`). -/
def Thm1569LimitDefectTubeStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
        ∀ (c₁ c₀ : R.flow.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
          (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time →
          ∀ (v : c₀.Carrier → ℝ) (Wt : ℝ → c₀.Carrier → ℝ)
            (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
            (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
            (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
          Thm1560IsLimitCutoff R hI hIn hcompat 4 C₀ Rad η →
          Thm1569LimitDefectKatoBound' R hI hIn hcompat x₀ Rad η
            (thm1569LimitDefectCutoffMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
              (interior_subset h₁) (interior_subset h₀) v Wt) →
          thm1569LimitDefectChartMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
            (interior_subset h₁) (interior_subset h₀) v Wt = 0

/-! ## The glue -/

/-- **(L-mass) over (L-eq), (L-init), (L-bd), (L-kato′), (L-tube′)** (J753's glue with the
primed Kato bound; (L-str) proved, `thm1569LimitTimesInterval`). One cutoff `(C₀, r̃, η)` is
obtained once, from (L-bd), and passed to (L-kato′) and (L-tube′). -/
theorem thm1569LimitDefectMassZero_of_children''
    (heq : Thm1569LimitDefectHeatEqStatement.{u} E)
    (hinit : Thm1569LimitDefectInitStatement.{u} E)
    (hbd : Thm1569LimitDefectBoundsStatement.{u} E)
    (hkato : Thm1569LimitDefectKatoStatement'.{u} E)
    (htube : Thm1569LimitDefectTubeStatement'.{u} E) :
    Thm1569LimitDefectMassZeroStatement.{u} E := by
  intro _ hcsr Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v hv hvc
    a M ha hlt hS hI' hIn' hcompat' Dg Wt hWt
  obtain ⟨hI, hIn⟩ := thm1569LimitTimesInterval Y Z hlim φ R C hZ hWS
  have hcompat := thm1560_compat hZ
  obtain ⟨C₀, Rad, η, hcut, Cb, hCb, hB⟩ :=
    hbd hcsr Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₁ s₀ h₀ h01 h1x v hv hvc Wt hWt
      hI hIn hcompat
  have hE := heq Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ (h01.trans h1x) v hv hvc
    Wt hWt hI hIn hcompat
  have hIz := hinit Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₀ s₀ h₀ (h01.trans h1x) v hv
    hvc Wt hWt
  exact htube Y Z hlim φ R C hZ hWS x₀ hx₀ c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v Wt hI hIn hcompat C₀ Rad
    η hcut (hkato Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v hv hvc
      Wt hWt hI hIn hcompat C₀ Rad η Cb hcut hCb hE hIz hB)

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (L-eq), (L-init), (L-bd), (L-kato′),
(L-tube′) and `hP`** (box 2.18 binder shape), via J761's `thm1569_four_coneALE_limitRoute''`. -/
theorem thm1569_four_coneALE_limitRoute'''
    (heq : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectHeatEqStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hinit : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectInitStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hbd : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectBoundsStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hkato : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectKatoStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (htube : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectTubeStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_limitRoute''
    (fun n _ => thm1569LimitDefectMassZero_of_children'' (heq n) (hinit n) (hbd n) (hkato n)
      (htube n)) hP

/-! ## (L-tube′), proved -/

/-- The exponent bookkeeping of (L-tube′): for `r > 0`,
`CL r⁻³ · Cv (2r)^{4 - 1/2} = CL Cv 2^{4 - 1/2} r^{1/2}`. -/
theorem thm1569_tube_exponent (CL Cv : ℝ) (r : ℝ≥0) (hr : 0 < r) :
    CL / (r : ℝ) ^ 3 * (Cv * ((2 * r : ℝ≥0) : ℝ) ^ (((4 : ℕ) : ℝ) - 1 / 2)) =
      CL * Cv * (2 : ℝ) ^ (((4 : ℕ) : ℝ) - 1 / 2) * (r : ℝ) ^ ((1 : ℝ) / 2) := by
  have hr' : (0 : ℝ) < r := hr
  have h3 : (r : ℝ) ^ 3 ≠ 0 := by positivity
  have hsplit : (r : ℝ) ^ (((4 : ℕ) : ℝ) - 1 / 2) = (r : ℝ) ^ 3 * (r : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show ((4 : ℕ) : ℝ) - 1 / 2 = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hr',
      Real.rpow_natCast]
  rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.mul_rpow (by norm_num) hr'.le, hsplit,
    div_mul_eq_mul_div, div_eq_iff h3]
  ring

/-- **(L-tube′) is proved.** Lemma 15.27(a) at `Δ = 4`, `ε = 1/2` makes the tube term
`O(r^{1/2})`; then `r_k = 2^{-(k+1)} → 0` (`η_{r_k} → 1` on the slice, (b2)) and `L → ∞`
(`φ_L → 1`), each by Fatou with a fixed non-measurable factor
(`lintegral_le_of_mul_tendsto_one`). Measurability of `q ↦ η_r(c₁(q, s₁))` is (b3) in the atlas
chart `c₁.toRegularPartChart`; that of `q ↦ φ_L(c₁(q, s₁))` is the new field. -/
theorem thm1569LimitDefectTube' : Thm1569LimitDefectTubeStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ hWS x₀ hx₀ c₁ c₀ s₁ s₀ h₁ h₀ h01 h1x v Wt hI hIn hcompat C₀ Rad η
    hcut hK
  obtain ⟨Cf, -, φL, hφm, hφ01, hφ1, hbd⟩ := hK
  have hs₁0 : s₁ < 0 := lt_of_lt_of_eq h1x hx₀
  have hso : s₁ ∈ c₁.openTimes := thm1569_mem_openTimes h₁
  have : BorelSpace c₁.Carrier := borelSpace_borelOf _
  have : BorelSpace R.flow.SpaceTime := borelSpace_borelOf _
  -- the chart slice `q ↦ c₁(q, s₁)`, in the regular part at a negative time
  let pt : c₁.Carrier → R.flow.SpaceTime := fun q => c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩)
  have hpt : ∀ q, pt q ∈ R.flow.regularPart := fun q =>
    c₁.toSpacetimeChart_mem_regularPart (q, ⟨s₁, hso⟩)
  have hpt_time : ∀ q, (((⟨pt q, hpt q⟩ : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) < 0 :=
    fun _ => hs₁0
  have hpt_cont : Continuous pt :=
    c₁.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  -- (b3): `q ↦ η_r(c₁(q, s₁))` is continuous
  have hηc : ∀ r : ℝ, 0 < r → Continuous fun q => η r ⟨pt q, hpt q⟩ := by
    intro r hr
    obtain ⟨-, -, -, hsm, -, -⟩ := hcut.2.2 r hr
    have hφ : c₁.toRegularPartChart ∈ (thm1560Spacetime R.flow hI hIn hcompat).atlas :=
      ⟨c₁, rfl⟩
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    obtain ⟨⟨w, Wn, hWn, hw, hweq⟩, -, -⟩ := hsm _ hφ (q₀, ⟨s₁, hso⟩)
    have hWn' : Wn ∈ 𝓝 (q₀, s₁) := hWn
    have hw' : ContMDiffOn ((𝓡 c₁.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : c₁.Carrier × ℝ => w z) Wn := hw
    have hℓ : ContinuousAt (fun y : c₁.Carrier => (y, s₁)) q₀ :=
      continuousAt_id.prodMk continuousAt_const
    have hwc : ContinuousAt (fun y : c₁.Carrier => w (y, s₁)) q₀ :=
      ContinuousAt.comp (f := fun y : c₁.Carrier => (y, s₁)) (g := fun z => w z)
        (hw'.continuousOn.continuousAt hWn') hℓ
    refine hwc.congr ?_
    filter_upwards [hℓ.preimage_mem_nhds hWn'] with y hy
    exact hweq (y, ⟨s₁, hso⟩) hy
  -- the near cutoff radii `r_k = 2^{-(k+1)}`
  let rk : ℕ → ℝ≥0 := fun k => ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity⟩
  have hrk_coe : ∀ k, (rk k : ℝ) = (1 / 2 : ℝ) ^ (k + 1) := fun _ => rfl
  have hrk_pos' : ∀ k, (0 : ℝ) < rk k := fun k => by
    rw [hrk_coe]
    positivity
  have hrk_pos : ∀ k, 0 < rk k := fun k => NNReal.coe_pos.1 (hrk_pos' k)
  have hrk_lt : ∀ k, (rk k : ℝ) < 1 := fun k => by
    rw [hrk_coe]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hrk0 : Tendsto (fun k => (rk k : ℝ)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).congr fun k => (hrk_coe k).symm
  -- the three factors
  let μ := riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)
  let G : c₁.Carrier → ℝ≥0∞ := fun q => ENNReal.ofReal
    (|thm1569LimitTranslationDefect R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
        (interior_subset h₁) (interior_subset h₀) v Wt q| *
      c₁.chartValue (R.flow.regularPartHeatKernel x₀) s₁ q)
  have ha : ∀ L, Measurable fun q => ENNReal.ofReal (φL L (pt q)) := fun L =>
    ENNReal.measurable_ofReal.comp ((hφm L).comp hpt_cont.measurable)
  have ha1 : ∀ q, Tendsto (fun L => ENNReal.ofReal (φL L (pt q))) atTop (𝓝 1) := by
    intro q
    have h := ENNReal.tendsto_ofReal (hφ1 ⟨pt q, hpt q⟩ (hpt_time q))
    rw [ENNReal.ofReal_one] at h
    exact h
  have he : ∀ k, Measurable fun q => ENNReal.ofReal (η (rk k) ⟨pt q, hpt q⟩) := fun k =>
    ENNReal.measurable_ofReal.comp (hηc _ (hrk_pos' k)).measurable
  have he1 : ∀ q, Tendsto (fun k => ENNReal.ofReal (η (rk k) ⟨pt q, hpt q⟩)) atTop (𝓝 1) := by
    intro q
    have hpos : 0 < Rad (pt q) := hcut.1 ⟨pt q, hpt q⟩ (hpt_time q)
    have h2r : Tendsto (fun k => ENNReal.ofReal (2 * (rk k : ℝ))) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (hrk0.const_mul 2)
      rwa [mul_zero, ENNReal.ofReal_zero] at h
    have hev : ∀ᶠ k in atTop, ENNReal.ofReal (η (rk k) ⟨pt q, hpt q⟩) = 1 := by
      filter_upwards [(tendsto_order.1 h2r).2 _ hpos] with k hk
      rw [(hcut.2.2 _ (hrk_pos' k)).2.2.1 ⟨pt q, hpt q⟩ (hpt_time q) hk.le, ENNReal.ofReal_one]
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
  -- the cut-off mass as a product
  have hmass : ∀ (L : ℕ) (r : ℝ≥0), 0 < r →
      thm1569LimitDefectCutoffMass R.flow (Module.finrank ℝ E) x₀ c₁ c₀ s₁ s₀
          (interior_subset h₁) (interior_subset h₀) v Wt
          (fun z => φL L z * thm1569CutoffAt R.flow η r z) =
        ∫⁻ q, G q * ENNReal.ofReal (φL L (pt q)) * ENNReal.ofReal (η r ⟨pt q, hpt q⟩) ∂μ := by
    intro L r hr
    unfold thm1569LimitDefectCutoffMass
    refine lintegral_congr fun q => ?_
    have hcq : thm1569CutoffAt R.flow η r (pt q) = η r ⟨pt q, hpt q⟩ := dite_eq_left (hpt q)
    have h1 : 0 ≤ φL L (pt q) := (hφ01 L (pt q)).1
    have h2 : 0 ≤ η r ⟨pt q, hpt q⟩ := ((hcut.2.2 r hr).1 ⟨pt q, hpt q⟩).1
    change ENNReal.ofReal (_ * (φL L (pt q) * thm1569CutoffAt R.flow η r (pt q))) = _
    rw [hcq, ENNReal.ofReal_mul' (mul_nonneg h1 h2), ENNReal.ofReal_mul h1, mul_assoc]
  -- step 1 (`r → 0`): `∫⁻ G φ_L ≤ Cf / L`
  have hstep : ∀ L : ℕ, 1 ≤ L →
      ∫⁻ q, G q * ENNReal.ofReal (φL L (pt q)) ∂μ ≤ ENNReal.ofReal (Cf / L) := by
    intro L hL
    obtain ⟨A, Tm, hbase, CL, hKL⟩ := hbd L hL
    obtain ⟨rbar, Cv, hrbar, hCv, hvol⟩ :=
      hcut.2.1 x₀ hx₀ A Tm (1 / 2) (by norm_num) hbase
    have h2r : ∀ᶠ k in atTop, ((2 * rk k : ℝ≥0) : ℝ) ≤ rbar := by
      have h : Tendsto (fun k => ((2 * rk k : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
        have h' := hrk0.const_mul 2
        rw [mul_zero] at h'
        refine h'.congr fun k => ?_
        rw [NNReal.coe_mul, NNReal.coe_ofNat]
      exact ((tendsto_order.1 h).2 _ hrbar).mono fun k hk => hk.le
    have hT : Tendsto (fun k => ENNReal.ofReal (CL / (rk k : ℝ) ^ 3) *
        ENNReal.ofReal (Cv * ((2 * rk k : ℝ≥0) : ℝ) ^ (((4 : ℕ) : ℝ) - 1 / 2))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun k => CL * Cv * (2 : ℝ) ^ (((4 : ℕ) : ℝ) - 1 / 2) *
          (rk k : ℝ) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
        have h := ((Real.continuousAt_rpow_const 0 ((1 : ℝ) / 2)
          (Or.inr (by norm_num))).tendsto.comp hrk0).const_mul
            (CL * Cv * (2 : ℝ) ^ (((4 : ℕ) : ℝ) - 1 / 2))
        rwa [Real.zero_rpow (x := (1 : ℝ) / 2) (by norm_num), mul_zero] at h
      have hreal := ENNReal.tendsto_ofReal (hlim.congr fun k =>
        (thm1569_tube_exponent CL Cv (rk k) (hrk_pos k)).symm)
      rw [ENNReal.ofReal_zero] at hreal
      refine hreal.congr fun k => ?_
      rw [ENNReal.ofReal_mul' (mul_nonneg hCv (Real.rpow_nonneg (NNReal.coe_nonneg _) _))]
    have hB := hT.add (tendsto_const_nhds (x := ENNReal.ofReal (Cf / L)))
    rw [zero_add] at hB
    refine lintegral_le_of_mul_tendsto_one μ (fun q => G q * ENNReal.ofReal (φL L (pt q)))
      (fun k q => ENNReal.ofReal (η (rk k) ⟨pt q, hpt q⟩)) he he1 _ _ ?_ hB
    filter_upwards [h2r] with k hk
    refine (le_of_eq (hmass L (rk k) (hrk_pos k)).symm).trans ?_
    refine (hKL (rk k) (hrk_pos k) (hrk_lt k)).trans ?_
    gcongr
    exact (hvol (2 * rk k) (mul_pos two_pos (hrk_pos k)) hk).1
  -- step 2 (`L → ∞`)
  have hc : Tendsto (fun L : ℕ => ENNReal.ofReal (Cf / L)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat Cf)
    rwa [ENNReal.ofReal_zero] at h
  exact nonpos_iff_eq_zero.1 (lintegral_le_of_mul_tendsto_one μ G
    (fun L q => ENNReal.ofReal (φL L (pt q))) ha ha1 (fun L : ℕ => ENNReal.ofReal (Cf / L)) 0
    (eventually_atTop.2 ⟨1, hstep⟩) hc)

/-- **(L-mass) over (L-eq), (L-init), (L-bd), (L-kato′)**: (L-tube′) is proved. -/
theorem thm1569LimitDefectMassZero_of_kato'
    (heq : Thm1569LimitDefectHeatEqStatement.{u} E)
    (hinit : Thm1569LimitDefectInitStatement.{u} E)
    (hbd : Thm1569LimitDefectBoundsStatement.{u} E)
    (hkato : Thm1569LimitDefectKatoStatement'.{u} E) :
    Thm1569LimitDefectMassZeroStatement.{u} E :=
  thm1569LimitDefectMassZero_of_children'' heq hinit hbd hkato thm1569LimitDefectTube'

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (L-eq), (L-init), (L-bd), (L-kato′) and
`hP`** (box 2.18 binder shape): (L-tube′) is proved. -/
theorem thm1569_four_coneALE_limitRoute''''
    (heq : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectHeatEqStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hinit : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectInitStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hbd : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectBoundsStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hkato : ∀ (n : ℕ) [NeZero n],
      Thm1569LimitDefectKatoStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_limitRoute''' heq hinit hbd hkato (fun _ _ => thm1569LimitDefectTube') hP

end RicciFlow.Bamler.Structure
