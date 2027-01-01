/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569LimitGaussianAnyBaseProof

/-! # The kernel approximation at a final-time base (Theorem 15.69, `hmass′`), over one child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_limit_HK_bound`(a)
(l.4650–4660) at a base `x'_∞` at the final time `0`, with Bamler II Theorem 9.31 (journal
Theorem 9.21(e),(f)) on `ℛ ⊆ ℛ*`.

The node is `Thm1569KernelApproxFinalTimeStatement` (`Thm1569LimitGaussianAnyBaseProof.lean`).
It is closed here over one child:

* `LimitRowKernelTendstoFinalTimeStatement` (**child**): the final-time form of the proved
  `kernel_tendsto_of_limitRowPointConverges` — for row points `aₖ → z` with `𝔱z = 0` and
  `bₖ → x ∈ ℛ` within the correspondence, eventually at the times of `z` and `x`,
  `Kₖ(aₖ; bₖ) → K(z; x)`.

The choice of the row points (`exists_limitRowPointConverges`) and the replacement of `bₖ` by
`aₖ` at the finitely many `k` with `𝔱bₖ > 𝔱aₖ` are the glue of
`thm1569KernelApproxAnyBase_of_finalTime` (its `𝔱z < 0` branch), proved here.
`thm1569LimitGaussianUpperPStarAnyBase_of_finalTimeKernel` and
`thm1569PotentialSublevelPStar_of_finalTimeKernel` are the corollaries through J202's
`_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: kernel convergence at converging row points, base at the final time** (Bamler II,
Theorem 9.31(e),(f) on `ℛ ⊆ ℛ*`; journal Theorem 9.21(e),(f)). For a limit-row slab limit,
row points `aₖ → z` and `bₖ → x` within the correspondence, eventually at the times of `z` and
`x`, with `x ∈ ℛ`, `𝔱x < 𝔱z` and `𝔱z = 0`: `Kₖ(aₖ; bₖ) → K(z; x)`. This is
`kernel_tendsto_of_limitRowPointConverges` with its hypothesis `𝔱z < 0` replaced by `𝔱z = 0`.

*Why true.* `aₖ → z` within `C` is, by definition (`pointConvergesWithin_iff`), the
convergence of the backward kernel flows `ν_{aₖ;·} → ν_{z;·}` on compact subintervals of the
open past `(-∞, 0)`; restricted to the window `(𝔱x - 1, 0)` of a far tail these are conjugate
heat flows of the window setting (`IsLimitRowSlabLimit.exists_setting_restrict`) converging
within the window correspondence, with terminal time `0` outside the window. Theorem 9.21(f)
in its chartwise form (`ConvergenceChart.conjugate_tendsto`, `ConjugateTendsto` with constant
`T o = 0`) applies to converging conjugate heat flows, not only to points: the chart densities
are the original kernels `K(z; ·)`, `Kₖ(aₖ; ·)` read on the window
(`isChartDensityBefore_originalHeatKernel_restrictFlowTime`, poles excluded by the cut allowed;
it asks for a left-open original time set, which holds for `R` over `(-∞, 0]` but not for the
slab `[shiftStart, 0]`, so for the rows it is applied to the slab restricted to
`(shiftStart, 0]`, or the row density is read as in `LimitRow.window_regularPartHeatKernel_eq`),
so `Kₖ(aₖ; ψₖ(·)) → K(z; ·)` locally uniformly on the window charts; `x ∈ ℛ*` of the window by
`limitRowRegularStar`, the atlas covers it, and `bₖ = ψₖ(qₖ)` with `qₖ → q` (field (c)), as in
`kernel_tendsto_of_pointConvergesWithin`. (Alternatively: the closed-top window `(𝔱x - 1, 0]`
with the correspondence of `thm1569PoleTopSetting`, where the poles are points and
`kernel_tendsto_of_pointConvergesWithin` applies verbatim, over `ℛ ⊆ ℛ*` of that setting,
`Thm1569PoleTopRegularStarStatement`.) -/
def LimitRowKernelTendstoFinalTimeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (z x : R.flow.SpaceTime), x ∈ R.flow.regularPart → (x.time : ℝ) < z.time →
        (z.time : ℝ) = 0 →
        ∀ (a b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime), LimitRowPointConverges C z a →
          LimitRowPointConverges C x b → (∀ᶠ k in atTop, ((a k).time : ℝ) = z.time) →
          (∀ᶠ k in atTop, ((b k).time : ℝ) = x.time) →
          Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
            (𝓝 (R.flow.regularPartHeatKernel z x))

/-- **`Thm1569KernelApproxFinalTimeStatement` over the final-time kernel convergence.** The row
points `aₖ → z` are chosen once (`exists_limitRowPointConverges`); for `x`, converging row points
`b'ₖ → x` are replaced by `aₖ` at the finitely many `k` with `𝔱b'ₖ > 𝔱aₖ`. -/
theorem thm1569KernelApproxFinalTime_of_children
    (hK : LimitRowKernelTendstoFinalTimeStatement.{u} E) :
    Thm1569KernelApproxFinalTimeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z hz0
  obtain ⟨a, ha, hat⟩ := exists_limitRowPointConverges hZ z
  refine ⟨a, ha, fun x hxz => ?_⟩
  obtain ⟨b', hb', hbt⟩ := exists_limitRowPointConverges hZ (x : R.flow.SpaceTime)
  have hKt := hK Y Z hlim φ R C hZ z x x.2 hxz hz0 a b' ha hb' hat hbt
  have hev : ∀ᶠ k in atTop, (b' k).time ≤ (a k).time := by
    filter_upwards [hat, hbt] with k hk1 hk2
    change ((b' k).time : ℝ) ≤ (a k).time
    rw [hk1, hk2]
    exact hxz.le
  classical
  let b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime := fun k =>
    if (b' k).time ≤ (a k).time then b' k else a k
  have hbe : ∀ᶠ k in atTop, b k = b' k := hev.mono fun k hk => ite_eq_left hk
  refine ⟨b, fun k => ?_, ?_, ?_⟩
  · by_cases h : (b' k).time ≤ (a k).time
    · simp only [b, ite_eq_left h]
      exact h
    · simp only [b, ite_eq_right h]
      exact le_rfl
  · exact Correspondence.PointConvergesWithin.congr_eventually
      (x := limitRowFamilyPoint (x : R.flow.SpaceTime) b')
      (y := limitRowFamilyPoint (x : R.flow.SpaceTime) b) hb' rfl
      (hbe.mono fun k hk => hk.symm)
  · exact hKt.congr' (hbe.mono fun k hk => by simp only [hk])

/-- **`Thm1569LimitGaussianUpperPStarAnyBaseStatement` over the final-time kernel convergence**
(`thm1569LimitGaussianUpperPStarAnyBase_of_children`). -/
theorem thm1569LimitGaussianUpperPStarAnyBase_of_finalTimeKernel
    (hK : LimitRowKernelTendstoFinalTimeStatement.{u} E) :
    Thm1569LimitGaussianUpperPStarAnyBaseStatement.{u} E :=
  thm1569LimitGaussianUpperPStarAnyBase_of_children (thm1569KernelApproxFinalTime_of_children hK)

/-- **`Thm1569PotentialSublevelPStarStatement` over the final-time kernel convergence**
(`thm1569PotentialSublevelPStar_of_children`). -/
theorem thm1569PotentialSublevelPStar_of_finalTimeKernel {n : ℕ}
    (hK : LimitRowKernelTendstoFinalTimeStatement.{u} E) :
    Thm1569PotentialSublevelPStarStatement.{u} E n :=
  thm1569PotentialSublevelPStar_of_children (thm1569KernelApproxFinalTime_of_children hK)

end RicciFlow.Bamler.Structure
