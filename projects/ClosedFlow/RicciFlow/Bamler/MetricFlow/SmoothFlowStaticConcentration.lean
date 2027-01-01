/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowStaticTopology
import RicciFlow.Bamler.MetricFlow.Concentration

/-!
# `H`-concentration of the static metric flow from its short-time generator bound

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
`H_n`-concentration with `H_n = (n - 1)π²/2 + 4`, static case. The source deduces it from
[7, Corollary 3.8]: for independent conjugate heat-kernel samples,
`Var(ν_{x,t;s}, ν_{y,t;s}) ≤ d_t(x, y)² + H_n (t - s)`. In [7] this follows from
[7, Theorem 3.5] (arXiv label `Thm_HE_dist`): `(∂_t - Δ_x - Δ_y) d_t² ≥ -H_n` in the barrier sense,
proved by second variation of length along a minimizing geodesic with the test fields
`sin(πs/2d) e_i`, plus a viscosity maximum principle on `M × M` and the duality computation.

This file does not prove that inequality; `SmoothFlowStaticConcentrationBound` proves the contract
below with `H = 4n ≤ H_n` for `Ric ≥ 0`. This file isolates the integrated first-order
content as the named analytic contract `StaticVarianceGeneratorBound g H`:
for every `ε > 0` there is `δ > 0` such that for `0 < τ < δ` and all `x, y`,
`Var(ν_x^τ, ν_y^τ) ≤ d(x, y)² + (H + ε) τ`, where `ν_x^τ = H_g(τ, x, ·) dg`.
This is the semigroup form of `(Δ_x + Δ_y) d² ≤ H` on `M × M`, only for arbitrarily short times
and with arbitrary slack `ε`. It is not the conclusion: the conclusion asserts the bound with
`ε = 0` at all times. The global statement is proved from it:
- `metricVariance_staticKernel_le_of_steps`: by Chapman–Kolmogorov and the variance
  propagation through kernels (`metricVariance_comp_kernel_le`), the bound for `N` steps of
  length `h < δ` adds up to `d² + (H + ε) N h`;
- `isHConcentrated_of_staticVarianceGeneratorBound`: letting `ε → 0`, the static metric flow is
  `H`-concentrated over every set of times.
- `isHConcentrated_bamlerHn_of_staticVarianceGeneratorBound`: the case `H = H_n`.

`staticVarianceGeneratorBound_of_isHConcentrated` records that the contract is also necessary,
so it is exactly the remaining (short-time) analytic content of this assertion.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

/-- Bamler's dimensional constant `H_n = (n - 1)π²/2 + 4` of [7, §3], with `n - 1` truncated
at `0`. -/
def bamlerHn (n : ℕ) : ℝ≥0 :=
  ⟨((n - 1 : ℕ) : ℝ) * Real.pi ^ 2 / 2 + 4, by positivity⟩

/-- For `n ≥ 1`, `H_n = (n - 1)π²/2 + 4`. -/
theorem coe_bamlerHn {n : ℕ} (hn : 1 ≤ n) :
    (bamlerHn n : ℝ) = ((n : ℝ) - 1) * Real.pi ^ 2 / 2 + 4 := by
  change ((n - 1 : ℕ) : ℝ) * Real.pi ^ 2 / 2 + 4 = _
  rw [Nat.cast_sub hn, Nat.cast_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] borelOf

/-- **The short-time variance generator bound (named analytic contract).** For every `ε > 0`
there is `δ > 0` such that for all `0 < τ < δ` and all `x, y`, the static conjugate heat-kernel
measures `ν_x^τ = H_g(τ, x, ·) dg` satisfy `Var(ν_x^τ, ν_y^τ) ≤ d_g(x, y)² + (H + ε) τ`.
For `H = H_n` this is the integrated first-order form of Bamler's barrier inequality
`(Δ_x + Δ_y) d_g² ≤ H_n` ([7, Theorem 3.5]) for a metric with `Ric ≥ 0`. It is an
input in this file; `staticVarianceGeneratorBound_four_mul_finrank`
(`SmoothFlowStaticConcentrationBound`) proves it with `H = 4n` for `Ric ≥ 0`. -/
def StaticVarianceGeneratorBound (g : SmoothRiemannianMetric I M) (H : ℝ≥0) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → τ < δ → ∀ x y : M,
    metricVariance (X := RiemannianSlice g) (staticHeatKernel g 0 τ x)
        (staticHeatKernel g 0 τ y) ≤
      edist (RiemannianSlice.ofManifold g x) (RiemannianSlice.ofManifold g y) ^ 2 +
        ENNReal.ofReal (((H : ℝ) + ε) * τ)

variable (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)

/-- **Chapman–Kolmogorov accumulation of the short-time bound.** If the one-step bound with
slack `ε` holds for the elapsed time `h`, then for every `k` and `b - a = k h`,
`Var(ν_{x,b;a}, ν_{y,b;a}) ≤ d(x, y)² + (H + ε) k h`. -/
theorem metricVariance_staticKernel_le_of_steps {H : ℝ≥0} {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (hstep : ∀ x y : M,
      metricVariance (X := RiemannianSlice g) (staticHeatKernel g 0 h x)
          (staticHeatKernel g 0 h y) ≤
        edist (RiemannianSlice.ofManifold g x) (RiemannianSlice.ofManifold g y) ^ 2 +
          ENNReal.ofReal (((H : ℝ) + ε) * h)) :
    ∀ k : ℕ, ∀ a b : ℝ, ∀ hab : (⟨a, trivial⟩ : (univ : Set ℝ)) ≤ ⟨b, trivial⟩,
      b - a = k * h → ∀ x y : (ricciNonnegStaticMetricFlow g hg univ).Slice ⟨b, trivial⟩,
        metricVariance
            ((ricciNonnegStaticMetricFlow g hg univ).kernel ⟨a, trivial⟩ ⟨b, trivial⟩ hab x)
            ((ricciNonnegStaticMetricFlow g hg univ).kernel ⟨a, trivial⟩ ⟨b, trivial⟩ hab y) ≤
          edist x y ^ 2 + ENNReal.ofReal (((H : ℝ) + ε) * (k * h)) := by
  set F := ricciNonnegStaticMetricFlow g hg univ with hF
  intro k
  induction k with
  | zero =>
    intro a b hab hba x y
    have hb : b = a := by simp only [Nat.cast_zero, zero_mul] at hba; linarith
    subst hb
    rw [F.kernel_refl, Kernel.id_apply, Kernel.id_apply, metricVariance_dirac_dirac]
    exact le_self_add
  | succ k ih =>
    intro a b hab hba x y
    set m : ℝ := a + k * h with hm
    have ham : (⟨a, trivial⟩ : (univ : Set ℝ)) ≤ ⟨m, trivial⟩ := by
      change a ≤ a + k * h
      have : (0 : ℝ) ≤ k * h := by positivity
      linarith
    have hmb : (⟨m, trivial⟩ : (univ : Set ℝ)) ≤ ⟨b, trivial⟩ := by
      change a + k * h ≤ b
      push_cast at hba
      nlinarith
    have hcomp := F.kernel_comp ⟨a, trivial⟩ ⟨m, trivial⟩ ⟨b, trivial⟩ ham hmb
    have hrow (z : F.Slice ⟨b, trivial⟩) :
        F.kernel ⟨a, trivial⟩ ⟨b, trivial⟩ hab z =
          F.kernel ⟨a, trivial⟩ ⟨m, trivial⟩ ham ∘ₘ
            (F.kernelProbability ⟨m, trivial⟩ ⟨b, trivial⟩ hmb z :
              Measure (F.Slice ⟨m, trivial⟩)) := by
      change F.kernel ⟨a, trivial⟩ ⟨b, trivial⟩ hab z =
        F.kernel ⟨a, trivial⟩ ⟨m, trivial⟩ ham ∘ₘ F.kernel ⟨m, trivial⟩ ⟨b, trivial⟩ hmb z
      rw [← Kernel.comp_apply, hcomp]
    rw [hrow x, hrow y]
    have hprop := metricVariance_comp_kernel_le
      (F.kernelProbability ⟨m, trivial⟩ ⟨b, trivial⟩ hmb x)
      (F.kernelProbability ⟨m, trivial⟩ ⟨b, trivial⟩ hmb y)
      (F.kernel ⟨a, trivial⟩ ⟨m, trivial⟩ ham) (F.kernel ⟨a, trivial⟩ ⟨m, trivial⟩ ham)
      (fun x' y' => ih a m ham (by rw [hm]; ring) x' y')
    have hone : metricVariance
        (F.kernelProbability ⟨m, trivial⟩ ⟨b, trivial⟩ hmb x : Measure (F.Slice ⟨m, trivial⟩))
        (F.kernelProbability ⟨m, trivial⟩ ⟨b, trivial⟩ hmb y : Measure (F.Slice ⟨m, trivial⟩)) ≤
          edist x y ^ 2 + ENNReal.ofReal (((H : ℝ) + ε) * h) := by
      have hbm : h - 0 = b - m := by
        rw [hm]
        push_cast at hba
        linarith
      have h1 := hstep x y
      rw [staticHeatKernel_eq_of_sub_eq g hbm] at h1
      exact h1
    have hHε : (0 : ℝ) ≤ (H : ℝ) + ε := by positivity
    calc _ ≤ _ := hprop
      _ ≤ edist x y ^ 2 + ENNReal.ofReal (((H : ℝ) + ε) * h) +
            ENNReal.ofReal (((H : ℝ) + ε) * (k * h)) := add_le_add hone le_rfl
      _ = edist x y ^ 2 + ENNReal.ofReal (((H : ℝ) + ε) * ((k + 1 : ℕ) * h)) := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        push_cast
        ring

/-- **`H`-concentration from the short-time generator bound.** If the static conjugate
heat-kernel measures satisfy `StaticVarianceGeneratorBound g H`, then the static metric flow
`ricciNonnegStaticMetricFlow g hg J` is `H`-concentrated over every set of times `J`:
`Var(ν_{x,t;s}, ν_{y,t;s}) ≤ d(x, y)² + H (t - s)`. -/
theorem isHConcentrated_of_staticVarianceGeneratorBound {H : ℝ≥0}
    (hV : StaticVarianceGeneratorBound g H) (J : Set ℝ) :
    (ricciNonnegStaticMetricFlow g hg J).IsHConcentrated H := by
  intro s t hst x y
  rcases (Subtype.coe_le_coe.mpr hst).lt_or_eq with hlt | heq
  · have hτ : (0 : ℝ) < t - s := sub_pos.mpr hlt
    apply ENNReal.le_of_forall_pos_le_add
    intro ε' hε' _
    set ε : ℝ := (ε' : ℝ) / ((t : ℝ) - s) with hεdef
    have hε : 0 < ε := div_pos (by exact_mod_cast hε') hτ
    obtain ⟨δ, hδ, hstepδ⟩ := hV ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (((t : ℝ) - s) / δ)
    have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hτ.le hδ.le) hN
    set h : ℝ := ((t : ℝ) - s) / N with hhdef
    have hh : 0 < h := div_pos hτ hNpos
    have hhδ : h < δ := by
      rw [hhdef, div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    have hsteps := metricVariance_staticKernel_le_of_steps g hg hε hh
      (fun x y => hstepδ h hh hhδ x y) N s t (Subtype.coe_le_coe.mpr hst)
      (by rw [hhdef]; field_simp) x y
    have hNh : (N : ℝ) * h = (t : ℝ) - s := by rw [hhdef]; field_simp
    rw [hNh] at hsteps
    have hsplit : ENNReal.ofReal (((H : ℝ) + ε) * ((t : ℝ) - s)) =
        ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) + (ε' : ℝ≥0∞) := by
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), hεdef,
        div_mul_cancel₀ _ hτ.ne', ENNReal.ofReal_coe_nnreal]
    rw [hsplit, ← add_assoc] at hsteps
    exact hsteps
  · have hts : t = s := (Subtype.ext heq).symm
    subst hts
    rw [(ricciNonnegStaticMetricFlow g hg J).kernel_refl, Kernel.id_apply, Kernel.id_apply,
      metricVariance_dirac_dirac]
    exact le_self_add

/-- **Journal Theorem 3.36, `H_n`-concentration, static case, from the generator bound.** -/
theorem isHConcentrated_bamlerHn_of_staticVarianceGeneratorBound
    (hV : StaticVarianceGeneratorBound g (bamlerHn (Module.finrank ℝ E))) (J : Set ℝ) :
    (ricciNonnegStaticMetricFlow g hg J).IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_of_staticVarianceGeneratorBound g hg hV J

/-- **The contract is necessary.** `H`-concentration of the static metric flow over all real
times implies the short-time generator bound. Hence `StaticVarianceGeneratorBound g H` is exactly
the remaining analytic content of the concentration assertion. -/
theorem staticVarianceGeneratorBound_of_isHConcentrated {H : ℝ≥0}
    (hF : (ricciNonnegStaticMetricFlow g hg univ).IsHConcentrated H) :
    StaticVarianceGeneratorBound g H := by
  intro ε hε
  refine ⟨1, one_pos, fun τ hτ _ x y => ?_⟩
  have h := hF ⟨0, trivial⟩ ⟨τ, trivial⟩ (Subtype.mk_le_mk.mpr hτ.le) x y
  refine h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  simp only [sub_zero]
  nlinarith

end Bamler.SmoothFlow

end
