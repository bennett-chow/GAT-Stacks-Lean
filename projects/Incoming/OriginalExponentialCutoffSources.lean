/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExponentialCutoff
import OriginalPotentialMassSources

/-! # Frozen multiplier on an arbitrary proper slab -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- Shift the exponent to keep the multiplier at least one. The constants
are fixed before choosing any cutoff or curvature truncation. -/
def nativeFrozenMultiplierContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α s b T B : ℝ) (φ v : ℝ → C^∞⟮II, M; ℝ⟯),
    α < s → s < b → b < T → 0 ≤ B → nativeAffinePotentialPath S α T φ v →
    (∀ t ∈ Icc s b, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    ∃ (W : ℝ → C^∞⟮II, M; ℝ⟯) (A C : ℝ), 1 ≤ A ∧ 0 ≤ C ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => W p.1 p.2) (Ioo α T ×ˢ (univ : Set M)) ∧
      ∀ t ∈ Icc s b, ∀ x, W t x ∈ Icc 1 A ∧
        ∀ χ : C^∞⟮II, M; ℝ⟯, χ x ∈ Icc 0 1 →
          χ x ^ 2 * W t x * (S.scalar t x + B) -
              2 * A * (normGradSqFun (g t) χ x + |ΔG (g t) χ x|) ≤
            χ x ^ 2 * (deriv (fun r => W r x) t + (C - S.scalar t x) * W t x) +
              ΔG (g t) ((χ * χ) * W t) x

open private positive_trace from OriginalPotentialMassSources
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
local notation "Sc" => C^∞⟮II, M; ℝ⟯

private lemma multiplier_sign {R B κ q Q n p : ℝ}
    (hh : -B ≤ R) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hk : 0 ≤ κ) (hlo : 2 ≤ 4 * κ * q) (hhi : q ≤ Q) :
    R + B ≤ κ * (0 - -2 * q * R) +
      (4 * κ * Q * B + 2 * κ * n - R) + κ * (0 + -1 * (2 * n - 2 * q * R - 2 * p)) := by
  have h := mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ R + B by linarith)
  linear_combination h + 4 * κ * B * hhi + 2 * κ * hp + hB

private lemma multiplier_cut {χ w A F p l u v e J : ℝ} (hw : w ∈ Icc 1 A)
    (he : 0 ≤ e) (h : F ≤ v + p + l)
    (hd : u = w * v) (hj : χ ^ 2 * w * l - 2 * w * e ≤ J) :
    χ ^ 2 * w * F - 2 * A * e ≤ χ ^ 2 * (u + p * w) + J := by
  rw [hd]
  have hn : 0 ≤ w := zero_le_one.trans hw.1
  linear_combination χ ^ 2 * w * h + hj + 2 * e * hw.2

/-- The later proper metric makes the mixed trace nonnegative. The exponent
shift ensures that the resulting weight also bounds the unweighted costs. -/
theorem native_frozen_multiplier {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeFrozenMultiplierContract S := by
  intro hS α s b T B φ v hα hs hb hB ha hl g
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  have hc' : c ∈ Ioo α T := ⟨(hα.trans hs).trans hbc, hc⟩
  let H := nativeFrozenPotential (E := E) φ v c
  have hH := (native_frozen_potential S hS α T B φ v (hc'.1.trans hc) hB ha).1 c hc'
  obtain ⟨D₀, hD⟩ := hH.1.2.2
  let κ := 1 / (2 * (c - b))
  have hk : 0 < κ := by unfold κ; exact one_div_pos.mpr (by linarith)
  let n : ℝ := Module.finrank ℂ E
  let Z : ℝ → Sc := fun t => κ • (ContMDiffMap.const |D₀| + (-1 : ℝ) • H t)
  have he : ContDiff ℝ ∞ Real.exp := Real.contDiff_exp
  let W : ℝ → Sc := fun t =>
    ⟨fun x => Real.exp (Z t x), he.contMDiff.comp (Z t).contMDiff⟩
  let A := Real.exp (κ * (|D₀| + |D₀|))
  let C := 4 * κ * (c - s) * B + 2 * κ * n
  have hv (t : ℝ) (x : M) : Z t x = κ * (|D₀| - H t x) := by
    change κ * (|D₀| + -1 * H t x) = _
    ring
  have hz : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Z p.1 p.2) (Ioo α T ×ˢ (univ : Set M)) :=
    contMDiffOn_const.mul (contMDiffOn_const.add (contMDiffOn_const.mul hH.1.2.1))
  have hcs := sub_pos.mpr (hs.trans hbc)
  refine ⟨W, A, C, Real.one_le_exp_iff.mpr (by positivity),
    by unfold C n; positivity, he.contMDiff.comp_contMDiffOn hz, ?_⟩
  intro t ht x
  have htc : t ∈ Ioc α c := ⟨hα.trans_le ht.1, ht.2.trans hbc.le⟩
  have htT : t ∈ Ioo α T := ⟨htc.1, htc.2.trans_lt hc⟩
  have hw : W t x ∈ Icc 1 A := by
    have hdx : |H t x| ≤ |D₀| := (hD t ⟨htc.1.le, htc.2⟩ x).trans (le_abs_self _)
    change Real.exp (Z t x) ∈ Icc 1 (Real.exp _)
    rw [hv]
    exact ⟨Real.one_le_exp_iff.mpr (mul_nonneg hk.le (sub_nonneg.mpr (abs_le.mp hdx).2)),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hdx).1]) hk.le)⟩
  refine ⟨hw, ?_⟩
  intro χ hχ
  obtain ⟨hd, hΔ⟩ := hH.2.2 t htc x
  have htime := heat_slice_dt isOpen_Ioo hH.1.2.1 htT x
  rw [hd] at htime
  have hw' : deriv (fun r => W r x) t =
      W t x * (κ * (0 - -2 * (c - t) * S.scalar t x)) := by
    have hZ : HasDerivAt (fun r => Z r x) (κ * (0 - -2 * (c - t) * S.scalar t x)) t := by
      apply (((hasDerivAt_const t |D₀|).sub htime).const_mul κ).congr_of_eventuallyEq
      exact Eventually.of_forall (fun r => hv r x)
    exact hZ.exp.deriv
  have hlow : 2 ≤ 4 * κ * (c - t) := by
    unfold κ
    have hcb := sub_pos.mpr hbc
    field_simp
    linarith [ht.2]
  have hsign : S.scalar t x + B ≤ κ * (0 - -2 * (c - t) * S.scalar t x) +
      (C - S.scalar t x) + ΔG (g t) (Z t) x := by
    unfold Z H g
    rw [laplace_scale, Δ_g_add, Δ_g_const, laplace_scale, hΔ]
    exact multiplier_sign (hl t ht x) hB (positive_trace _ _ (ha.2.1 c hc').1 x)
      hk.le hlow (sub_le_sub_left ht.1 c)
  exact multiplier_cut hw (add_nonneg (normGradSqFun_nonneg _ _ _) (abs_nonneg _))
    hsign hw' (native_exponential_cutoff (g t) (Z t) (W t) χ (fun _ => rfl) x hχ)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_frozen_multiplier))

end DifferentialGeometry.PDE.RicciFlow
end
