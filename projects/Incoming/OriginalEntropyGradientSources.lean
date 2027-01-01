/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyGradient
import OriginalEntropyCoreTrialSources

/-! # Compact entropy comparison at intermediate endpoints -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- The pole is fixed before the source, stop and tolerance.
The exceptional set of intermediate clocks may depend on the trial. -/
def nativeLogTrialComparisonContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B : ℝ), 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
      (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (k : ∀ t, X → Lp ℝ 2 (μ t))
      (ρ : X → ℝ → C^∞⟮II, M; ℝ⟯),
    (∀ t ∈ Ico a T, nativeRegularClock S G j t T (k t) ∧
      CanonicalKahlerPotential.IsKahler (g t) ∧
      ∀ b ∈ Ioo t T, nativeForcingSlab S t b T ∧ nativeForcingHeat S t b T P) →
    (∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, nativeSublevelGeometry S s b) →
    (∀ z, nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r z)) P) →
    (∀ z, ∀ r ∈ Ioo a T, ⇑(ρ z r) =ᵐ[μ r] k r z) →
    ∀ K₀ d : ℝ, (∀ z, nativeFisherFamily S a T B K₀ d (ρ z)) →
    ∀ z,
      let ν := fun r => nativeRowMeasure (μ r) (k r z)
      let q := fun r => T - r
      let m : ℝ := Module.finrank ℝ E
      let I₀ := fun r => ∫ x, normGradSqFun (g r) (fun y => Real.log (ρ z r y)) x ∂ν r
      let R := fun r => ∫ x, S.scalar r x ∂ν r
      let G₀ := fun r => m / 2 * q r - q r ^ 2 * (I₀ r + R r)
      (∀ s ∈ Ioo a T, 0 ≤ G₀ s) ∧
      ∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, ∀ ε : ℝ, 0 < ε →
        ∃ u : ℝ → C^∞⟮II, M; ℝ⟯, nativeInteriorHeat S s T u ∧ HasCompactSupport (u s) ∧
          let Z := fun t => nativeEntropyCost (g t) (u t) (q t)
          let W := fun t => ∫ x, Z t x ∂ν t
          let Y := fun t => nativeEntropyGradientCost (g t) (ρ z t) (u t) (q t)
          (∀ t, 0 ≤ W t) ∧ IntegrableOn W (Ioc s b) ∧
          ∀ᵐ t ∂volume.restrict (Ioc s b),
            Integrable (Z t) (ν t) ∧ Integrable (Y t) (ν t) ∧
            (∀ x, 0 ≤ Y t x) ∧
            G₀ t + (∫ x, Y t x ∂ν t) + 2 * (∫ r in Ioc s t, W r) ≤ G₀ s + ε

private lemma lag_nonneg {q I₀ R m : ℝ} (hq : 0 < q)
    (h : I₀ + R ≤ m / (2 * q)) :
    0 ≤ m / 2 * q - q ^ 2 * (I₀ + R) := by
  have h' := (le_div_iff₀ (mul_pos two_pos hq)).mp h
  linarith only [mul_le_mul_of_nonneg_left h' hq.le]

private lemma trial_compare {Es Et Ls Lt Cs Ct Is It Rs Rt qs qt A m ε Y : ℝ}
    (h0 : Es + 2 * qs * Ls < -(qs ^ 2 * Is) + ε)
    (hs : Cs = Ls) (ht : Lt = Ct)
    (hY : Y = Et + 2 * qt * Lt + qt ^ 2 * It)
    (h : Et + 2 * qt * Ct - qt ^ 2 * Rt + m / 2 * qt + 2 * A ≤
      Es + 2 * qs * Cs - qs ^ 2 * Rs + m / 2 * qs) :
    m / 2 * qt - qt ^ 2 * (It + Rt) + Y + 2 * A ≤
      m / 2 * qs - qs ^ 2 * (Is + Rs) + ε := by
  rw [hs, ← ht] at h
  linarith only [h, h0, hY]

/-- The same smooth trial controls both costs. Only its good
intermediate clocks are used to identify the weighted Laplacian. -/
theorem native_log_trial_comparison {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLogTrialComparisonContract S := by
  intro hS a T B hB hl g μ X _ G j P k ρ hclock hsub hrow hver K₀ d hF z ν q m I₀ R G₀
  have hcap (s b) (ha : a < s) (hs : s < b) (hb : b < T) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc s b, ∀ w x, 0 < ρ w r x ∧ ρ w r x ≤ K := by
    refine ⟨K₀ / (T - b) ^ d, ((hF z).2.2 s b ha hs hb).1.1, ?_⟩
    intro r hr w x
    refine ⟨(((hF w).2.1 r ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩).2 x).1.1, ?_⟩
    have hc := ((((hF w).2.2 s b ha hs hb).1.2.2.1 (b - r)
      ⟨sub_nonneg.mpr hr.2, sub_le_sub_left hr.1 b⟩).2.2 x).1
    simpa only [sub_sub_cancel] using hc
  have hsharp := native_sharp_row_fisher S hS a T B hB hl G j P k ρ hclock hsub
    hrow hver hcap z
  refine ⟨fun s hs => lag_nonneg (sub_pos.mpr hs.2) (hsharp s hs).2.1, ?_⟩
  intro s hs b hb ε hε
  obtain ⟨u, hu, hsu, hcore, hpre, hstart⟩ := native_compact_log_trial S hS a T B
    hB hl G j P k ρ hclock hsub hrow hver hcap z s hs b hb ε hε
  refine ⟨u, hu, hsu, ?_⟩
  intro Z W Y
  obtain ⟨hess, hi, hcs, hac, hd, hy, hstop⟩ := hcore
  obtain ⟨hz, hw, _⟩ := hstop T hb.2.le
  refine ⟨fun t => integral_nonneg (tensorSq_nonneg _ _), hw, ?_⟩
  have hp (t) (ht : t ∈ Ico a T) := (hclock t ht).2.2
  obtain ⟨hR, hA, _⟩ := native_row_entropy_increment S hS a T B ν P (hrow z) hB
    hl hp s b hs.1.le hb.1 hb.2
  have htime (t) (ht : t ∈ Ioc s b) : t ∈ Ioo a T :=
    ⟨hs.1.trans ht.1, ht.2.trans_lt hb.2⟩
  have hk (t) (ht : t ∈ Ioc s b) := (hclock t
    ⟨(htime t ht).1.le, (htime t ht).2⟩).2.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hz, hy, hess.2.1, hA]
    with t ht hZ hCt hH hiA
  have ht' := htime t ht
  have hprob := (hrow z).1 t ⟨ht'.1.le, ht'.2⟩
  have hL := ((native_entropy_tensor (g t) (hk t ht) (u t)).2.2
    (ν t) hprob hH hiA (hR t (Ioc_subset_Icc_self ht))).1
  have hc : hasRowCutoffs (g t) (ρ z t) := by
    have h := (((hF z).2.2 s t hs.1 ht.1 ht'.2).2.1 0
      (left_mem_Icc.mpr (sub_nonneg.mpr ht.1.le))).2.2
    simpa only [sub_zero] using h
  obtain ⟨hY, hn, hval⟩ := native_entropy_gradient (g t) (k t z) (ρ z t) (u t) (q t)
    (hver z t ht') (fun x => (((hF z).2.1 t ht').2 x).1.1) hc
    (hess.1 t (Ioc_subset_Icc_self ht)).1 (hsharp t ht').1 hL
  refine ⟨hZ, hY, hn, ?_⟩
  have hst : Ioc s t ⊆ Ioc s b := Ioc_subset_Ioc_right ht.2
  have hu' : uIcc s t ⊆ uIcc s b := by
    rw [uIcc_of_le ht.1.le, uIcc_of_le hb.1.le]
    exact Icc_subset_Icc_right ht.2
  have h := native_forward_entropy_square S hS a T B ν P (hrow z) hB hl hp s t
    hs.1.le ht.1 ht'.2 (fun r hr => hk r (hst hr)) u (hpre t ht) _ (hac.mono hu')
    (hi.mono_set hst) (ae_restrict_of_ae_restrict_of_subset hst hd)
    (ae_restrict_of_ae_restrict_of_subset hst hy) T ht'.2.le
  exact trial_compare hstart hcs hCt hval h.2.2.2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_log_trial_comparison))

end DifferentialGeometry.PDE.RicciFlow
end
