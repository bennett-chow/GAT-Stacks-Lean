/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.NativePhysicalEnergyIntegral
import RicciFlow.Analysis.Complex.AffineBackgroundMass
import RicciFlow.Analysis.Complex.CompactCutoffEnergy

/-!
# Uniform original physical cutoff energy

Native curvature and Stokes control actual metric-gradient energy by the
original affine cohomological mass. One constant precedes all parameters.
-/
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace ComplexManifold.UniformPhysicalCutoffEnergy
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open PotentialCurrent

universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]

omit [FiniteDimensional ℂ E] [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
private theorem integral_reindex_cast {m N q : ℕ} (h : m = N)
    (b : Module.Basis (Fin m) ℝ E) (hq : q = m) (η : Form E M q) :
    topIntegral (b.reindex (finCongr h)) (castForm (hq.trans h) η) =
      topIntegral b (castForm hq η) := by
  subst N
  simp only [finCongr_refl, Module.Basis.reindex_refl]

/-- On a compact manifold the original unweighted energy is integrable and
is exactly the native top-form integral with factor 2/n!. -/
theorem compact_integral_cutoff_energy {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (b : Module.Basis (Fin (2 * (n + 1))) ℝ E) (hb : MixedTrace.IsComplexPairedBasis b)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    And (Integrable (fun x => g.inner x (gradFun g u x) (gradFun g u x))
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g))
    ((∫ x, g.inner x (gradFun g u x) (gradFun g u x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) =
      (2 / (n.factorial : ℝ)) * topIntegral b
        (castForm (by omega : 1 + 2 * n + 1 = 2 * (n + 1))
          (differentialWedge u (wedge (manifoldDc J u u.contMDiff)
            (formWedgePow (canonicalFundamentalForm g) n))))) := by
  let f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun _ => 1, contMDiff_const⟩
  have h := NativePhysicalEnergyIntegral.integral_cutoff_energy hd g hg b hb f u
    (HasCompactSupport.of_compactSpace _)
  have he (η : Form E M (2 * (n + 1))) : f • η = η :=
    ContMDiffSection.ext fun x => one_smul ℝ (η x)
  simpa only [he, show (⇑f) = (fun _ : M => (1 : ℝ)) from rfl, one_mul] using h

/-- One physical energy bound before all affine times, regularizations,
potentials, actual metrics and curvature-controlled cutoffs. -/
theorem exists_uniform_affine_physical_energy {n : ℕ} (hd : Module.finrank ℂ E = n + 1)
    (B A₀ A₁ : Form E M 2) (hB : IsSemipositive11 B)
    (hdB : exteriorDerivative B = 0) (hA₀ : exteriorDerivative A₀ = 0)
    (hA₁ : exteriorDerivative A₁ = 0) (τ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ K : ℝ, And (0 < K) (∀ t ∈ Icc 0 τ, ∀ ε ∈ Icc (0 : ℝ) 1,
      ∀ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M,
      (∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w) →
      canonicalFundamentalForm g = (1 - t / τ) • A₀ + (t / τ) • A₁ + ε • B +
        manifoldDdc J φ φ.contMDiff →
      ∀ k : ℕ, ∀ u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ x, u x ∈ Icc (0 : ℝ) 1) →
      IsSemipositive11 (manifoldDdc J u u.contMDiff + (c / ((k : ℝ) + 1)) • B) →
      And (Integrable (fun x => g.inner x (gradFun g u x) (gradFun g u x))
        (riemannianVolumeMeasure 𝓘(ℝ, E) M g))
      ((∫ x, g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤ K / ((k : ℝ) + 1))) := by
  let U : Module.Basis (Fin (n + 1)) ℂ E := Module.finBasisOfFinrankEq ℂ E hd
  let b : Module.Basis (Fin (2 * (n + 1))) ℝ E :=
    (complexRealBasis U).reindex (finCongr (by omega))
  have hbo : IsComplexOriented (complexRealBasis U) :=
    isComplexOriented_complexRealBasis U
  have hbp : MixedTrace.IsComplexPairedBasis b := by
    intro i
    change (complexRealBasis U).reindex (finCongr (by omega))
        ⟨2 * i.val + 1, by omega⟩ =
      Complex.I • (complexRealBasis U).reindex (finCongr (by omega))
        ⟨2 * i.val, by omega⟩
    rw [PositiveCone.reindex_complexRealBasis_apply_val U (by omega) _ i 1
      (by change 2 * i.val + 1 = 1 + 2 * i.val; omega),
      PositiveCone.reindex_complexRealBasis_apply_val U (by omega) _ i 0
      (by change 2 * i.val = 0 + 2 * i.val; omega)]
    simp
  obtain ⟨C, hC, hm⟩ := AffineBackgroundMass.exists_uniform_regularized_reference_mass
    (complexRealBasis U) B A₀ A₁ hdB hA₀ hA₁ τ
  let d : ℝ := 2 / (n.factorial : ℝ)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨d * (c * C) + 1, by positivity, ?_⟩
  intro t ht ε hε φ g hg heq k u hu hcurv
  have hwc : exteriorDerivative (canonicalFundamentalForm g) = 0 := by
    rw [heq, exteriorDerivative_add, exteriorDerivative_add, exteriorDerivative_add,
      exteriorDerivative_smul, exteriorDerivative_smul, exteriorDerivative_smul,
      hA₀, hA₁, hdB, smul_zero, smul_zero, smul_zero, zero_add, zero_add, zero_add]
    exact exteriorDerivative_sq (manifoldDc J φ φ.contMDiff)
  have hwi : ∀ x v w, canonicalFundamentalForm g x ![J x v, J x w] =
      canonicalFundamentalForm g x ![v, w] := by
    intro x v w
    rw [canonicalFundamentalForm_apply g hg, canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w
  have hwp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 →
      0 < canonicalFundamentalForm g x ![v, J x v] := by
    intro x v hv
    rw [canonicalFundamentalForm_apply g hg, hg]
    exact g.pos x v hv
  have ha : 0 ≤ c / ((k : ℝ) + 1) := div_nonneg hc (by positivity)
  have hbound := CompactCutoffEnergy.cutoff_energy_le (complexRealBasis U) hbo u hu B hB
    ha hcurv
    (formWedgePow (canonicalFundamentalForm g) n)
    (PositivityStokes.exteriorDerivative_formWedgePow hwc n)
    (PositiveCone.isStronglyPositive_formWedgePow_of_isClosedReal11 ⟨hwc, hwi⟩ hwp n)
  have hmass : topIntegral (complexRealBasis U) (castForm (by omega)
      (wedge B (formWedgePow (canonicalFundamentalForm g) n))) ≤ C := by
    rw [heq]
    exact (le_abs_self _).trans (hm t ht ε hε φ)
  have hp := compact_integral_cutoff_energy hd g hg b hbp u
  refine ⟨hp.1, ?_⟩
  rw [hp.2]
  change d * topIntegral ((complexRealBasis U).reindex (finCongr (by omega))) _ ≤ _
  rw [integral_reindex_cast (by omega) (complexRealBasis U) (by omega)]
  calc
    _ ≤ d * ((c / ((k : ℝ) + 1)) * C) :=
      mul_le_mul_of_nonneg_left
        (hbound.trans (mul_le_mul_of_nonneg_left hmass ha)) hd0
    _ = (d * (c * C)) / ((k : ℝ) + 1) := by ring
    _ ≤ (d * (c * C) + 1) / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)

end ComplexManifold.UniformPhysicalCutoffEnergy
