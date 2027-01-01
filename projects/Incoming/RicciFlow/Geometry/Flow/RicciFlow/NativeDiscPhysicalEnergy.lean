/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMixedCeiling

/-! # Physical normalization of compact energy -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
variable [T2Space M] [SigmaCompactSpace M]

/-- The physical Dirichlet integral of a compact test with
the orientation and order used in the mixed transfer. -/
def nativeDiscPhysicalEnergyContract (g : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahler.Hermitian g →
  ∀ k N : ℕ, Module.finrank ℂ E = k + 1 → ∀ (d : N = 2 * (k + 1))
    (b : Module.Basis (Fin N) ℝ E), MixedTrace.IsComplexPairedBasis (b.reindex (finCongr d)) →
    ∀ f : Sc, HasCompactSupport (⇑f) →
      let μ := riemannianVolumeMeasure II M g
      let Q := differentialWedge f (manifoldDc J f f.contMDiff)
      Integrable (normGradSqFun g f) μ ∧
        (∫ x, normGradSqFun g f x ∂μ) = (2 / (k.factorial : ℝ)) *
          topIntegral b (castForm (by omega)
            (wedge (formWedgePow (canonicalFundamentalForm g) k) Q))

open private energy_assoc from RicciFlow.Analysis.Complex.NativePhysicalEnergyIntegral
open private energy_isTest from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
open private even_comm from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

private lemma disc_plateau (K : Set M) (hK : IsCompact K) :
    ∃ χ : Sc, HasCompactSupport (⇑χ) ∧ (∀ x ∈ K, χ x = 1) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨L, hL, hi⟩ := exists_compact_superset hK
  obtain ⟨χ, he, hz, hr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior II
    hK.isClosed hi (n := ⊤)
  exact ⟨χ, HasCompactSupport.of_support_subset_isCompact hL
    (fun x hx => Classical.byContradiction fun h => hx (hz x h)), he.self_of_nhdsSet, hr⟩

/-- Take one plateau for the support of the function and
the energy two-form, then undo both multipliers. -/
theorem native_disc_physical_energy (g : SmoothRiemannianMetric II M) :
    nativeDiscPhysicalEnergyContract g := by
  intro hg k N hd d b hb f hf
  subst N
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have hp : MixedTrace.IsComplexPairedBasis b := by simpa using hb
  let Q := differentialWedge f (manifoldDc J f f.contMDiff)
  let P := formWedgePow (canonicalFundamentalForm g) k
  have ht : IsTestForm Q := energy_isTest f hf
  obtain ⟨K, hK, hQ⟩ := ht
  obtain ⟨χ, hc, ho, _⟩ := disc_plateau (E := E) _ (hf.union hK)
  obtain ⟨hi, he⟩ := NativePhysicalEnergyIntegral.integral_cutoff_energy hd g hg b hp χ f hc
  have hw : (fun x => χ x * g.inner x (gradFun g f x) (gradFun g f x)) =
      normGradSqFun g f := by
    funext x
    rw [normGradSqFun_def]
    by_cases hx : x ∈ tsupport (⇑f)
    · rw [ho x (Or.inl hx), one_mul]
    · rw [gradFun_eq_zero_of_eventuallyEq_zero g (notMem_tsupport_iff_eventuallyEq.mp hx)]
      simp
  let R := castForm (by omega : 2 * k + 2 = 2 * (k + 1)) (wedge P Q)
  have hR : VanishesOff R K := vanishesOff_castForm _
    (PositivityStokes.vanishesOff_wedge_right P hQ)
  have hχ : χ • R = R := by
    apply ContMDiffSection.ext
    intro x
    change χ x • R x = R x
    by_cases hx : x ∈ K
    · rw [ho x (Or.inr hx), one_smul]
    · rw [hR x hx, smul_zero]
  rw [hw] at hi
  rw [hw, energy_assoc] at he
  refine ⟨hi, ?_⟩
  change _ = _ * topIntegral b R
  rw [← hχ]
  dsimp only [R]
  rw [even_comm P Q, castForm_castForm]
  exact he

end DifferentialGeometry.PDE.RicciFlow
end
