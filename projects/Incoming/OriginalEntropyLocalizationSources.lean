/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyLocalization
import OriginalEntropyJetsSources

/-! # The compact shrinking soliton budget on each completed row -/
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

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

/-- A single logarithmic potential, common to every compact test
and every proper interval. The remainder has been removed. -/
def nativeCompactSolitonBudgetContract {D : RealTimeInterval}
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
      let L := nativeEntropyEnvelope a G₀
      AntitoneOn L (Ioo a T) ∧ (∀ s ∈ Ioo a T, 0 ≤ L s ∧ L s ≤ G₀ s) ∧
        ∃ v : ℝ → Sc, (∀ t ∈ Ioo a T, ∀ x, v t x = q t * Real.log (ρ z t x)) ∧
          let C := fun t => nativeEntropyCost (g t) (v t) (q t)
          ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => C p.1 p.2) (Ioo a T ×ˢ univ) ∧
            ∀ χ : Sc, HasCompactSupport χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
              let H := fun t => 2 * (∫ x, χ x * C t x ∂ν t)
              (∀ t ∈ Ioo a T, Integrable (fun x => χ x * C t x) (ν t)) ∧
                ContinuousOn H (Ioo a T) ∧
                ∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, (∫ t in Ioc s b, H t) ≤ L s - L b

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

private lemma integrate_local {f : ℝ → ℝ} {a T s b : ℝ}
    (hf : ContinuousOn f (Ioo a T)) (hs : s ∈ Ioo a T) (hb : b ∈ Ioo s T) :
    IntegrableOn f (Ioc s b) := by
  have h : Icc s b ⊆ Ioo a T := fun _ ht => ⟨hs.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  exact (hf.mono h).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Eliminate each trial and the full covector remainder at fixed
cutoff. The same potential and envelope work for all such cutoffs. -/
theorem native_compact_soliton_budget {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompactSolitonBudgetContract S := by
  intro hS a T B hB hl g μ X _ G j P k ρ hclock hsub hrow hver K₀ d hF z ν q m I₀ R G₀ L
  have hr : Ioo a T ⊆ D.regular := by
    intro t ht
    obtain ⟨b, hb⟩ := exists_between ht.2
    exact ((hclock t ⟨ht.1.le, ht.2⟩).2.2 b hb).1.1 ⟨le_rfl, ht.2⟩
  obtain ⟨v, he, hv, _⟩ := native_logarithmic_jets S hS a T B K₀ d (ρ z) hr (hF z)
  have hp (t : ℝ) (ht : t ∈ Ioo a T) (x : M) : 0 < ρ z t x := (((hF z).2.1 t ht).2 x).1.1
  obtain ⟨hc, hloc⟩ := native_entropy_localization S hS _ isOpen_Ioo hr (ρ z) v T
    (hF z).1 hv hp
  let C := fun t => nativeEntropyCost (g t) (v t) (q t)
  have main (χ : Sc) (hs : HasCompactSupport χ) (hb : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
      let H := fun t => 2 * (∫ x, χ x * C t x ∂ν t)
      AntitoneOn L (Ioo a T) ∧ (∀ s ∈ Ioo a T, 0 ≤ L s ∧ L s ≤ G₀ s) ∧
        (∀ t ∈ Ioo a T, Integrable (fun x => χ x * C t x) (ν t)) ∧ ContinuousOn H (Ioo a T) ∧
        ∀ s ∈ Ioo a T, ∀ b ∈ Ioo s T, (∫ t in Ioc s b, H t) ≤ L s - L b := by
    intro H
    let K := fun t => ∫ x, nativeEntropyRemainder (g t) (ρ z t) χ (v t) (q t) x ∂μ t
    obtain ⟨_, hi, hh, hk⟩ := hloc χ hs
    have hw (t : ℝ) (ht : t ∈ Ioo a T) :=
      fisher_reweight (μ t) (k t z) (hver z t ht) (hp t ht) (fun x => χ x * C t x)
    have hx (t : ℝ) (ht : t ∈ Ioo a T) : Integrable (fun x => χ x * C t x) (ν t) :=
      (hw t ht).1.mpr (hi t ht).1
    have hH : ContinuousOn H (Ioo a T) :=
      (continuousOn_const (c := (2 : ℝ))).mul (hh.congr fun t ht => (hw t ht).2)
    have hbudget := native_local_entropy_budget S hS a T B hB hl G j P k ρ hclock
      hsub hrow hver K₀ d hF z H K
      (fun _ ht _ hr' => ⟨integrate_local hH ht hr', integrate_local hk ht hr'⟩)
      (fun t ht => native_entropy_spatial_transfer (g t) (k t z) (ρ z t) χ (v t) (q t)
        (hver z t ht) (hp t ht) (he t ht) hs hb (hx t ht) (hi t ht).2)
    exact ⟨hbudget.1, hbudget.2.1, hx, hH, hbudget.2.2⟩
  have hz := main 0 HasCompactSupport.zero (fun _ => ⟨le_rfl, zero_le_one⟩)
  exact ⟨hz.1, hz.2.1, v, he, hc, fun χ hs hb => (main χ hs hb).2.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_compact_soliton_budget))

end DifferentialGeometry.PDE.RicciFlow
end
