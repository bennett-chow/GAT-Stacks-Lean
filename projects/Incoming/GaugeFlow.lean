/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the affine reference gauge.
-/
import GaugeSpeed
import GaugeCurrent
import GaugeSlope

/-! # The same solution with prescribed endpoint representatives

Use one pair of global corrections at the two endpoints. They
determine the slope throughout the interval. The weak limit is taken
for the original metric at all times and in both tensor slots.
-/

noncomputable section

open Set Manifold ComplexManifold ComplexManifold.PotentialCurrent MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]
    [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "J" => canonicalRealTangentJ (E := F) (M := V)

/-- Subtract the endpoint formulas before dividing by the lifetime. -/
theorem gauge_endpoints (a b : C^∞⟮II, V; ℝ⟯) {A B A' χ' : Form F V 2}
    {T : ℝ} (hT : 0 < T)
    (hA : A = A' + manifoldDdc J a a.contMDiff)
    (hB : B = A' + T • χ' + manifoldDdc J (a + T • b) (a + T • b).contMDiff) :
    T⁻¹ • (B - A) = χ' + manifoldDdc J b b.contMDiff := by
  have h₁ : manifoldDdc J (a + T • b) (a + T • b).contMDiff =
      manifoldDdc J a a.contMDiff + manifoldDdc J (T • b) (T • b).contMDiff :=
    manifoldDdc_add J a.contMDiff (T • b).contMDiff (a + T • b).contMDiff
  have h₂ : manifoldDdc J (T • b) (T • b).contMDiff = T • manifoldDdc J b b.contMDiff :=
    manifoldDdc_smul J T b.contMDiff (T • b).contMDiff
  have he : B - A = T • (χ' + manifoldDdc J b b.contMDiff) := by
    rw [hA, hB, h₁, h₂, smul_add]
    abel
  rw [he, inv_smul_smul₀ hT.ne']

variable [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The curvature, scalar equation, proper-time estimates and initial
current are transported simultaneously. The metric family g is fixed. -/
theorem gauge_flow (E : Module.Basis Iₙ ℂ F) (h : SmoothRiemannianMetric II V)
    {R : V → ℝ} (hc : Continuous R) (hp : ∀ y, 0 < R y)
    (a b : C^∞⟮II, V; ℝ⟯) (ha : ∃ K : ℝ, ∀ y, |a y| ≤ K) (hb : ∃ K : ℝ, ∀ y, |b y| ≤ K)
    {A B A' χ' : Form F V 2} {T : ℝ} (hT : 0 < T)
    (hA : A = A' + manifoldDdc J a a.contMDiff)
    (hB : B = A' + T • χ' + manifoldDdc J (a + T • b) (a + T • b).contMDiff)
    {μ : Measure V} (he : μ = adaptedVolume h R)
    (hχ' : ∀ v : V, ∃ P : F → ℝ, ContDiffAt ℝ ∞ P (chartAt F v v) ∧
      HasVolumeGerm μ E v (Real.exp ∘ P) ∧
      ∀ u w : TangentSpace II v, χ' v ![u, w] = 2 * modelDdc P (chartAt F v v) u w)
    (φ : ℝ → C^∞⟮II, V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II V)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ))
    (hslab : ∀ l r : ℝ, 0 < l → l ≤ r → r < T → ∃ K : ℝ, ∀ s ∈ Icc l r, ∀ v, |φ s v| ≤ K)
    (hg : ∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
      canonicalFundamentalForm (g s) = A' + s • χ' + manifoldDdc J (φ s) (φ s).contMDiff)
    (speed : ∀ s ∈ Ioo 0 T, kahlerVolume (g s) = μ.withDensity
      (fun v => ENNReal.ofReal (Real.exp (deriv (fun t => φ t v) s / 2))))
    (u : V → ℝ) (hu : UpperSemicontinuous u) (hub : ∃ K : ℝ, ∀ y, |u y| ≤ K)
    (hw : WeakInitialForms (fun s => canonicalFundamentalForm (g s)) A' u) :
    let χ := T⁻¹ • (B - A)
    let Φ := gaugePotential a b φ
    let ν := gaugeVolume μ b
    (∀ v : V, ∃ P : F → ℝ, ContDiffAt ℝ ∞ P (chartAt F v v) ∧
      HasVolumeGerm ν E v (Real.exp ∘ P) ∧
      ∀ u w : TangentSpace II v, χ v ![u, w] = 2 * modelDdc P (chartAt F v v) u w) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun p : ℝ × V => Φ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
    (∀ l r : ℝ, 0 < l → l ≤ r → r < T → ∃ K : ℝ, ∀ s ∈ Icc l r, ∀ v, |Φ s v| ≤ K) ∧
    (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
      canonicalFundamentalForm (g s) = A + s • χ + manifoldDdc J (Φ s) (Φ s).contMDiff) ∧
    (∀ s ∈ Ioo 0 T, kahlerVolume (g s) = ν.withDensity
      (fun v => ENNReal.ofReal (Real.exp (deriv (fun t => Φ t v) s / 2)))) ∧
    UpperSemicontinuous (fun y => u y - a y) ∧ (∃ K : ℝ, ∀ y, |u y - a y| ≤ K) ∧
    WeakInitialForms (fun s => canonicalFundamentalForm (g s)) A (fun y => u y - a y) := by
  subst μ
  intro χ Φ ν
  have hχ := gauge_endpoints a b hT hA hB
  obtain ⟨hu', hb'⟩ := gauge_initial a u ha hu hub
  refine ⟨gauge_slope E h hc hp b χ χ' hχ hχ', gauge_smooth a b φ hφ,
    gauge_slab a b φ ha hb hslab, ?_, ?_, hu', hb', ?_⟩
  · exact fun s hs => ⟨(hg s hs).1, gauge_metric a b φ (g s) s hA hχ (hg s hs).2⟩
  · exact fun s hs => (speed s hs).trans (gauge_speed a b φ hs hφ _)
  rw [hA]
  exact weak_initial_gauge hw a ha hu hub

end MMPCheck
end
