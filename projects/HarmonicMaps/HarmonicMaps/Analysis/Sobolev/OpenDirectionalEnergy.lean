/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicDirectionalEnergy
import HarmonicMaps.Analysis.Integration.OpenSource
import HarmonicMaps.Geometry.Riemannian.TangentFieldRestriction

/-! # Actual directions for maps on an original open source

Only scalar densities are extended by zero. The map and weak gradients remain
on their original source, and the original ambient metric volume is retained.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [I.Boundaryless] in
/-- Restricting a direction pairs it with the inclusion differential of the
original weak gradient, with no ambient extension of that weak gradient. -/
theorem weakIntrinsicDirectionalEnergyDensity_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a))
      (X : (x : M) → TangentSpace I x) (q : U),
      weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U X) q =
        ∑ a, (g.inner q.val
          (mfderiv I I (Subtype.val : U → M) q ((hu a).weakGrad q)) (X q.val)) ^ 2 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu X q
  simp only [weakIntrinsicDirectionalEnergyDensity,
    restrictOpenTangentField_apply, mfderiv_subtype_val_apply]
  rfl

/-- A locally smooth ambient direction has finite original-volume energy on
measurable subsets of a compact support inside the original open source. -/
theorem integrableOn_directional_energy_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (X : (x : M) → TangentSpace I x)
    {K O S : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (hO : IsOpen O)
    (hKO : K ⊆ O) (hX : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) O)
    (hS : MeasurableSet S) (hSK : S ⊆ K) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)),
      IntegrableOn ((Subtype.val : U → M).extend
        (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U X)) 0)
        S (riemannianVolumeMeasure I M g) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu
  have hc : IsCompact ((Subtype.val : U → M) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKU)
  have hi := (integrableOn_weakIntrinsicDirectionalEnergyDensity hu
    (restrictOpenTangentField U X) hc (hO.preimage continuous_subtype_val)
    (fun _ hx => hKO hx) (contMDiffOn_restrictOpenTangentField U X hX)).mono_set
      (show (Subtype.val : U → M) ⁻¹' S ⊆ Subtype.val ⁻¹' K from fun _ hx => hSK hx)
  apply (integrableOn_restrictOpen_iff g U hS (hSK.trans hKU)
    ((Subtype.val : U → M).extend
      (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U X)) 0)).mp
  simpa only [Subtype.val_injective.extend_apply] using! hi

/-- A uniform ambient metric bound on a direction gives its squared energy
cost for the local map, integrated over the original ambient support. -/
theorem integral_directional_energy_restrictOpen_le
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (X : (x : M) → TangentSpace I x)
    {K O S : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (hO : IsOpen O)
    (hKO : K ⊆ O) (hX : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) O)
    (hS : MeasurableSet S) (hSK : S ⊆ K) {C : ℝ}
    (hbound : ∀ x ∈ S, Real.sqrt (g.inner x (X x) (X x)) ≤ C) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)),
      (∫ x in S, ((Subtype.val : U → M).extend
        (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U X)) 0) x
          ∂riemannianVolumeMeasure I M g) ≤
        C ^ 2 * ∫ x in S, ((Subtype.val : U → M).extend
          (weakIntrinsicEnergyDensity hu) 0) x ∂riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu
  have hc : IsCompact ((Subtype.val : U → M) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKU)
  have hb : ∀ q : U, q.val ∈ S → Real.sqrt ((g.restrictOpen U).inner q
      (restrictOpenTangentField U X q) (restrictOpenTangentField U X q)) ≤ C := by
    intro q hq
    simp only [restrictOpenTangentField_apply]
    change Real.sqrt (g.inner q.val (X q.val) (X q.val)) ≤ C
    exact hbound q.val hq
  have hh := integral_weakIntrinsicDirectionalEnergyDensity_le hu
    (restrictOpenTangentField U X) hc (hO.preimage continuous_subtype_val)
    (fun _ hx => hKO hx) (contMDiffOn_restrictOpenTangentField U X hX)
    (hS.preimage continuous_subtype_val.measurable) (fun _ hx => hSK hx) hb
  have hdir := setIntegral_restrictOpen g U hS (hSK.trans hKU)
    ((Subtype.val : U → M).extend
      (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U X)) 0)
  have he := setIntegral_restrictOpen g U hS (hSK.trans hKU)
    ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0)
  simp only [Subtype.val_injective.extend_apply] at hdir he
  rwa [hdir, he] at hh

/-- Separation normalizes an ambient direction for the actual local map,
with original volume and the same reciprocal-square loss. -/
theorem scaled_directional_energy_normalize_restrictOpen_le
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (X : (q : M) → TangentSpace I q) {S : Set M}
    (hS : MeasurableSet S) (hSU : S ⊆ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a))
      {r τ d B : ℝ},
      IntegrableOn ((Subtype.val : U → M).extend
        (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U X)) 0)
        S (riemannianVolumeMeasure I M g) →
      0 < r → 0 < τ → τ * r ≤ d →
      r ^ (-(Module.finrank ℝ E : ℝ)) * (∫ q in S,
        ((Subtype.val : U → M).extend
          (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U X)) 0) q
            ∂riemannianVolumeMeasure I M g) ≤ B →
      let Xd := fun q => d⁻¹ • X q
      IntegrableOn ((Subtype.val : U → M).extend
        (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U Xd)) 0)
        S (riemannianVolumeMeasure I M g) ∧
      r ^ (2 - (Module.finrank ℝ E : ℝ)) * (∫ q in S,
        ((Subtype.val : U → M).extend
          (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U Xd)) 0) q
            ∂riemannianVolumeMeasure I M g) ≤ (τ ^ 2)⁻¹ * B := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu r τ d B hI hr hτ hsep hB
  let Xu := restrictOpenTangentField U X
  have hiU := (integrableOn_restrictOpen_iff g U hS hSU
    ((Subtype.val : U → M).extend (weakIntrinsicDirectionalEnergyDensity hu Xu) 0)).mpr hI
  simp only [Subtype.val_injective.extend_apply] at hiU
  have he := setIntegral_restrictOpen g U hS hSU
    ((Subtype.val : U → M).extend (weakIntrinsicDirectionalEnergyDensity hu Xu) 0)
  simp only [Subtype.val_injective.extend_apply] at he
  rw [← he] at hB
  have hN := scaled_directional_energy_normalize_le hu Xu hiU hr hτ hsep hB
  have hfield : restrictOpenTangentField U (fun q => d⁻¹ • X q) =
      fun q => d⁻¹ • Xu q := by
    funext q
    simp only [Xu, restrictOpenTangentField_apply]
    rfl
  rw [hfield]
  have heN := setIntegral_restrictOpen g U hS hSU
    ((Subtype.val : U → M).extend
      (weakIntrinsicDirectionalEnergyDensity hu (fun q => d⁻¹ • Xu q)) 0)
  simp only [Subtype.val_injective.extend_apply] at heN
  refine ⟨?_, ?_⟩
  · apply (integrableOn_restrictOpen_iff g U hS hSU
      ((Subtype.val : U → M).extend
        (weakIntrinsicDirectionalEnergyDensity hu (fun q => d⁻¹ • Xu q)) 0)).mp
    simpa only [Subtype.val_injective.extend_apply] using! hN.1
  · rw [← heN]
    exact hN.2


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
