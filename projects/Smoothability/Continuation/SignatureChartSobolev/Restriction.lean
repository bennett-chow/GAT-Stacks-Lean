import Continuation.SignatureL2Observation.Value
import TauCeti.Analysis.Sobolev.W1p.Basic

/-! Restricting the first derivative of a completed scalar chart observation as a Sobolev jet. -/
noncomputable section

open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The same basis Haar measure can be used with the chart's literal Borel sigma algebra or
with an ambient Borel instance, including the standard measurable space on Euclidean space.
The predicate may quantify over its restricted L² spaces and weak derivatives. -/
theorem finBasisHaar_borel_iff [m : MeasurableSpace E] [BorelSpace E]
    (P : ∀ [MeasurableSpace E] [BorelSpace E] (μ : Measure E),
      [μ.IsAddHaarMeasure] → Prop) :
    (letI : MeasurableSpace E := borel E
     letI : BorelSpace E := ⟨rfl⟩
     P (Module.finBasis ℝ E).addHaar) ↔ P (Module.finBasis ℝ E).addHaar := by
  borelize E
  rfl

/-- A scalar L² observation with L² weak Fréchet derivative on Ω gives a Sobolev function on
every smaller open V. Its value and its entire gradient functional agree almost everywhere on
V with the original representatives. -/
theorem exists_W1p_restriction_of_weakFDeriv [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {V Ω : Opens E} (hVΩ : V ≤ Ω)
    (u : Lp ℝ 2 (μ.restrict Ω)) (D : Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω))
    (hw : HasWeakFDerivOn μ Ω u D) :
    ∃ w : W1p μ V 2, (W1p.value w =ᵐ[μ.restrict V] u) ∧
      HasWeakFDerivOn μ V (W1p.value w) D ∧
      (fun y => innerSL ℝ (W1p.gradient w y)) =ᵐ[μ.restrict V] D := by
  have hle := Measure.restrict_mono_set μ (SetLike.coe_subset_coe.mpr hVΩ)
  have hu := (Lp.memLp u).mono_measure hle
  let R : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : MemLp (fun y => R (D y)) 2 (μ.restrict V) :=
    R.comp_memLp' ((Lp.memLp D).mono_measure hle)
  let g := hg.toLp (fun y => R (D y))
  have he : (fun y => innerSL ℝ (g y)) =ᵐ[μ.restrict V] D := by
    filter_upwards [hg.coeFn_toLp] with y hy
    change innerSL ℝ (hg.toLp _ y) = D y
    rw [hy]
    ext v
    exact InnerProductSpace.toDual_symm_apply
  have hweak := (hw.mono hVΩ).congr_ae hu.coeFn_toLp.symm
  let w := W1p.mk (hu.toLp u) g (hweak.congr_ae_deriv he.symm)
  refine ⟨w, ?_, ?_, ?_⟩
  · simpa only [w, W1p.value_mk] using hu.coeFn_toLp
  · simpa only [w, W1p.value_mk] using hweak
  · simpa only [w, W1p.gradient_mk] using he

end Smoothability

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Every native completed covariant H¹ tensor observation on an interior chart patch yields
a Sobolev representative on every smaller open for the original chart basis Haar measure. -/
theorem exists_W1p_tensorL2ChartObservation_restriction
    (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) (V Ω : Opens E) (hVΩ : V ≤ Ω)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) :
    let μ := (Module.finBasis ℝ E).addHaar
    let T := (tensorL2ChartObservation g B a hK ha Ω hΩ).comp (TensorH1ComplToTensorL2 g 0 k)
    ∃ G : TensorH1Compl g 0 k →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω),
      (∀ s, HasWeakFDerivOn μ Ω (T s) (G s)) ∧
      ∀ s, ∃ w : W1p μ V 2, (W1p.value w =ᵐ[μ.restrict V] T s) ∧
        HasWeakFDerivOn μ V (W1p.value w) (G s) ∧
        (fun y => innerSL ℝ (W1p.gradient w y)) =ᵐ[μ.restrict V] G s := by
  obtain ⟨G, _, hG, _⟩ := exists_weak_first_tensorL2ChartObservation g B a hK ha Ω hΩ hi
  exact ⟨G, hG, fun s => Smoothability.exists_W1p_restriction_of_weakFDeriv hVΩ _ (G s) (hG s)⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
