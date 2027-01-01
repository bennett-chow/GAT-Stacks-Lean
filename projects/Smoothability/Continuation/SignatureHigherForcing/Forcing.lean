import Continuation.SignatureHigherForcing.Divergence
import Continuation.SignatureLocalRoughEquation.Energy

/-! Higher Sobolev forcing for a genuine scalar observation of the rough tensor resolvent. -/
noncomputable section

open Set TopologicalSpace MeasureTheory TauCeti Filter Bundle DifferentialGeometry Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Distributions Topology

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {V Ω : Opens E}

/-- The same L² forcing belongs to H^m if its three scalar value terms and its mixed
divergence belong to H^m, with the smooth weight controlled on the compactly contained patch. -/
theorem exists_Wkp_value_eq_weighted_forcing
    (m : ℕ) (hV : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω)
    {J : E → ℝ} (hJ : ContDiffOn ℝ ∞ J Ω) {f r l : E → ℝ}
    (hf : ∃ a : Wkp μ V 2 m, Wkp.value m a =ᵐ[μ.restrict V] f)
    (hr : ∃ a : Wkp μ V 2 m, Wkp.value m a =ᵐ[μ.restrict V] r)
    (hl : ∃ a : Wkp μ V 2 m, Wkp.value m a =ᵐ[μ.restrict V] l)
    (F Z : Lp ℝ 2 (μ.restrict V))
    (hz : ∃ z : Wkp μ V 2 m, Wkp.value m z = Z)
    (hF : F =ᵐ[μ.restrict V] fun y => J y * (f y - r y + l y) - 2 * Z y) :
    ∃ H : Wkp μ V 2 m, Wkp.value m H = F := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hr
  obtain ⟨c, hc⟩ := hl
  obtain ⟨z, hz⟩ := hz
  let q := a - b + c
  have hq : Wkp.value m q = Wkp.value m a - Wkp.value m b + Wkp.value m c := by
    change Wkp.valueL m (a - b + c) = _
    simp only [map_add, map_sub, Wkp.valueL_apply]
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn Ω.isOpen hV hVΩ m hJ q
  refine ⟨w - (2 : ℝ) • z, Lp.ext ?_⟩
  have he : Wkp.value m (w - (2 : ℝ) • z) = Wkp.value m w - (2 : ℝ) • Z := by
    change Wkp.valueL m (w - (2 : ℝ) • z) = _
    rw [map_sub, map_smul, Wkp.valueL_apply, Wkp.valueL_apply, hz]
  rw [he]
  filter_upwards [Lp.coeFn_sub (Wkp.value m w) ((2 : ℝ) • Z), Lp.coeFn_smul (2 : ℝ) Z,
    hw, ha, hb, hc, hF, Lp.coeFn_add (Wkp.value m a - Wkp.value m b) (Wkp.value m c),
    Lp.coeFn_sub (Wkp.value m a) (Wkp.value m b)] with y hs hsm hw' ha' hb' hc' hF' hplus hminus
  rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hw', hq, hplus, Pi.add_apply,
    hminus, Pi.sub_apply, ha', hb', hc', hF']

end Smoothability

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- On a compactly contained patch, H^(m+1) regularity of the solution observations and H^m
regularity of the observed input give H^m forcing for the original rough resolvent energy
equation. The chart derivative and all compact tests still refer to the same observation. -/
theorem exists_rough_resolvent_chart_energy_Wkp_forcing
    (m : ℕ) (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (f : TensorL2 0 k g)
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (V Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (hV : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω) :
    let χ := extChartAt I a
    let ht : (V : Set E) ⊆ χ.target := subset_closure.trans (hVΩ.trans (hΩ.trans
      (image_subset_iff.mpr (χ.mapsTo.mono_left (by
        simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha)))))
    let b := Module.finBasis ℝ E
    let μ := b.addHaar
    let T := fun Q : Tensor0SField ∞ k (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
    let R := tensorResolventL2 g 0 k f
    (∃ w : Wkp μ V 2 m, Wkp.value m w =ᵐ[μ.restrict V] T B f) →
    (∀ Q, ∃ w : Wkp μ V 2 (m + 1), Wkp.value (m + 1) w =ᵐ[μ.restrict V] T Q R) →
    ∃ (D : Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)) (F : Wkp μ V 2 m),
      HasWeakFDerivOn μ Ω (T B R) D ∧ ∀ φ : 𝓓(V, ℝ),
        (∫ y in (V : Set E), ∑ i, chartTestFlux g a ht φ i y * D y (b i) ∂μ) =
          ∫ y in (V : Set E), φ y * Wkp.value m F y ∂μ := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let χ := extChartAt I a
  let b := Module.finBasis ℝ E
  let μ := b.addHaar
  let J := fun y => chartVolumeDensity (I := I) a (χ.symm y)
  let T := fun Q : Tensor0SField ∞ k (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
  let R := tensorResolventL2 g 0 k f
  have hs : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have ht : (Ω : Set E) ⊆ χ.target := hΩ.trans (image_subset_iff.mpr (χ.mapsTo.mono_left hs))
  have hJ : ContDiffOn ℝ ∞ J Ω := contDiffOn_chartDensity_comp_symm g a ht
  dsimp only
  intro hInput hSol
  have hLower (Q) : ∃ w : Wkp μ V 2 m, Wkp.value m w =ᵐ[μ.restrict V] T Q R := by
    obtain ⟨w, hw⟩ := hSol Q
    exact ⟨Wkp.lowerOrder m w, hw⟩
  obtain ⟨D, F, hD, hE, N, Z, hF, hZ⟩ :=
    exists_rough_resolvent_chart_energy g B f a hK ha V Ω hΩ hV subset_closure hVΩ
  have hz := exists_Wkp_value_eq_weighted_divergence m hV hVΩ hJ b
    (fun j => (T (N j) R : E → ℝ)) (fun j => hSol (N j)) Z hZ
  obtain ⟨w, hw⟩ := exists_Wkp_value_eq_weighted_forcing m hV hVΩ hJ hInput (hLower B)
    (hLower (roughLap0SField g B)) F Z hz hF
  refine ⟨D, w, hD, fun φ => ?_⟩
  rw [hw]
  exact hE φ

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
