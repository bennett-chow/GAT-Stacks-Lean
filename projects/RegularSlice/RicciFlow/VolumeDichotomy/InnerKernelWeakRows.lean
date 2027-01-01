/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalWeakRows
import RicciFlow.VolumeDichotomy.CompactKernelJacobian
import RicciFlow.VolumeDichotomy.ModelCompactErrors
import RicciFlow.VolumeDichotomy.PengLuKernelCompactness

/-! # Native weak maps on the same locally smooth closed kernel rows -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Raw kernel convergence, actual metric jets, and a compact model coordinate
produce weak maps at the images of the *same* model pole. The volume Jacobian,
operator convergence, extension, source probabilities, and both source
integrals are derived in the proof. Compact bounds may depend on this fixed
outer model and tolerance. -/
theorem InnerKernelComparison.eventually_isWeakSplittingMap
    {l T δ : ℝ} (hdim : Module.finrank ℝ E = 4) (hδ : 0 < δ) (hδ1 : δ < 1)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N)
    (cmp : InnerKernelComparison l T g h Φ)
    (hwin : Icc (splittingStart T δ 1) (splittingEnd T δ 1) ⊆ Ioo l T)
    (hK : ∀ j, IsEvolvingHeatKernel (h j) (splittingStart T δ 1) T (K j))
    {C : Set M} (hC : IsCompact C)
    (p : M) (ν : ℝ → Measure M) (hν : ∀ t, IsProbabilityMeasure (ν t))
    (k : ℝ → M → ℝ) (hmin : IsMinimalConjugateDensity g l T p ν k)
    (hraw : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
        |K j (Φ j p) T (Φ j x) t - k t x| ≤ ε)
    (v : ℝ → M → ℝ) {S : Set ℝ} (hS : IsOpen S)
    (hJS : Icc (splittingStart T δ 1) (splittingEnd T δ 1) ⊆ S)
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ))
    (hzero : ∀ t ∈ S, ∀ x, x ∉ C → v t x = 0)
    (hg : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc (splittingStart T δ 1) (splittingEnd T δ 1) ×ˢ univ))
    {A L V B β : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hV : 0 < V) (hB : 0 ≤ B) (hβ : 0 < β)
    (href : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      ∀ z : TangentSpace 𝓘(ℝ, E) x, cmp.reference.inner x z z ≤ L * (g t).inner x z z)
    (hvol : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      riemannianVolumeDensity cmp.reference (g t) x ≤ V)
    (hkbound : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C, |k t x| ≤ B)
    (hheatBound : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      |derivWithin (fun s => v s x) (Icc (splittingStart T δ 1) (splittingEnd T δ 1)) t -
        laplacian (LeviCivita (g t)) (g t) (v t) x| ≤ A)
    (hgramBound : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      abs (|normGradSqFun (g t) (v t) x - 1| - 1) ≤ A)
    (hmodel : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1),
      (∫⁻ x, ENNReal.ofReal (|derivWithin (fun s => v s x)
        (Icc (splittingStart T δ 1) (splittingEnd T δ 1)) t -
          laplacian (LeviCivita (g t)) (g t) (v t) x| +
            |normGradSqFun (g t) (v t) x - 1|) ∂ν t) ≤ ENNReal.ofReal β)
    (hsmall : 2 * β * (splittingEnd T δ 1 - splittingStart T δ 1) ≤ δ) :
    ∀ᶠ j in atTop, IsWeakSplittingMap (h j) (K j) T δ 1 (Φ j p)
      (fun _ : Fin 1 => transportedScalar (Φ j) v) := by
  let J := Icc (splittingStart T δ 1) (splittingEnd T δ 1)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (splitting_time_order hδ hδ1 zero_lt_one).1
  have hjets (D : Set M) (hD : IsCompact D) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ j ≥ N, ∀ t ∈ J,
        metricDerivNormSupOn D m (cmp.extensionMetric j t) (g t) cmp.reference < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (cmp.jets D hD m ε hε)
    exact ⟨N,fun j hj t ht => hN j hj t (Ioo_subset_Icc_self (hwin ht))⟩
  have hagrees : ∀ᶠ j in atTop, ∃ U : TopologicalSpace.Opens M, C ⊆ U ∧
      (U : Set M) ⊆ (Φ j).source ∧ ∀ t ∈ J, ∀ x ∈ U, ∀ z w : TangentSpace 𝓘(ℝ, E) x,
        (cmp.extensionMetric j t).inner x z w =
          (h j t).inner (Φ j x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x z)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x w) := by
    filter_upwards [cmp.agrees C hC] with j hj
    obtain ⟨U,hU,hCU,hUs,hm⟩ := hj
    exact ⟨⟨U,hU⟩,hCU,hUs,fun t ht => hm t (Ioo_subset_Icc_self (hwin ht))⟩
  let r := fun t x => k t x * riemannianVolumeDensity cmp.reference (g t) x
  have hr (t : ℝ) (ht : t ∈ J) : ContinuousOn (r t) C :=
    ((hmin.fundamental.continuous_slice (hwin ht)).mul
      (riemannianVolumeDensity_contMDiff cmp.reference (g t)).continuous).continuousOn
  have hdensity (ε : ℝ) (hε : 0 < ε) :=
    eventually_kernel_times_volumeDensity_difference_le hdim cmp.reference g cmp.extensionMetric
      hC J (fun η hη => (cmp.jets C hC 0 η hη).mono fun j hj t ht =>
        hj t (Ioo_subset_Icc_self (hwin ht))) hL hV hB hvol href k
      (fun j t x => K j (Φ j p) T (Φ j x) t) hkbound hraw hε
  have hmodels : ∀ t ∈ J,
      (∫ x in C, |derivWithin (fun s => v s x) J t -
        laplacian (LeviCivita (g t)) (g t) (v t) x| * r t x
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M cmp.reference) ≤ β ∧
      1 + (∫ x in C, (|normGradSqFun (g t) (v t) x - 1| - 1) * r t x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M cmp.reference) ≤ β := by
    intro t ht
    let ρ : M → ℝ≥0 := fun x => Real.toNNReal (k t x)
    have hρ : Continuous ρ := continuous_real_toNNReal.comp
      (hmin.fundamental.continuous_slice (hwin ht))
    have hρval (x : M) : (ρ x : ℝ) = k t x :=
      Real.coe_toNNReal _ (hmin.fundamental.positive t (hwin ht) x).le
    have hrep : (riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)).withDensity
        (fun x => (ρ x : ℝ≥0∞)) = ν t := hmin.represents t (hwin ht)
    let : IsProbabilityMeasure ((riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)).withDensity
        (fun x => (ρ x : ℝ≥0∞))) := hrep.symm ▸ hν t
    have hvSlice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) := contMDiffOn_univ.mp
      (hv.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨hJS ht,mem_univ _⟩))
    let eH := fun x => |derivWithin (fun s => v s x) J t -
      laplacian (LeviCivita (g t)) (g t) (v t) x|
    let eD := fun x => |normGradSqFun (g t) (v t) x - 1|
    have hHcont : Continuous eH :=
      ((scalar_time_derivWithin_continuous v hS hJS hJ hv ht).sub
        (contMDiff_laplacian_leviCivita (g t) hvSlice).continuous).abs
    have hDcont : Continuous eD :=
      ((normGradSqFun_contMDiff (g t) hvSlice).continuous.sub continuous_const).abs
    have hout (x : M) (hx : x ∉ C) : eH x = 0 ∧ eD x = 1 := by
      have hc : v t =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact hzero t (hJS ht) y hy
      have hz := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g t)) (g t) hc
      have hd : derivWithin (fun s => v s x) J t = 0 := by
        rw [derivWithin_congr (fun s hs => hzero s (hJS hs) x hx) (hzero t (hJS ht) x hx)]
        simp
      constructor
      · simp only [eH,hd,hz.1,sub_self,abs_zero]
      · change |(g t).inner x (gradientFun (g t) (v t) x) (gradientFun (g t) (v t) x) - 1| = 1
        rw [hz.2]
        simp
    have hHsmall : (∫⁻ x, ENNReal.ofReal (eH x)
        ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)).withDensity
          (fun x => (ρ x : ℝ≥0∞))) ≤ ENNReal.ofReal β := by
      rw [hrep]
      exact (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (abs_nonneg _)))).trans (hmodel t ht)
    have hDsmall : (∫⁻ x, ENNReal.ofReal (eD x)
        ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)).withDensity
          (fun x => (ρ x : ℝ≥0∞))) ≤ ENNReal.ofReal β := by
      rw [hrep]
      exact (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left (abs_nonneg _)))).trans (hmodel t ht)
    have hH := model_compact_correction_le_of_lintegral_le cmp.reference (g t) ρ hρ hC
      0 eH hHcont (fun _ => abs_nonneg _) (fun x hx => (hout x hx).1) hβ.le hHsmall
    have hD := model_compact_correction_le_of_lintegral_le cmp.reference (g t) ρ hρ hC
      1 eD hDcont (fun _ => abs_nonneg _) (fun x hx => (hout x hx).2) hβ.le hDsmall
    simp only [hρval,sub_zero,zero_add] at hH
    simp only [hρval] at hD
    exact ⟨hH,hD⟩
  exact eventually_isWeakSplittingMap_transportedScalar cmp.reference g cmp.extensionMetric h Φ K
    hδ hδ1 hK le_rfl (fun j => Φ j p) v hS hJS hv hC hzero hagrees hjets hg r hr hdensity
    hA hβ hheatBound hgramBound (fun t ht => (hmodels t ht).1)
    (fun t ht => (hmodels t ht).2) hsmall

end RicciFlow.VolumeDichotomy
