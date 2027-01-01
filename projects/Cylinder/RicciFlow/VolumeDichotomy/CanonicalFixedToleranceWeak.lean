/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactWeakErrorTransfer
import RicciFlow.VolumeDichotomy.TransportScalarJets
import RicciFlow.VolumeDichotomy.SpatialScalarJets
import RicciFlow.Bamler.Structure.WeakSplitting
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Constructing the actual closed weak coordinate at fixed tolerance

The scalar is transported through the genuine partial diffeomorphism and
extended by zero. Primitive operator and finite-density errors control its two
actual kernel integrals. The exterior Gram baseline remains equal to one.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A genuine native one-coordinate weak splitting map. The hypotheses are
primitive compact metric-operator and finite-density errors, a smooth model
coordinate, and its model slice errors. They do not posit a source weak map
or source integral convergence. The numerical budget is spatial error times
band length and can be made small at each fixed tolerance. -/
theorem isWeakSplittingMap_transportedScalar_of_compact_errors
    (Φ : PartialDiffeomorph I I M N ∞) (R : SmoothRiemannianMetric I M)
    (g G : ℝ → SmoothRiemannianMetric I M) (h : ℝ → SmoothRiemannianMetric I N)
    (K : KernelFunction N) {a T δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hK : IsEvolvingHeatKernel h a T K) (ha : a ≤ splittingStart T δ 1)
    (p : N) (v : ℝ → M → ℝ) {S : Set ℝ} (hS : IsOpen S)
    (hJS : Icc (splittingStart T δ 1) (splittingEnd T δ 1) ⊆ S)
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (S ×ˢ univ))
    {C : Set M} (hC : IsCompact C)
    (hzero : ∀ t ∈ S, ∀ x, x ∉ C → v t x = 0)
    (U : TopologicalSpace.Opens M) (hCU : C ⊆ U) (hUs : (U : Set M) ⊆ Φ.source)
    (hmetric : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ U,
      ∀ z w : TangentSpace I x, (G t).inner x z w =
        (h t).inner (Φ x) (mfderiv I I Φ x z) (mfderiv I I Φ x w))
    (r : ℝ → M → ℝ)
    (hr : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ContinuousOn (r t) C)
    {A η β : ℝ} (hη : 0 ≤ η)
    (hheatBound : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      |derivWithin (fun s => v s x) (Icc (splittingStart T δ 1) (splittingEnd T δ 1)) t -
        laplacian (LeviCivita (g t)) (g t) (v t) x| ≤ A)
    (hgramBound : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      abs (|normGradSqFun (g t) (v t) x - 1| - 1) ≤ A)
    (hop : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      |laplacian (LeviCivita (G t)) (G t) (v t) x -
        laplacian (LeviCivita (g t)) (g t) (v t) x| ≤ η ∧
      |normGradSqFun (G t) (v t) x - normGradSqFun (g t) (v t) x| ≤ η)
    (hdensity : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1), ∀ x ∈ C,
      |K p T (Φ x) t * riemannianVolumeDensity R (G t) x - r t x| ≤ η)
    (hmodelHeat : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1),
      (∫ x in C, |derivWithin (fun s => v s x)
        (Icc (splittingStart T δ 1) (splittingEnd T δ 1)) t -
          laplacian (LeviCivita (g t)) (g t) (v t) x| * r t x
            ∂riemannianVolumeMeasure I M R) ≤ β)
    (hmodelGram : ∀ t ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1),
      1 + (∫ x in C, (|normGradSqFun (g t) (v t) x - 1| - 1) * r t x
        ∂riemannianVolumeMeasure I M R) ≤ β)
    (hbudget : ENNReal.ofReal (β + (η + A * η * (riemannianVolumeMeasure I M R).real C)) *
      volume (Icc (splittingStart T δ 1) (splittingEnd T δ 1)) ≤ ENNReal.ofReal δ) :
    IsWeakSplittingMap h K T δ 1 p (fun _ : Fin 1 => transportedScalar Φ v) := by
  let J := Icc (splittingStart T δ 1) (splittingEnd T δ 1)
  let u := transportedScalar Φ v
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (splitting_time_order hδ hδ1 zero_lt_one).1
  have hu := transportedScalar_contMDiffOn Φ v hC (hCU.trans hUs) hv hzero
  have hvSlice (t : ℝ) (ht : t ∈ J) : ContMDiff I 𝓘(ℝ) ∞ (v t) := by
    apply contMDiffOn_univ.mp
    exact hv.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hJS ht, mem_univ _⟩)
  have huSlice (t : ℝ) (ht : t ∈ J) : ContMDiff I 𝓘(ℝ) ∞ (u t) := by
    apply contMDiffOn_univ.mp
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hJS ht, mem_univ _⟩)
  let Hs := fun t y => |derivWithin (fun s => u s y) J t -
    laplacian (LeviCivita (h t)) (h t) (u t) y|
  let Ds := fun t y => |normGradSqFun (h t) (u t) y - 1|
  have hslice : ∀ t ∈ J,
      (∫⁻ y, ENNReal.ofReal (Hs t y) ∂conjugateKernelMeasure h K T p t) ≤
        ENNReal.ofReal (β + (η + A * η * (riemannianVolumeMeasure I M R).real C)) ∧
      (∫⁻ y, ENNReal.ofReal (Ds t y) ∂conjugateKernelMeasure h K T p t) ≤
        ENNReal.ofReal (β + (η + A * η * (riemannianVolumeMeasure I M R).real C)) := by
    intro t ht
    have htT : t < T := ht.2.trans_lt (splitting_time_order hδ hδ1 zero_lt_one).2
    let ρ : N → ℝ≥0 := fun y => Real.toNNReal (K p T y t)
    have hρ : Continuous ρ := continuous_real_toNNReal.comp
      ((hK.smooth.contMDiff_spatial (ha.trans ht.1) htT le_rfl).continuous.comp
        (continuous_const.prodMk continuous_id))
    have hρval (y : N) : (ρ y : ℝ) = K p T y t :=
      Real.coe_toNNReal _ (hK.positive t T (ha.trans ht.1) htT le_rfl p y).le
    have hμ : conjugateKernelMeasure h K T p t =
        (riemannianVolumeMeasure I N (h t)).withDensity (fun y => (ρ y : ℝ≥0∞)) := by
      rw [conjugateKernelMeasure_of_lt h K htT]
      rfl
    let : IsProbabilityMeasure ((riemannianVolumeMeasure I N (h t)).withDensity
        (fun y => (ρ y : ℝ≥0∞))) :=
      hμ ▸ hK.isProbabilityMeasure_conjugate (ha.trans ht.1) htT.le le_rfl p
    have hHcont : Continuous (Hs t) :=
      ((scalar_time_derivWithin_continuous u hS hJS hJ hu ht).sub
        (contMDiff_laplacian_leviCivita (h t) (huSlice t ht)).continuous).abs
    have hDcont : Continuous (Ds t) :=
      ((normGradSqFun_contMDiff (h t) (huSlice t ht)).continuous.sub continuous_const).abs
    have hHout (y : N) (hy : y ∉ Φ '' C) : Hs t y = 0 := by
      obtain ⟨hd, hl, _⟩ := transportedScalar_outside_jets Φ v h hC (hCU.trans hUs)
        hJS hzero ht hy
      dsimp only [Hs, u, J]
      rw [hd, hl]
      simp
    have hDout (y : N) (hy : y ∉ Φ '' C) : Ds t y = 1 := by
      have hz := (transportedScalar_outside_jets Φ v h hC (hCU.trans hUs)
        hJS hzero ht hy).2.2
      change |(h t).inner y (gradientFun (h t) (u t) y) (gradientFun (h t) (u t) y) - 1| = 1
      rw [hz]
      simp
    have hinside (x : M) (hx : x ∈ C) :
        Hs t (Φ x) = |derivWithin (fun s => v s x) J t -
          laplacian (LeviCivita (G t)) (G t) (v t) x| ∧
        Ds t (Φ x) = |normGradSqFun (G t) (v t) x - 1| := by
      have hxs := hUs (hCU hx)
      have hl := transportedScalar_laplacian Φ v (G t) (h t) hxs t
        (hvSlice t ht).contMDiffAt
        (eventually_nhds_iff.mpr ⟨U, hmetric t ht, U.isOpen, hCU hx⟩)
      have hg := transportedScalar_normGradSq Φ v (G t) (h t) hxs t
        (hvSlice t ht).contMDiffAt (hmetric t ht x (hCU hx))
      exact ⟨by simp only [Hs, u, transportedScalar_derivWithin Φ v hxs J t, hl],
        by simp only [Ds, u, hg]⟩
    have hdens (x : M) (hx : x ∈ C) :
        |(ρ (Φ x) : ℝ) * riemannianVolumeDensity R (G t) x - r t x| ≤ η := by
      rw [hρval]
      exact hdensity t ht x hx
    have hHt := actual_compact_error_integral_difference_le Φ R (G t) (h t) U hUs
      (hmetric t ht) hC hCU ρ hρ 0 (Hs t) hHcont hHout
      (fun x => |derivWithin (fun s => v s x) J t -
        laplacian (LeviCivita (g t)) (g t) (v t) x|) (r t)
      (((scalar_time_derivWithin_continuous v hS hJS hJ hv ht).sub
        (contMDiff_laplacian_leviCivita (g t) (hvSlice t ht)).continuous).abs.continuousOn)
      (hr t ht) hη (fun x hx => by simpa using hheatBound t ht x hx)
      (fun x hx => by
        rw [(hinside x hx).1, sub_zero]
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
          simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using (hop t ht x hx).1)) hdens
    have hDt := actual_compact_error_integral_difference_le Φ R (G t) (h t) U hUs
      (hmetric t ht) hC hCU ρ hρ 1 (Ds t) hDcont hDout
      (fun x => |normGradSqFun (g t) (v t) x - 1| - 1) (r t)
      ((((normGradSqFun_contMDiff (g t) (hvSlice t ht)).continuous.sub
        continuous_const).abs.sub continuous_const).continuousOn)
      (hr t ht) hη (hgramBound t ht)
      (fun x hx => by
        rw [(hinside x hx).2]
        simpa only [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] using
          (abs_abs_sub_abs_le_abs_sub
            (normGradSqFun (G t) (v t) x - 1)
            (normGradSqFun (g t) (v t) x - 1)).trans (by
              simpa only [sub_sub_sub_cancel_right] using (hop t ht x hx).2)) hdens
    rw [← hμ] at hHt hDt
    have hiH : Integrable (Hs t) (conjugateKernelMeasure h K T p t) := by
      let := hK.isProbabilityMeasure_conjugate (ha.trans ht.1) htT.le le_rfl p
      exact hHcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiD : Integrable (Ds t) (conjugateKernelMeasure h K T p t) := by
      let := hK.isProbabilityMeasure_conjugate (ha.trans ht.1) htT.le le_rfl p
      exact hDcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hiH (Eventually.of_forall fun _ => abs_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hiD (Eventually.of_forall fun _ => abs_nonneg _)]
    constructor
    · apply ENNReal.ofReal_le_ofReal
      have hh := (abs_le.mp hHt).2
      have hm := hmodelHeat t ht
      simp only [zero_add] at hh
      linarith
    · apply ENNReal.ofReal_le_ofReal
      have hh := (abs_le.mp hDt).2
      have hm := hmodelGram t ht
      linarith
  refine ⟨fun _ => hu.mono (Set.prod_mono hJS Subset.rfl), ?_, ?_⟩
  · intro i
    simp only [splittingHeatError, inv_one, ENNReal.ofReal_one, one_mul]
    exact (setLIntegral_mono' measurableSet_Icc (fun t ht => (hslice t ht).1)).trans
      (by simpa only [lintegral_const, Measure.restrict_apply_univ] using hbudget)
  · intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp only [splittingGramError, inv_one, one_pow, ENNReal.ofReal_one, one_mul, ite_true]
    exact (setLIntegral_mono' measurableSet_Icc (fun t ht => (hslice t ht).2)).trans
      (by simpa only [lintegral_const, Measure.restrict_apply_univ] using hbudget)

end RicciFlow.VolumeDichotomy
