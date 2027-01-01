import Continuation.SignatureMixedChartProbe.ScalarEquation
import Continuation.SignatureChartMixedForcing.Family
import Continuation.SignatureCoordinateDivergence.Weak
import TauCeti.Analysis.Sobolev.TestFunctionLp

/-! Positive divergence-form energy equation for the actual rough resolvent observations. -/

noncomputable section
open Bundle Filter Set TopologicalSpace MeasureTheory Smoothability TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology Distributions BigOperators ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

section Restriction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {V Ω : Opens E}

private def largerTest (h : V ≤ Ω) (φ : 𝓓(V, ℝ)) : 𝓓(Ω, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans h⟩

private theorem test_restrict [OpensMeasurableSpace E] (μ : Measure E) (h : V ≤ Ω)
    (J t : E → ℝ) (φ : 𝓓(V, ℝ)) :
    (∫ y in (Ω : Set E), J y * φ y * t y ∂μ) = ∫ y in (V : Set E), J y * φ y * t y ∂μ := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet h
  intro y hy
  change J y * φ y * t y = 0
  rw [show φ y = 0 from φ.zero_on_compl hy.2, mul_zero, zero_mul]

private theorem line_test_restrict [OpensMeasurableSpace E] (μ : Measure E) (h : V ≤ Ω)
    (J t : E → ℝ) (φ : 𝓓(V, ℝ)) (v : E) :
    (∫ y in (Ω : Set E), J y * lineDeriv ℝ (φ : E → ℝ) y v * t y ∂μ) =
      ∫ y in (V : Set E), J y * lineDeriv ℝ (φ : E → ℝ) y v * t y ∂μ := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet h
  intro y hy
  change J y * lineDeriv ℝ (φ : E → ℝ) y v * t y = 0
  rw [lineDeriv_of_notMem_tsupport (fun hz => hy.2 (φ.tsupport_subset hz)), mul_zero, zero_mul]

end Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

private theorem principal_restrict (g : SmoothRiemannianMetric I M) (a : M) {V Ω : Opens E}
    (h : V ≤ Ω) (ht : (Ω : Set E) ⊆ (extChartAt I a).target) (φ : 𝓓(V, ℝ))
    {w : E → ℝ} {D : E → E →L[ℝ] ℝ} (hw : HasWeakFDerivOn (Module.finBasis ℝ E).addHaar Ω w D) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let b := Module.finBasis ℝ E
    let χ := extChartAt I a
    (∫ y in (Ω : Set E), chartVolumeDensity (I := I) a (χ.symm y) *
      laplacian (LeviCivita g) g (chartTestPullback a ht (largerTest h φ)) (χ.symm y) *
        w y ∂b.addHaar) =
      -(∫ y in (V : Set E), ∑ i,
        chartTestFlux g a (fun _ hy => ht (h hy)) φ i y * D y (b i) ∂b.addHaar) := by
  apply (integral_chartTestPullback_laplacian_mul_eq_neg g a ht (largerTest h φ) hw).trans
  apply congrArg Neg.neg
  change (∫ y in (Ω : Set E), ∑ i, chartTestFlux g a (fun _ hy => ht (h hy)) φ i y *
      D y (Module.finBasis ℝ E i) ∂(Module.finBasis ℝ E).addHaar) = _
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet h
  intro y hy
  apply Finset.sum_eq_zero
  intro i _
  exact mul_eq_zero_of_left ((chartTestFlux g a (fun _ hy => ht (h hy)) φ i).zero_on_compl hy.2) _

variable [CompactSpace M] [BoundarylessManifold I M]

/-- The first derivative of the actual observation on Ω satisfies a positive divergence-form
equation on V with one scalar L² right-hand side for every compact probe on V. The final
clause identifies that right-hand side with the native lower-order observations and the
distributional divergence of a finite family of fixed chart probes. -/
theorem exists_rough_resolvent_chart_energy (g : SmoothRiemannianMetric I M)
    {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M)) (f : TensorL2 0 k g)
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (V Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) {L : Set E}
    (hL : IsCompact L) (hVL : (V : Set E) ⊆ L) (hLΩ : L ⊆ Ω) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let χ := extChartAt I a
    let ht : (V : Set E) ⊆ χ.target := hVL.trans (hLΩ.trans (hΩ.trans (image_subset_iff.mpr
      (χ.mapsTo.mono_left (by
        simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha)))))
    let b := Module.finBasis ℝ E
    let μ := b.addHaar
    let J := fun y => chartVolumeDensity (I := I) a (χ.symm y)
    let obs := fun T : Tensor0SField ∞ k (I := I) (M := M) =>
      tensorL2ChartObservation g T a hK ha Ω hΩ
    let R := tensorResolventL2 g 0 k f
    let w := obs B R
    ∃ (D : Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)) (F : Lp ℝ 2 (μ.restrict V)),
      HasWeakFDerivOn μ Ω w D ∧
      (∀ φ : 𝓓(V, ℝ), (∫ y in (V : Set E), ∑ i, chartTestFlux g a ht φ i y * D y (b i) ∂μ) =
        ∫ y in (V : Set E), φ y * F y ∂μ) ∧
      ∃ (N : Fin (Module.finrank ℝ E) → Tensor0SField ∞ k (I := I) (M := M))
        (Z : Lp ℝ 2 (μ.restrict V)),
        (F =ᵐ[μ.restrict V] fun y => J y * (obs B f y - w y + obs (roughLap0SField g B) R y) -
          2 * Z y) ∧
        ∀ φ : 𝓓(V, ℝ), (∑ j, ∫ y in (V : Set E),
          J y * lineDeriv ℝ (φ : E → ℝ) y (b j) * obs (N j) R y ∂μ) =
            -(∫ y in (V : Set E), φ y * Z y ∂μ) := by
  classical
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let χ := extChartAt I a
  let b := Module.finBasis ℝ E
  let μ := b.addHaar
  let J := fun y => chartVolumeDensity (I := I) a (χ.symm y)
  let obs := fun T : Tensor0SField ∞ k (I := I) (M := M) =>
    tensorL2ChartObservation g T a hK ha Ω hΩ
  let R := tensorResolventL2 g 0 k f
  let s := tensorResolvent g 0 k f
  let w := obs B R
  let q := obs B (R - f)
  let d := obs (roughLap0SField g B) R
  have hs : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have ht : (Ω : Set E) ⊆ χ.target := hΩ.trans (image_subset_iff.mpr (χ.mapsTo.mono_left hs))
  have h : V ≤ Ω := hVL.trans hLΩ
  have hi : ∀ x ∈ K, I.IsInteriorPoint x := fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨G, _, hweak, _⟩ := exists_weak_first_tensorL2ChartObservation g B a hK ha Ω hΩ hi
  let D := G s
  have hw : HasWeakFDerivOn μ Ω w D := hweak s
  obtain ⟨N, hN⟩ := exists_rough_resolvent_scalar_chart_equation g B a hK ha Ω hΩ
  obtain ⟨Z, hZ⟩ := exists_sum_tensorObservation_chartDensity_forcing g N b s a hK ha hi V Ω
    hΩ hL hVL hLΩ
  have hle : μ.restrict (V : Set E) ≤ μ.restrict (Ω : Set E) := Measure.restrict_mono_set μ h
  have hJ : MemLp J ∞ (μ.restrict V) := by
    have hc : ContinuousOn J L := (contDiffOn_chartDensity_comp_symm g a ht).continuousOn.mono hLΩ
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hc
    exact memLp_top_of_bound ((hc.mono hVL).aestronglyMeasurable V.isOpen.measurableSet) C
      (ae_restrict_of_forall_mem V.isOpen.measurableSet fun y hy => hC y (hVL hy))
  have hd : MemLp (fun y => J y * d y) 2 (μ.restrict V) :=
    hJ.fun_mul ((Lp.memLp d).mono_measure hle)
  have hq : MemLp (fun y => J y * q y) 2 (μ.restrict V) :=
    hJ.fun_mul ((Lp.memLp q).mono_measure hle)
  let f₀ := fun y => J y * d y - J y * q y - 2 * Z y
  have hf₀ : MemLp f₀ 2 (μ.restrict V) := (hd.sub hq).sub ((Lp.memLp Z).const_mul 2)
  let F := hf₀.toLp f₀
  have hF : F =ᵐ[μ.restrict V] f₀ := hf₀.coeFn_toLp
  refine ⟨D, F, hw, ?_, N, Z, ?_, hZ⟩
  · intro φ
    let ψ := largerTest h φ
    have hbig := hN f ψ
    let A := ∫ y in (V : Set E), ∑ i,
      chartTestFlux g a (fun _ hy => ht (h hy)) φ i y * D y (b i) ∂μ
    let B₁ := ∫ y in (V : Set E), φ y * Z y ∂μ
    let B₂ := ∫ y in (V : Set E), J y * φ y * d y ∂μ
    let B₃ := ∫ y in (V : Set E), J y * φ y * q y ∂μ
    have hmix : (∑ i, ∫ y in (Ω : Set E),
        J y * lineDeriv ℝ (φ : E → ℝ) y (b i) * obs (N i) R y ∂μ) = -B₁ :=
      (Finset.sum_congr rfl (fun i _ => line_test_restrict μ h J (obs (N i) R) φ (b i))).trans
        (hZ φ)
    have hprincipal := principal_restrict g a h ht φ hw
    change (∫ y in (Ω : Set E), J y * laplacian (LeviCivita g) g (chartTestPullback a ht ψ)
      (χ.symm y) * w y ∂μ) + 2 * (∑ i, ∫ y in (Ω : Set E),
        J y * lineDeriv ℝ (φ : E → ℝ) y (b i) * obs (N i) R y ∂μ) +
        (∫ y in (Ω : Set E), J y * φ y * d y ∂μ) = ∫ y in (Ω : Set E), J y * φ y * q y ∂μ at hbig
    change _ = -A at hprincipal
    rw [hprincipal, hmix, test_restrict μ h J d φ, test_restrict μ h J q φ] at hbig
    change -A + 2 * (-B₁) + B₂ = B₃ at hbig
    have hmul {t : E → ℝ} (ht' : MemLp t 2 (μ.restrict V)) :
        IntegrableOn (fun y => φ y * t y) V μ :=
      memLp_one_iff_integrable.mp ((memLp_testFunction (mu := μ) 2 φ).fun_mul (r := 1) ht')
    have hcalc : (∫ y in (V : Set E), φ y * F y ∂μ) = B₂ - B₃ - 2 * B₁ := by
      calc
        _ = ∫ y in (V : Set E), (φ y * (J y * d y) - φ y * (J y * q y)) -
              2 * (φ y * Z y) ∂μ := by
            apply integral_congr_ae
            filter_upwards [hF] with y hy
            rw [hy]
            dsimp only [f₀]
            ring
        _ = _ := by
          have hs' : IntegrableOn (fun y => φ y * (J y * d y) - φ y * (J y * q y)) V μ :=
            (hmul hd).sub (hmul hq)
          rw [integral_sub hs' ((hmul (Lp.memLp Z)).const_mul 2),
            integral_sub (hmul hd) (hmul hq), integral_const_mul]
          dsimp only [B₁, B₂, B₃]
          simp only [mul_left_comm, mul_assoc]
    change A = _
    rw [hcalc]
    linarith only [hbig]
  · have hdiff : q =ᵐ[μ.restrict Ω] fun y => w y - obs B f y := by
      change (obs B (R - f) : Lp ℝ 2 (μ.restrict Ω)) =ᵐ[μ.restrict Ω] _
      rw [_root_.map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hF, hdiff.filter_mono (ae_mono hle)] with y hy hyq
    rw [hy]
    change J y * d y - J y * q y - 2 * Z y =
      J y * (obs B f y - w y + d y) - 2 * Z y
    rw [hyq]
    ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
