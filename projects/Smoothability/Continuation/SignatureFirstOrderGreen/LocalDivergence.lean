import Continuation.SignatureDensityDivergence.WeightedDivergence
import Smoothability.Topology.InteriorChartDerivative
import Smoothability.Topology.RiemannianChartIntegral
import Smoothability.Topology.ChartScalarDerivativeIntegral
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-! # Compact chart localization of the original metric divergence -/
noncomputable section
open Bundle TauCeti TauCeti.Manifold Smoothability Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ F (TangentSpace I : M → Type _)]

private local instance : IsContinuousRiemannianBundle F (TangentSpace I : M → Type _) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

private theorem chartVolumeDensity_mul_divergence_fderiv (a x : M)
    (hx : x ∈ (trivializationAt F (TangentSpace I) a).baseSet) (hInt : I.IsInteriorPoint x)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) :
    let e := trivializationAt F (TangentSpace I) a
    let b := Module.finBasis ℝ F
    chartVolumeDensity (I := I) a x * divergence I Y x =
      ∑ i, fderiv ℝ ((fun y => chartVolumeDensity (I := I) a y *
        e.localFrameCoeff I b i y (Y y)) ∘ (extChartAt I a).symm) (extChartAt I a x) (b i) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt F (TangentSpace I) a
  let b := Module.finBasis ℝ F
  have hδ := ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hq (i) := mdifferentiableAt_localFrameCoeff b hx hY i
  refine (chartVolumeDensity_mul_divergence a x hx Y hY).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact Smoothability.mvfderiv_localFrame_eq_fderiv_chart b a x hx hInt _ (hδ.mul (hq i)) i

/-- Native metric divergence vanishes wherever the original differentiable
vector field vanishes on a neighborhood. -/
theorem divergence_eq_zero_of_eventually_zero
    (Y : ∀ y : M, TangentSpace I y) (x : M)
    (hz : ∀ᶠ y in nhds x, Y y = 0) :
    divergence I Y x = 0 := by
  have h0d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y : M => TotalSpace.mk' F y (0 : TangentSpace I y)) x :=
    mdifferentiableAt_zeroSection ..
  have hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x :=
    h0d.congr_of_eventuallyEq (hz.mono fun y hy => congrArg (TotalSpace.mk' F y) hy)
  have hc := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOn (s := univ)
  have h := hc.congr_of_eventuallyEq hY (mdifferentiableAt_zeroSection ..) (univ_mem) hz
  change divergence I Y x = 0
  rw [divergence_def]
  have h0 : (CovariantDerivative.leviCivitaConnection I M) (fun y => 0) x = 0 :=
    ((CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOn (s := univ)).zero
  rw [h, h0]
  simp

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- A genuinely smooth original vector field supported in a compact subset of one
actual chart has zero total divergence integral for the original metric volume. -/
theorem integral_divergence_eq_zero_of_compact_chart_support
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [BoundarylessManifold I M] (a : M)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (Y y)))
    (K : Set M) (hK : IsCompact K) (hKs : K ⊆ (extChartAt I a).source)
    (hzero : ∀ x, x ∉ K → Y x = 0) :
    (∫ x, divergence I Y x ∂riemannianVolume I M) = 0 := by
  classical
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let χ := extChartAt I a
  let e := trivializationAt F (TangentSpace I) a
  let b := Module.finBasis ℝ F
  let f := fun i y => chartVolumeDensity (I := I) a y * e.localFrameCoeff I b i y (Y y)
  let μ := b.addHaar
  have hYd := hY.mdifferentiable (by simp)
  have hdz (x : M) (hx : x ∉ K) : divergence I Y x = 0 := by
    apply divergence_eq_zero_of_eventually_zero Y x
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hzero y hy
  have hds : tsupport (divergence I Y) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (hdz x hn)
  have hdc : HasCompactSupport (divergence I Y) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hds
  have hdcont : Continuous (divergence I Y) :=
    (contMDiff_divergence (I := I) (n := 0) (m := ∞) (k := ∞)
      (by simp) (by simp) (hY.of_le (by simp))).continuous
  have hdi : Integrable (divergence I Y) (riemannianVolume I M) :=
    hdcont.integrable_of_hasCompactSupport hdc
  have hfs (i) : tsupport (f i) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    apply hx
    simp only [f, hzero x hn, map_zero, mul_zero]
  have hfc (i) : HasCompactSupport (f i) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hfs i)
  have hfu (i) : tsupport (f i) ⊆ χ.source := (hfs i).trans hKs
  have hfsmooth (i) : ContMDiffOn I 𝓘(ℝ) 1 (f i) χ.source := by
    have hq := contMDiffOn_baseSet_localFrameCoeff (I := I) b
      (e := e) (hY.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contMDiffOn i
    have hh := (contMDiffOn_chartVolumeDensity (I := I) (n := 1) a).mul hq
    change ContMDiffOn I 𝓘(ℝ) 1 (f i) e.baseSet at hh
    change ContMDiffOn I 𝓘(ℝ) 1 (f i)
      (trivializationAt F (TangentSpace I) a).baseSet at hh
    change ContMDiffOn I 𝓘(ℝ) 1 (f i) (extChartAt I a).source
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hh
  have hti (i) : IntegrableOn (fun y => fderiv ℝ (f i ∘ χ.symm) y (b i)) χ.target μ := by
    obtain ⟨hq, hqc⟩ := contDiff_hasCompactSupport_chart_zeroExtension
      a (f i) (hfsmooth i) (hfc i) (hfu i)
    have hi : Integrable (fun y => fderiv ℝ
        (χ.target.indicator (f i ∘ χ.symm)) y (b i)) μ :=
      ((hq.continuous_fderiv_apply one_ne_zero).comp
        (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (hqc.fderiv_apply ℝ (b i))
    apply hi.integrableOn.congr_fun _ (measurableSet_extChartAt_target a)
    intro y hy
    exact congrArg (fun L : F →L[ℝ] ℝ => L (b i))
      (chart_zeroExtension_eventuallyEq a (f i) hy).fderiv_eq
  have hu : IsOpen χ.source := by
    change IsOpen (extChartAt I a).source
    simpa only [extChartAt_source] using (chartAt H a).open_source
  change (∫ x, divergence I Y x ∂riemannianVolume I M) = 0
  calc
    (∫ x, divergence I Y x ∂riemannianVolume I M) =
        ∫ x in χ.source, divergence I Y x ∂riemannianVolume I M := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      exact fun x hx => hdz x (fun hk => hx (hKs hk))
    _ = ∫ y in χ.target, chartVolumeDensity (I := I) a (χ.symm y) *
        divergence I Y (χ.symm y) ∂μ := by
      have he := setIntegral_riemannianVolume_chart_of_continuous (I := I) a
        hu.measurableSet (t := χ.source) (by
          change (extChartAt I a).source ⊆ (chartAt H a).source
          simp only [extChartAt_source, subset_refl])
        (divergence I Y) hdcont hdi.integrableOn
      rw [χ.image_source_eq_target] at he
      exact he
    _ = ∫ y in χ.target, ∑ i, fderiv ℝ (f i ∘ χ.symm) y (b i) ∂μ := by
      apply setIntegral_congr_fun (measurableSet_extChartAt_target a)
      intro y hy
      have hx : χ.symm y ∈ e.baseSet := by
        change (extChartAt I a).symm y ∈
          (trivializationAt F (TangentSpace I) a).baseSet
        have hh := χ.map_target hy
        change (extChartAt I a).symm y ∈ (extChartAt I a).source at hh
        simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hh
      have hh := chartVolumeDensity_mul_divergence_fderiv a (χ.symm y) hx
        BoundarylessManifold.isInteriorPoint Y (hYd (χ.symm y))
      change chartVolumeDensity (I := I) a (χ.symm y) * divergence I Y (χ.symm y) =
        ∑ i, fderiv ℝ (f i ∘ χ.symm) (χ (χ.symm y)) (b i) at hh
      rw [χ.right_inv hy] at hh
      exact hh
    _ = ∑ i, ∫ y in χ.target, fderiv ℝ (f i ∘ χ.symm) y (b i) ∂μ :=
      integral_finsetSum _ (fun i _ => hti i)
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact setIntegral_fderiv_chart_eq_zero a (f i) (hfsmooth i) (hfc i) (hfu i) μ (b i)

end TauCeti
