/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalCoordinateFirstJet
import RicciFlow.Analysis.Sobolev.CoordinateH1Localization
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Local

/-! # Canonical localized coordinates and spatial jets: contract -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The same canonical first jets identify every actual localized coordinate and spatial partial. -/
def nativeCanonicalLocalizedJetContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  ∀ V : O,
    let qV := q.restrictOpen V.val
    ∀ (α : V.val) (Ω : Set Eucl) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
      (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α),
    ∀ (a b : ℝ), 0 < a → a < b → b < T →
    ∀ (Ω₀ : Set Eucl) (hΩ₀ : IsOpen Ω₀), ∀ hΩ₀Ω : closure Ω₀ ⊆ Ω,
    let hcf := native_compact_coordinate_coframe qV α hΩ hΩc hΩs hΩ₀Ω
    let η := hcf.choose
    let ξ := fun i : Fin (Module.finrank ℝ E) =>
      Chart.chartPullback I α (fun y : Eucl => η y * y i)
    let hξ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (ξ i) := fun i => (hcf.choose_spec.2.2.2.2.1 i).1
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₀)
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let hΩ₀c : IsCompact (closure Ω₀) :=
      hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
    let hΩ₀s : closure Ω₀ ⊆ Chart.chartTargetEuclid (I := I) α :=
      hΩ₀Ω.trans (subset_closure.trans hΩs)
    ∃ (B : Fin (Module.finrank ℝ E) → ℝ) (hB : ∀ i, 0 ≤ B i)
      (hb : ∀ i x, Real.sqrt (qV.inner x (gradFun qV (ξ i) x) (gradFun qV (ξ i) x)) ≤ B i),
    ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
    ∃ J : Fin (Module.finrank ℝ E) → List (JetDirection (Module.finrank ℝ E)) → Lp ℝ 2 μ₀,
      ((∑ i, productJetNormSq 1 (J i)) ≤ N ∧ ∀ i,
        HasProductWeakJet 1 μ₀ (Ioo a b ×ˢ Ω₀) (J i []) (J i) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          (fun y => J i [] (r, y)) =ᵐ[volume.restrict Ω₀]
            fun y => vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
              (hc.choose V Z (pt r)) (κ y)) ∧
        (∀ᵐ r ∂volume.restrict (Icc a b),
          MemWkp 2 2 (fun y => J i [] (r, y)) Ω₀)) ∧
      ∀ (i : Fin (Module.finrank ℝ E))
        (X : compactlySupportedSmoothTangentSections (I := I) (M := V.val)),
        (∀ x, X.val x = gradFun qV (ξ i) x) →
        ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ),
        (∀ x ∈ tsupport X.val, ∀ᶠ z in 𝓝 x, χ (z : M) = 1) →
        ∀ (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |χ x| ≤ A)
          (Y : timeL2 (TensorH1Compl qV 1 0) T),
          ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
            fun r => vectorL2Mul qV (fun x : V.val => χ x)
              (hχ.comp contMDiff_subtype_val) A hA (fun x => ha x)
                (hc.choose V Z (pt r))) →
          ∀ (j : Fin (Module.finrank ℝ E))
            (L : TensorH1Compl qV 1 0 →L[ℝ] TensorH1Compl qV 0 0),
            coordinateH1Realization qV ⟨ξ j, hξ j⟩ L →
            (∀ᵐ r ∂volume.restrict (Icc a b),
              chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
                (scalarH1ToL2 qV (L (Y r))) =ᵐ[volume.restrict Ω₀]
                  fun y => J j [] (r, y)) ∧
            ∀ l, ∀ᵐ r ∂volume.restrict (Icc a b),
              scalarChartPartial qV α hΩ₀ hΩ₀c hΩ₀s l (L (Y r)) =ᵐ[volume.restrict Ω₀]
                fun y => J j [some l] (r, y)

open private chart_product_slices from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private smallerLp smallerLp_coeFn product_weak_derivative_congr
  product_weak_derivative_of_slice product_weak_derivative_unique product_measure_ae_interior
  from RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma scalar_jet_identification (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {T a b : ℝ} (h0a : 0 ≤ a) (hbT : b ≤ T)
    (v : timeL2 (TensorH1Compl g 0 0) T)
    (J : List (JetDirection (Module.finrank ℝ E)) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O)))
    (hJ : HasProductWeakJet 1 ((volume.restrict (Icc a b)).prod (volume.restrict O))
      (Ioo a b ×ˢ O) (J []) J)
    (hv : ∀ᵐ r ∂volume.restrict (Icc a b),
      chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g (v r))
        =ᵐ[volume.restrict O] fun y => J [] (r, y)) :
    ∀ i, ∀ᵐ r ∂volume.restrict (Icc a b),
      scalarChartPartial g α hO hOc hOs i (v r) =ᵐ[volume.restrict O]
        fun y => J [some i] (r, y) := by
  let ν := timeMeasure T
  let μ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O)
  let Q := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
  let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    ((scalarChartPartial g α hO hOc hOs i).compLpL 2 ν v)
  have ht : volume.restrict (Icc a b) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc h0a hbT) le_rfl
  have hle : μ ≤ ν.prod (volume.restrict O) := Measure.prod_mono ht le_rfl
  let U₀ := smallerLp hle U
  let D₀ := fun i => smallerLp hle (DU i)
  have hU₀ : U₀ =ᵐ[μ] U := smallerLp_coeFn hle U
  have hD₀ (i) : D₀ i =ᵐ[μ] DU i := smallerLp_coeFn hle (DU i)
  have hU : ∀ᵐ r ∂ν, (fun y => U (r, y)) =ᵐ[volume.restrict O]
      fun y => Q (v r) y :=
    Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) Q v
  have he : U₀ = J [] := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable U₀).measurable
        (Lp.stronglyMeasurable (J [])).measurable)).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod hU₀, ae_mono ht hU, hv] with r h₀ hu hj
    exact EventuallyEq.trans h₀ (hu.trans hj)
  have hs := (chart_product_slices g α hO hOc hOs v).2.2
  have hslice (i) : ∀ᵐ r ∂volume.restrict (Icc a b),
      _root_.DeGiorgi.HasWeakPartialDeriv i (fun y => D₀ i (r, y))
        (fun y => U₀ (r, y)) O := by
    filter_upwards [ae_mono ht hs, Measure.ae_ae_of_ae_prod hU₀,
      Measure.ae_ae_of_ae_prod (hD₀ i)] with r hr hu hd
    exact (hr i).congr_ae (EventuallyEq.symm hu) (EventuallyEq.symm hd)
  have hd (i) : D₀ i = J [some i] := by
    have hw := product_weak_derivative_of_slice (S := Ioo a b) i (hslice i)
    rw [he] at hw
    exact product_weak_derivative_unique (isOpen_Ioo.prod hO)
      (product_measure_ae_interior hO.measurableSet) hw (hJ.2 [] (by simp) (some i))
  intro i
  have hpart := (chart_product_slices g α hO hOc hOs v).2.1 i
  filter_upwards [ae_mono ht hpart, Measure.ae_ae_of_ae_prod (hD₀ i)] with r hp hd₀
  rw [hd i] at hd₀
  exact hp.symm.trans (EventuallyEq.symm hd₀)

/-- The same canonical jets identify the values and spatial derivatives of localized PDE fields. -/
theorem native_canonical_localized_jets {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hfirst : nativeCanonicalCoordinateFirstJetContract S k hT ht) :
    nativeCanonicalLocalizedJetContract S k hT ht := by
  classical
  unfold nativeCanonicalLocalizedJetContract
  intro q O _σ Test hc pt V qV α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ μ₀ κ hΩ₀c hΩ₀s
  have hj := hfirst V α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
  let B := hj.choose
  let hB : ∀ j, 0 ≤ B j := hj.choose_spec.choose
  let hb : ∀ j x,
      Real.sqrt (qV.inner x (gradFun qV (ξ j) x) (gradFun qV (ξ j) x)) ≤ B j :=
    hj.choose_spec.choose_spec.choose
  let N := hj.choose_spec.choose_spec.choose_spec.choose
  have hN : 0 ≤ N := hj.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hZ := hj.choose_spec.choose_spec.choose_spec.choose_spec.2
  refine ⟨B, hB, hb, N, hN, ?_⟩
  intro Z
  let J := (hZ Z).choose
  have hJn := (hZ Z).choose_spec.1
  have hJ := (hZ Z).choose_spec.2
  refine ⟨J, ⟨hJn, hJ⟩, ?_⟩
  intro i X hX χ hχ hnear A hA ha Y hY j L hL
  have hone (y : Eucl) (hy : y ∈ Ω₀) : χ (κ y) = 1 := by
    have hp : qV.inner (κ y) (X.val (κ y))
        (chartBasisVecFiber (I := I) α i (κ y)) = 1 := by
      rw [hX]
      exact (hcf.choose_spec.2.2.2.2.2.2.1 y hy i i).trans (ite_eq_left rfl)
    have hn : X.val (κ y) ≠ 0 := by
      intro hz
      rw [hz, map_zero, zero_apply] at hp
      exact zero_ne_one hp
    exact (hnear (κ y) (subset_closure hn)).self_of_nhds
  have hξc : HasCompactSupport (ξ j) := (hcf.choose_spec.2.2.2.2.1 j).2.1
  have hloc : coordinateH1LocalizationContract qV ⟨ξ j, hξ j⟩ L :=
    coordinate_h1_localization qV ⟨ξ j, hξ j⟩ L hξc hL
  have htime : volume.restrict (Icc a b) ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc h0a.le hbT.le) le_rfl
  have hval : ∀ᵐ r ∂volume.restrict (Icc a b),
      chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
        (scalarH1ToL2 qV (L (Y r))) =ᵐ[volume.restrict Ω₀]
          fun y => J j [] (r, y) := by
    filter_upwards [ae_mono htime hY, (hJ j).2.1] with r hyr hjr
    have hh := ((hloc.2 (B j) (hB j) (hb j)).2
      (fun x : V.val => χ x) (hχ.comp contMDiff_subtype_val) A hA
      (fun x => ha x) (Y r) (hc.choose V Z (pt r)) hyr).2
      α Ω₀ hΩ₀ hΩ₀c hΩ₀s hone
    exact hh.trans hjr.symm
  refine ⟨hval, ?_⟩
  let v : timeL2 (TensorH1Compl qV 0 0) T := L.compLpL 2 (timeMeasure T) Y
  have hv : v =ᵐ[timeMeasure T] fun r => L (Y r) := L.coeFn_compLpL Y
  have hvj : ∀ᵐ r ∂volume.restrict (Icc a b),
      chartRestrictionLp qV α hΩ₀.measurableSet hΩ₀c hΩ₀s 2
        (scalarH1ToL2 qV (v r)) =ᵐ[volume.restrict Ω₀]
          fun y => J j [] (r, y) := by
    filter_upwards [ae_mono htime hv, hval] with r hvr hr
    rwa [hvr]
  have hpart := scalar_jet_identification qV α hΩ₀ hΩ₀c hΩ₀s h0a.le hbT.le
    v (J j) (hJ j).1 hvj
  intro l
  filter_upwards [ae_mono htime hv, hpart l] with r hvr hr
  rwa [hvr] at hr

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
