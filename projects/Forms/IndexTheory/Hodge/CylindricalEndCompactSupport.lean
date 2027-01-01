import IndexTheory.Geometry.CylindricalEnd
import IndexTheory.Geometry.CylinderEndTwoForms
import IndexTheory.Hodge.L2HarmonicTwoForms
import IndexTheory.DeRham.DeRhamSingularSigmaCompact
import IndexTheory.Topology.InteriorCohomology
import IndexTheory.DeRham.SingularCohomologyNaturality
import IndexTheory.DeRham.RelativeCone
import IndexTheory.DeRham.DeRhamMayerVietorisNatural
import IndexTheory.DeRham.SmoothSingularDisjointUnion
import IndexTheory.DeRham.CompactSupportCutoff
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Measure.Product
import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume

/-!
# `L²` harmonic two-forms on a cylindrical end are cohomologous to compactly supported forms (E3)

For a cylindrical end `e : Y × ℝ → U` (`CylindricalEnd`):

* `deRhamSingularEquivSigmaCompact_naturality`, `pullbackCohomologyMap_injective_of_singular`:
  naturality of the σ-compact de Rham isomorphism;
* `CylindricalEnd.sliceHomotopyEquiv`: the end `e(Y × (0, ∞))` is homotopy equivalent to `Y`;
  `exists_exact_on_end`: a closed form with an exact slice is exact on the end;
* `CylindricalEnd.lintegral_slice_lt_top`: square integrable forms on `U` have square integrable
  slices on the end (Fubini on `Y × (0, ∞)`);
* `zeroModes_slice_l2Harmonic`: the slices of an `L²` harmonic two-form have no component along
  the zero modes of the odd signature operator `B`;
* `compactSupport_of_l2Harmonic`: for every `L²` harmonic two-form `w` there is a one-form `θ`
  with `w - dθ` compactly supported.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Set
open scoped Manifold ContDiff Topology

namespace IndexTheory

open DeRham CategoryTheory

section SigmaCompactNaturality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [SigmaCompactSpace N] [T2Space N]

/-- **Naturality of the σ-compact de Rham isomorphism** under smooth maps. -/
theorem deRhamSingularEquivSigmaCompact_naturality (f : M → N) (hf : ContMDiff I J ∞ f)
    (k : ℕ) (x : deRhamCohomology (IM := J) (M := N) k) :
    deRhamSingularEquivSigmaCompact I k (pullbackCohomologyMap f hf k x) =
      ssetCohomologyPullback (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) k
        (deRhamSingularEquivSigmaCompact J k x) := by
  apply (singularToSmoothCohomology_bijective_of_sigmaCompact I k).injective
  rw [singularToSmoothCohomology_deRhamSingularEquivSigmaCompact,
    singularToSmoothCohomology_naturality f hf k,
    singularToSmoothCohomology_deRhamSingularEquivSigmaCompact, deRhamHom_pullbackCohomologyMap]

/-- A smooth map that is injective on real singular cohomology is injective on de Rham
cohomology. -/
theorem pullbackCohomologyMap_injective_of_singular (f : M → N) (hf : ContMDiff I J ∞ f)
    (k : ℕ)
    (hinj : Function.Injective (ssetCohomologyPullback
      (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩)) k)) :
    Function.Injective (pullbackCohomologyMap f hf k) := by
  intro x y hxy
  apply (deRhamSingularEquivSigmaCompact J k).injective
  apply hinj
  rw [← deRhamSingularEquivSigmaCompact_naturality I J f hf k x,
    ← deRhamSingularEquivSigmaCompact_naturality I J f hf k y, hxy]

end SigmaCompactNaturality

section EndExact

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

namespace CylindricalEnd

variable (C : CylindricalEnd U Y g o h oY)

/-- The open end `e(Y × (0, ∞))`. -/
def endOpens : TopologicalSpace.Opens U :=
  ⟨C.toFun '' {p | 0 < p.2}, C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)⟩

/-- The slice `y ↦ e(y, u₀)`, `u₀ > 0`, as a map into the end. -/
def sliceIncl {u₀ : ℝ} (hu₀ : 0 < u₀) : Y → C.endOpens :=
  fun y => ⟨C.toFun (y, u₀), ⟨(y, u₀), hu₀, rfl⟩⟩

theorem contMDiff_sliceIncl {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (C.sliceIncl hu₀) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact C.contMDiff.comp (Collar.contMDiff_slice u₀)

/-- The inverse of `e` on the end, as a continuous map to `Y × ℝ`. -/
noncomputable def endInv : C(C.endOpens, Y × ℝ) :=
  ⟨fun x => (C.isOpenEmbedding.isEmbedding.toHomeomorph).symm
      ⟨x.1, (image_subset_range _ _) x.2⟩,
    (C.isOpenEmbedding.isEmbedding.toHomeomorph).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩

theorem toFun_endInv (x : C.endOpens) : C.toFun (C.endInv x) = x := by
  have h := (C.isOpenEmbedding.isEmbedding.toHomeomorph).apply_symm_apply
    ⟨x.1, (image_subset_range _ _) x.2⟩
  exact congrArg Subtype.val h

theorem endInv_toFun (p : Y × ℝ) (hp : 0 < p.2) :
    C.endInv ⟨C.toFun p, ⟨p, hp, rfl⟩⟩ = p :=
  C.isOpenEmbedding.injective (C.toFun_endInv _)

theorem endInv_pos (x : C.endOpens) : 0 < (C.endInv x).2 := by
  obtain ⟨p, hp, hpx⟩ := x.2
  have : C.endInv x = p := C.isOpenEmbedding.injective ((C.toFun_endInv x).trans hpx.symm)
  rw [this]
  exact hp

/-- **The end is homotopy equivalent to `Y`**, via the slice at `u₀`. -/
noncomputable def sliceHomotopyEquiv {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ContinuousMap.HomotopyEquiv Y C.endOpens where
  toFun := ⟨C.sliceIncl hu₀, (C.contMDiff_sliceIncl hu₀).continuous⟩
  invFun := (ContinuousMap.fst).comp C.endInv
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.refl _ |>.cast ?_ rfl⟩
    ext y
    show y = (C.endInv (C.sliceIncl hu₀ y)).1
    rw [show C.sliceIncl hu₀ y = ⟨C.toFun (y, u₀), ⟨(y, u₀), hu₀, rfl⟩⟩ from rfl,
      C.endInv_toFun (y, u₀) hu₀]
  right_inv := by
    refine ⟨{
      toFun := fun z => ⟨C.toFun ((C.endInv z.2).1,
          (1 - (z.1 : ℝ)) * u₀ + (z.1 : ℝ) * (C.endInv z.2).2), ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · refine ⟨_, ?_, rfl⟩
      have h1 := C.endInv_pos z.2
      have h2 : (0 : ℝ) ≤ (z.1 : ℝ) := z.1.2.1
      have h3 : (z.1 : ℝ) ≤ 1 := z.1.2.2
      show 0 < (1 - (z.1 : ℝ)) * u₀ + (z.1 : ℝ) * (C.endInv z.2).2
      rcases h2.lt_or_eq with h4 | h4
      · nlinarith
      · rw [← h4]
        simpa using hu₀
    · refine Continuous.subtype_mk (C.contMDiff.continuous.comp ?_) _
      exact ((continuous_fst.comp (C.endInv.continuous.comp continuous_snd))).prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_snd.comp (C.endInv.continuous.comp continuous_snd))))
    · intro x
      apply Subtype.ext
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rfl
    · intro x
      apply Subtype.ext
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      change C.toFun ((C.endInv x).1, (C.endInv x).2) = x
      exact C.toFun_endInv x

variable [T2Space U] [SigmaCompactSpace U] [CompactSpace Y]

/-- **Closed forms with an exact slice are exact on the end.** If `w` is closed on `U` and
the slice `(e^* w)|_{u₀}` is exact on `Y` for some `u₀ > 0`, then `w` is exact on the end. -/
theorem exists_exact_on_end {k : ℕ}
    (w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (k + 1))
    (hw : DifferentialForm.exteriorDerivative w = 0) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hslice : ∃ θ : DifferentialForm (𝓡 3) Y k,
      Collar.slice u₀ (DifferentialForm.pullback C.toFun C.contMDiff w) =
        DifferentialForm.exteriorDerivative θ) :
    ∃ η : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.endOpens k,
      restrictOpens 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.endOpens (k + 1) w =
        DifferentialForm.exteriorDerivative η := by
  classical
  have : SigmaCompactSpace C.endOpens := sigmaCompactSpace_opens 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) _
  obtain ⟨θ, hθ⟩ := hslice
  have hwA : restrictOpens 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.endOpens (k + 1) w ∈
      cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (M := C.endOpens)) (k + 1) := by
    change ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := C.endOpens)).d (k + 1) (k + 1 + 1)).hom _ = 0
    rw [deRhamCochainComplex_d]
    change DifferentialForm.exteriorDerivative (DifferentialForm.pullback Subtype.val
      contMDiff_subtype_val w) = 0
    rw [← DifferentialForm.exteriorDerivative_pullback, hw]
    exact (DifferentialForm.pullbackLinearMap (Subtype.val : C.endOpens → U) contMDiff_subtype_val
      (k + 1 + 1)).map_zero
  set c := cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (M := C.endOpens)) (k + 1) ⟨_, hwA⟩ with hcdef
  have hinj := pullbackCohomologyMap_injective_of_singular (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (C.sliceIncl hu₀) (C.contMDiff_sliceIncl hu₀) (k + 1)
    (bijective_ssetCohomologyPullback_of_homotopyEquiv (C.sliceHomotopyEquiv hu₀) (k + 1)).1
  have hpb : DifferentialForm.pullback (C.sliceIncl hu₀) (C.contMDiff_sliceIncl hu₀)
      (restrictOpens 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.endOpens (k + 1) w) =
      Collar.slice u₀ (DifferentialForm.pullback C.toFun C.contMDiff w) := by
    change DifferentialForm.pullback (C.sliceIncl hu₀) (C.contMDiff_sliceIncl hu₀)
      (DifferentialForm.pullback Subtype.val contMDiff_subtype_val w) = _
    rw [← DifferentialForm.pullback_comp]
    unfold Collar.slice
    rw [← DifferentialForm.pullback_comp]
    rfl
  have h0 : pullbackCohomologyMap (C.sliceIncl hu₀) (C.contMDiff_sliceIncl hu₀) (k + 1) c = 0 := by
    change (HomologicalComplex.homologyMap (pullbackCochainMap (C.sliceIncl hu₀)
      (C.contMDiff_sliceIncl hu₀)) (k + 1)).hom c = 0
    rw [hcdef, homologyMap_cocomplexCycleClass, cocomplexCycleClass_eq_zero_iff_succ]
    refine ⟨θ, ?_⟩
    rw [deRhamCochainComplex_d]
    change DifferentialForm.exteriorDerivative θ = DifferentialForm.pullback (C.sliceIncl hu₀)
      (C.contMDiff_sliceIncl hu₀) (restrictOpens 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.endOpens (k + 1) w)
    rw [hpb, hθ]
  have hc : c = 0 := hinj (h0.trans (map_zero _).symm)
  rw [hcdef, cocomplexCycleClass_eq_zero_iff_succ] at hc
  obtain ⟨η, hη⟩ := hc
  rw [deRhamCochainComplex_d] at hη
  exact ⟨η, hη.symm⟩

end CylindricalEnd

end EndExact

end IndexTheory

namespace IndexTheory

section EndL2

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ENNReal

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

namespace CylindricalEnd

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
theorem isLocalDiffeomorph (C : CylindricalEnd U Y g o h oY) :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ C.toFun := by
  intro p
  refine DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ p) C.contMDiff.contMDiffOn ⟨C.deriv p, ?_⟩
  ext v
  exact C.deriv_apply p v

private theorem lintegral_cast {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) =
      ∫⁻ x, f x ∂μ := by
  cases hm
  rfl

/-- **`L²` forms on `U` have square-integrable slices on the end.** -/
theorem lintegral_slice_lt_top (C : CylindricalEnd U Y g o h oY)
    (w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2)
    (hw : Integrable (fun x => metricExteriorInnerAt g x (w x) (w x))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g)) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (metricFormL2Inner h
      (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w))
      (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w)))) < ⊤ := by
  set v := DifferentialForm.pullback C.toFun C.contMDiff w with hv
  set A0 : Set (Y × ℝ) := {p | 0 < p.2} with hA0
  have hA0m : MeasurableSet A0 := (isOpen_lt continuous_const continuous_snd).measurableSet
  let F : Y × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (metricExteriorInnerAt (Collar.productMetric h) p (v p) (v p))
  have hFm : Measurable F :=
    ENNReal.measurable_ofReal.comp (contMDiff_metricExteriorInnerAt _ v v).continuous.measurable
  -- (A) slices: Bochner to Lebesgue
  have hA : ∀ u, ENNReal.ofReal (metricFormL2Inner h (Collar.slice u v) (Collar.slice u v)) ≤
      ∫⁻ y, F (y, u) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h := by
    intro u
    unfold metricFormL2Inner
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_metricExteriorInnerAt h _ _)
      (Filter.Eventually.of_forall fun y => metricExteriorInnerAt_self_nonneg h y _)]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (metricExteriorInnerAt_slice_le h oY v y u)
  -- (C)+(D) Tonelli and the product measure
  have hprod := DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_product_real_of_inner_eq h (Collar.productMetric h)
    (fun y s v' w' a c => Collar.productMetric_inner h (y, s) (v', a) (w', c))
  have hD : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y, F (y, u) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h =
      ∫⁻ p in A0, F p ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
        (Collar.productMetric h) := by
    have hPB : (Prod.instMeasurableSpace : MeasurableSpace (Y × ℝ)) = borel (Y × ℝ) :=
      Prod.borelSpace.measurable_eq
    rw [← lintegral_indicator hA0m, hprod, lintegral_cast hPB]
    have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
    have hFc : Continuous F := ENNReal.continuous_ofReal.comp
      (contMDiff_metricExteriorInnerAt _ v v).continuous
    have hA0p : @MeasurableSet (Y × ℝ) Prod.instMeasurableSpace A0 :=
      measurableSet_lt measurable_const measurable_snd
    have hFp : @Measurable (Y × ℝ) ℝ≥0∞ Prod.instMeasurableSpace _ F := by
      convert hFm
    rw [lintegral_prod_symm' _ (hFp.indicator hA0p)]
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu]
      refine lintegral_congr fun y => ?_
      rw [indicator_of_mem (show (y, u) ∈ A0 from hu)]
    · rw [indicator_of_notMem hu]
      symm
      exact (lintegral_congr fun y => indicator_of_notMem (show (y, u) ∉ A0 from hu) _).trans
        lintegral_zero
  -- (E) pointwise isometry on the end
  let G : U → ℝ≥0∞ := fun x => ENNReal.ofReal (metricExteriorInnerAt g x (w x) (w x))
  have hE : ∫⁻ p in A0, F p ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
        (Collar.productMetric h) =
      ∫⁻ p in A0, G (C.toFun p) ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
        (Collar.productMetric h) := by
    refine setLIntegral_congr_fun hA0m fun p hp => ?_
    simp only [F, G, hv]
    rw [metricExteriorInnerAt_pullback (by norm_num) (Collar.productMetric h) g
      (timeFirstOrientation h oY) C.toFun C.contMDiff p (C.deriv p) (C.deriv_apply p)
      (C.isometry p (le_of_lt hp)) w w]
  -- (F) the pulled-back metric has the same volume on the end
  have hloc := C.isLocalDiffeomorph
  have hinj := C.isOpenEmbedding.injective
  let g' := DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph g
    C.toFun hloc hinj
  have hmetric : ∀ (x : Y × ℝ) (v₁ v₂ : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) x),
      g'.inner x v₁ v₂ = g.inner (C.toFun x)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.toFun x v₁)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.toFun x v₂) :=
    DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner g
      C.toFun hloc hinj
  have hres : (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
        (Collar.productMetric h)).restrict A0 =
      (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) g').restrict A0 := by
    let V : TopologicalSpace.Opens (Y × ℝ) := ⟨A0, isOpen_lt continuous_const continuous_snd⟩
    have hV : (Collar.productMetric h).restrictOpen V = g'.restrictOpen V := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v₁ v₂
      rw [SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner]
      refine (C.isometry x.1 (le_of_lt x.2) v₁ v₂).symm.trans ?_
      exact ((hmetric x.1 v₁ v₂).trans (by rw [C.deriv_apply x.1 v₁, C.deriv_apply x.1 v₂])).symm
    have h1 := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen
      (Collar.productMetric h) V
    have h2 := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen g' V
    simp only at h1 h2
    rw [hV] at h1
    exact h1.symm.trans h2
  -- (G) change of variables along the end
  have hG := DifferentialGeometry.Geometry.Measure.setLIntegral_image_of_injective_local_isometry
    g' g C.toFun hloc hinj hmetric A0 G
  calc (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (metricFormL2Inner h (Collar.slice u v)
          (Collar.slice u v)))
      ≤ ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y, F (y, u) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h :=
        lintegral_mono fun u => hA u
    _ = ∫⁻ x in C.toFun '' A0, G x ∂riemannianVolumeMeasure
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g := by
        rw [hD, hE, hres, hG]
    _ ≤ ∫⁻ x, G x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g :=
        setLIntegral_le_lintegral _ _
    _ < ⊤ := hw.lintegral_lt_top

end CylindricalEnd

end EndL2

end IndexTheory

namespace IndexTheory

section EndCompactSupport

open MeasureTheory DifferentialGeometry.Integral.Measure DeRham
open DifferentialGeometry.Integral.L2 IndexTheory.Analysis IndexTheory.SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

namespace CylindricalEnd

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
/-- Closed forms pull back to closed forms. -/
theorem d_pullback_eq_zero (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : DifferentialForm.exteriorDerivative w = 0) :
    DifferentialForm.exteriorDerivative (DifferentialForm.pullback C.toFun C.contMDiff w) = 0 := by
  rw [← DifferentialForm.exteriorDerivative_pullback, hw]
  exact (DifferentialForm.pullbackLinearMap C.toFun C.contMDiff 3).map_zero

/-- Zero modes vanish for self-dual `L²` harmonic two-forms. -/
theorem zeroModes_slice_selfDual (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : w ∈ l2HarmonicTwoForms g o) (hS : metricHodgeStarTwoForm g o w = (1 : ℝ) • w)
    (i : evenSigIdx h oY) (hi : evenSigEigenvalue h oY i = 0) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (0, Collar.slice 1
      (DifferentialForm.pullback C.toFun C.contMDiff w))) = 0 := by
  have := countable_evenSigIdx h oY
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec h oY).2.2.2.1
  have hgap' : ∀ j, -evenSigEigenvalue h oY j = 0 ∨ c ≤ |-evenSigEigenvalue h oY j| := by
    intro j
    rcases hgap j with h0 | h0
    · left
      rw [h0, neg_zero]
    · right
      rwa [abs_neg]
  have hf := Collar.isHalfCylinderSolution_of_sd_on h oY
    (C.d_pullback_eq_zero hw.1) fun p hp => by
      rw [C.star_pullback_eq_smul w 1 hS p hp, one_smul]
  have hL := C.lintegral_slice_lt_top w hw.2.2
  simp_rw [← Collar.norm_sq_evenFormToL2_zero_pair] at hL
  have h0 := (hf.lintegral_norm_sq_lt_top_iff hc hgap').mp hL i (by rw [hi, neg_zero])
  have h1 := hf.inner_eq i zero_le_one
  rw [h0, mul_zero] at h1
  exact h1

/-- Zero modes vanish for anti-self-dual `L²` harmonic two-forms. -/
theorem zeroModes_slice_antiSelfDual (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : w ∈ l2HarmonicTwoForms g o) (hS : metricHodgeStarTwoForm g o w = (-1 : ℝ) • w)
    (i : evenSigIdx h oY) (hi : evenSigEigenvalue h oY i = 0) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (0, Collar.slice 1
      (DifferentialForm.pullback C.toFun C.contMDiff w))) = 0 := by
  have := countable_evenSigIdx h oY
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec h oY).2.2.2.1
  have hf := Collar.isHalfCylinderSolution_of_asd_on h oY
    (C.d_pullback_eq_zero hw.1) fun p hp => by
      rw [C.star_pullback_eq_smul w (-1) hS p hp, DifferentialForm.neg_apply]
  have hL := C.lintegral_slice_lt_top w hw.2.2
  simp_rw [← Collar.norm_sq_evenFormToL2_zero_pair] at hL
  have h0 := (hf.lintegral_norm_sq_lt_top_iff hc hgap).mp hL i hi.le
  have h1 := hf.inner_eq i zero_le_one
  rw [h0, mul_zero] at h1
  exact h1

/-- **The zero modes of the slices of an `L²` harmonic two-form vanish.** -/
theorem zeroModes_slice_l2Harmonic (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : w ∈ l2HarmonicTwoForms g o) (i : evenSigIdx h oY) (hi : evenSigEigenvalue h oY i = 0) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (0, Collar.slice 1
      (DifferentialForm.pullback C.toFun C.contMDiff w))) = 0 := by
  set S := metricHodgeStarTwoForm g o
  set wp := (1 / 2 : ℝ) • (w + S w) with hwp
  set wm := (1 / 2 : ℝ) • (w - S w) with hwm
  have hmp : wp ∈ l2HarmonicTwoForms g o := Submodule.smul_mem _ _
    (Submodule.add_mem _ hw (star_mem_l2HarmonicTwoForms g o hw))
  have hmm : wm ∈ l2HarmonicTwoForms g o := Submodule.smul_mem _ _
    (Submodule.sub_mem _ hw (star_mem_l2HarmonicTwoForms g o hw))
  have hSp : S wp = (1 : ℝ) • wp := by
    rw [one_smul, hwp, map_smul, map_add, metricHodgeStarTwoForm_apply_twice, add_comm]
  have hSm : S wm = (-1 : ℝ) • wm := by
    have : S w - w = (-1 : ℝ) • (w - S w) := by
      rw [neg_one_smul, neg_sub]
    rw [hwm, map_smul, map_sub, metricHodgeStarTwoForm_apply_twice, smul_smul, this, smul_smul]
    norm_num
  have hsum : w = wp + wm := by
    rw [hwp, hwm, ← smul_add]
    have : w + S w + (w - S w) = (2 : ℝ) • w := by
      rw [two_smul]
      abel
    rw [this, smul_smul]
    norm_num
  have hsl : Collar.slice 1 (DifferentialForm.pullback C.toFun C.contMDiff w) =
      Collar.slice 1 (DifferentialForm.pullback C.toFun C.contMDiff wp) +
        Collar.slice 1 (DifferentialForm.pullback C.toFun C.contMDiff wm) := by
    rw [← Collar.slice_add, ← DifferentialForm.pullback_add, ← hsum]
  rw [hsl, ← add_zero (0 : DifferentialForm (𝓡 3) Y 0), ← Prod.mk_add_mk, map_add,
    inner_add_right, C.zeroModes_slice_selfDual hmp hSp i hi,
    C.zeroModes_slice_antiSelfDual hmm hSm i hi, add_zero]

/-- **E3: an `L²` harmonic two-form on a manifold with a cylindrical end is cohomologous to a
compactly supported form**: `w - dθ` has compact closed support for some one-form `θ`. -/
theorem compactSupport_of_l2Harmonic (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : w ∈ l2HarmonicTwoForms g o) :
    ∃ θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1,
      IsCompact (closure {x | (w - DifferentialForm.exteriorDerivative θ) x ≠ 0}) := by
  classical
  -- the slice at `u = 1` is exact on `Y`
  have hdsl : DifferentialForm.exteriorDerivative
      (Collar.slice 1 (DifferentialForm.pullback C.toFun C.contMDiff w)) = 0 :=
    Collar.exteriorDerivative_slice_of_closed (C.d_pullback_eq_zero hw.1) 1
  obtain ⟨θ, hθ⟩ := Collar.exact_of_zeroModes h oY hdsl fun i hi => C.zeroModes_slice_l2Harmonic hw i hi
  -- hence `w` is exact on the end
  obtain ⟨η, hη⟩ := C.exists_exact_on_end w hw.1 one_pos ⟨θ, hθ⟩
  -- cut off the primitive
  have hs : IsClosed ((C.toFun '' {p | 1 < p.2})ᶜ) :=
    (C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).isClosed_compl
  have ht : IsClosed (C.toFun '' {p | 2 ≤ p.2}) := C.isClosed_image_Ici 2
  have hdisj : Disjoint ((C.toFun '' {p | 1 < p.2})ᶜ) (C.toFun '' {p | 2 ≤ p.2}) := by
    rw [Set.disjoint_left]
    intro x hx hx2
    obtain ⟨p, hp, rfl⟩ := hx2
    exact hx ⟨p, Set.mem_ofPred.mpr (lt_of_lt_of_le one_lt_two hp), rfl⟩
  obtain ⟨χ, hχs, hχt, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (n := ⊤) hs ht hdisj
  have hχ : tsupport χ ⊆ (C.endOpens : Set U) := by
    have h1 : tsupport χ ⊆ C.toFun '' {p | 1 ≤ p.2} := by
      apply closure_minimal _ (C.isClosed_image_Ici 1)
      intro x hx
      by_contra hn
      apply hx
      refine hχs fun hx' => hn ?_
      obtain ⟨p, hp, rfl⟩ := hx'
      exact ⟨p, Set.mem_ofPred.mpr (le_of_lt hp), rfl⟩
    refine h1.trans ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, Set.mem_ofPred.mpr (lt_of_lt_of_le one_pos hp), rfl⟩
  let O : TopologicalSpace.Opens U :=
    ⟨C.toFun '' {p | 2 < p.2}, C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)⟩
  have hOA : O ≤ C.endOpens := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, Set.mem_ofPred.mpr (lt_trans two_pos hp), rfl⟩
  have hO : ∀ x ∈ O, χ x = 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact hχt ⟨p, Set.mem_ofPred.mpr (le_of_lt hp), rfl⟩
  have hc : IsCompact ((O : Set U)ᶜ) := by
    have hK : IsCompact ((C.toFun '' {p | 0 < p.2})ᶜ ∪
        C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc (0 : ℝ) 2)) :=
      C.isCompact_compl.union ((isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous)
    refine hK.of_isClosed_subset O.isOpen.isClosed_compl ?_
    intro x hx
    by_cases hxe : x ∈ C.toFun '' {p | 0 < p.2}
    · right
      obtain ⟨p, hp, rfl⟩ := hxe
      refine ⟨p, ⟨Set.mem_univ _, le_of_lt hp, ?_⟩, rfl⟩
      by_contra h2
      exact hx ⟨p, lt_of_not_ge h2, rfl⟩
    · exact Or.inl hxe
  exact ⟨cutoffForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.endOpens η χ hχ,
    hasCompactSupport_sub_d_cutoffForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.endOpens w η hη χ hχ O
      hOA hO hc⟩

end CylindricalEnd

end EndCompactSupport

end IndexTheory
