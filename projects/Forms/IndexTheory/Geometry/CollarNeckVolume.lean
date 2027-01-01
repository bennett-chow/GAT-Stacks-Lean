import IndexTheory.Geometry.CollarProductMetric
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Measure.Product
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-!
# Integration along an isometric neck

Change of variables along an isometric neck and Fubini on the product `Y × ℝ`.
-/
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### Change of variables along an isometric neck (APS step A2.4, H4)

For the neck `c : Y × ℝ ⇢ M` and an open `V ⊆ c.source` on which `c` is an isometry from
`h + dt²` to `g`, integrals over `c(A)` (`A ⊆ V` measurable) are integrals over `A` for the
product volume, which is `vol_h × ds`. -/

namespace Collar

section NeckVolume

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem cv_localDiffeo (V : Opens (Y × ℝ)) (hV : (V : Set (Y × ℝ)) ⊆ c.source) :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ (fun q : V => c q) :=
  DifferentialGeometry.isLocalDiffeomorph_restrict_open V
    fun q => c.isLocalDiffeomorphAt _ _ ∞ (hV q.2)

/-- **Change of variables along an isometric neck.** -/
theorem setIntegral_neck_image (V : Opens (Y × ℝ)) (hV : (V : Set (Y × ℝ)) ⊆ c.source)
    (hiso : ∀ p ∈ (V : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p w) = (productMetric h).inner p v w)
    {A : Set (Y × ℝ)} (hAV : A ⊆ V) (F : M → ℝ) :
    ∫ x in c '' A, F x ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g =
      ∫ p in A, F (c p) ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
        (productMetric h) := by
  have : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ((𝓡 3).prod 𝓘(ℝ, ℝ)) V.isOpen)
  let _ : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  set f : V → M := fun q => c q with hfdef
  have hf := cv_localDiffeo c V hV
  have hinj : Function.Injective f := fun q q' hqq' =>
    Subtype.ext (c.toPartialEquiv.injOn (hV q.2) (hV q'.2) hqq')
  have hdf : ∀ q : V, mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) f q =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (q : Y × ℝ) := fun q => by
    have h1 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (q : Y × ℝ) :=
      (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds (hV q.2))).mdifferentiableAt (by simp)
    have := h1.hasMFDerivAt.comp q (hasMFDerivAt_subtype_val (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) V q)
    refine this.mfderiv.trans ?_
    ext v
    rfl
  have hmetric : ∀ (q : V) (v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) q),
      ((productMetric h).restrictOpen V).inner q v w =
        g.inner (f q) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) f q v)
          (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) f q w) := fun q v w => by
    rw [hdf q, SmoothRiemannianMetric.restrictOpen_inner]
    exact (hiso q q.2 v w).symm
  have hopen : Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  have hmap := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry
    ((productMetric h).restrictOpen V) g f hf hinj hmetric
  have himg : c '' A ⊆ range f := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hAV hp⟩, rfl⟩
  have hpre : f ⁻¹' (c '' A) = (Subtype.val : V → Y × ℝ) ⁻¹' A := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      have : p = q := c.toPartialEquiv.injOn (hV (hAV hp)) (hV q.2) hpq
      change (q : Y × ℝ) ∈ A
      rw [← this]
      exact hp
    · intro hq
      exact ⟨q, hq, rfl⟩
  have e1 := hopen.measurableEmbedding.setIntegral_map
    (μ := riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := V)
      ((productMetric h).restrictOpen V)) F (c '' A)
  rw [hmap, Measure.restrict_restrict_of_subset himg, hpre] at e1
  rw [e1]
  have hmapV := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen
    (productMetric h) V
  have e2 := V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.setIntegral_map
    (μ := riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := V)
      ((productMetric h).restrictOpen V)) (fun p => F (c p)) A
  simp only at hmapV
  have e3 := congrArg (fun μ : Measure (Y × ℝ) => ∫ y in A, F (c y) ∂μ) hmapV
  simp only [Measure.restrict_restrict_of_subset hAV] at e3
  exact e2.symm.trans e3

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] in
private theorem cv_setIntegral_cast {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (s : Set X) (f : X → ℝ) :
    ∫ x in s, f x ∂(cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) =
      @integral X ℝ _ _ m₁ (@Measure.restrict X m₁ μ s) f := by
  cases hm
  rfl

/-- **Fubini on the product collar**: for `G` continuous with compact support,
`∫_{Y × T} G = ∫_T ∫_Y G(y, s) dvol_h ds`. -/
theorem setIntegral_product_slab (G : Y × ℝ → ℝ) (hG : Continuous G) (hGc : HasCompactSupport G)
    (T : Set ℝ) :
    ∫ p in (univ : Set Y) ×ˢ T, G p ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ))
        (M := Y × ℝ) (productMetric h) =
      ∫ s in T, ∫ y, G (y, s) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h := by
  have hprod := DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_product_real_of_inner_eq
    h (productMetric h) (fun y s v' w' a c => productMetric_inner h (y, s) (v', a) (w', c))
  have hPB : (Prod.instMeasurableSpace : MeasurableSpace (Y × ℝ)) = borel (Y × ℝ) :=
    Prod.borelSpace.measurable_eq
  rw [hprod, cv_setIntegral_cast hPB]
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  refine integral_prod_symm G ?_
  have hint : Integrable G ((riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h).prod volume) := by
    let : MeasurableSpace (Y × ℝ) := Prod.instMeasurableSpace
    have : OpensMeasurableSpace (Y × ℝ) := Prod.opensMeasurableSpace
    exact hG.integrable_of_hasCompactSupport hGc
  exact hint.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

end NeckVolume

end Collar

end IndexTheory
