import IndexTheory.Geometry.CollarCylinderTrace
import IndexTheory.Geometry.CollarNeckVolume
import IndexTheory.Geometry.CollarNeckWeight
import IndexTheory.Analysis.WhitneyBlockSupertrace
import IndexTheory.Geometry.CollarDiagonalLimit

/-!
# The A4 split for the product-collar parametrix

For the parametrix `Q^± = Ψ(x)Φ(y) K^±_t(x, y) + ψ₂(x)φ₂(y) G̃_t(x, y) P̃^±_y` on a compact domain
`K ⊆ M` bounded by an isometric product neck, the diagonal trace difference splits into an interior
piece `∫_K φ₂ tr(⋆G²_t(x, x))`, which tends to `∫_K L₁`, and a collar piece, which equals the
half-cylinder integral of `φ(u)·collarDensity_t(u, y)`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace IndexTheory

namespace A4Geom

open Collar

section HalfCylinder

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

local instance instMeasY : MeasurableSpace Y := borel Y
local instance instBorelY : BorelSpace Y := ⟨rfl⟩

/-- **The slab `Y × (−ε, 0]` is the half-cylinder** (in the product measure, `u = −s`), for a
weight `φ(u)` vanishing for `u ≥ ε`. -/
theorem setIntegral_slab_eq_halfCylinder (h : SmoothRiemannianMetric (𝓡 3) Y) {ε : ℝ}
    (φ : ℝ → ℝ) (hφ : ∀ u, ε ≤ u → φ u = 0) (f : ℝ × Y → ℝ) :
    ∫ p in (univ : Set Y) ×ˢ Ioc (-ε) 0, φ (-p.2) * f (-p.2, p.1)
        ∂(riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h).prod volume =
      ∫ q, φ q.1 * f q ∂halfCylinderMeasure (I := 𝓡 3) h := by
  have := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 3) h
  set ν := riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h
  set e : ℝ × Y ≃ᵐ Y × ℝ :=
    MeasurableEquiv.prodComm.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y)
      (MeasurableEquiv.neg ℝ)) with he
  have hmp : MeasurePreserving e ((volume : Measure ℝ).prod ν) (ν.prod volume) := by
    have h1 := (MeasurePreserving.id ν).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
    have h2 := h1.comp (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := ν))
    convert h2 using 1
    funext q
    rfl
  have hS : MeasurableSet ((univ : Set Y) ×ˢ Ioc (-ε) 0) := MeasurableSet.univ.prod measurableSet_Ioc
  set F : Y × ℝ → ℝ := fun p => φ (-p.2) * f (-p.2, p.1) with hF
  rw [← integral_indicator hS, ← hmp.integral_comp' (((univ : Set Y) ×ˢ Ioc (-ε) 0).indicator F)]
  have hh : halfCylinderMeasure (I := 𝓡 3) h =
      ((volume : Measure ℝ).prod ν).restrict (Ioi 0 ×ˢ (univ : Set Y)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hh, ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
  have hae : ∀ᵐ q ∂(volume : Measure ℝ).prod ν, q.1 ≠ 0 := by
    have h0 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h0
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  obtain ⟨u, y⟩ := q
  have hu0 : u ≠ 0 := hq
  have he' : e (u, y) = (y, -u) := rfl
  simp only [he', indicator, mem_prod, mem_univ, true_and, and_true, mem_Ioc, mem_Ioi, hF,
    neg_neg]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (lt_of_le_of_ne (by linarith [h1.2]) (Ne.symm hu0)) h2
  · rw [hφ u (by by_contra hue; exact h1 ⟨by linarith, by linarith⟩), zero_mul]
  · rfl

end HalfCylinder

section Neck

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

local instance instMeasM : MeasurableSpace M := borel M
local instance instBorelM : BorelSpace M := ⟨rfl⟩
local instance instMeasY' : MeasurableSpace Y := borel Y
local instance instBorelY' : BorelSpace Y := ⟨rfl⟩
local instance instMeasYR : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
local instance instBorelYR : BorelSpace (Y × ℝ) := ⟨rfl⟩

private theorem cast_setIntegral {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (s : Set X) (f : X → ℝ) :
    ∫ x in s, f x ∂(cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) =
      @integral X ℝ _ _ m₁ (@Measure.restrict X m₁ μ s) f := by
  cases hm
  rfl

/-- **Change of variables from the collar part of `K` to the half-cylinder.** Let `K` meet the
neck `c : Y × (−ε, ε) → M` exactly in `s ≤ 0`, with `c` an isometry from `h + ds²`. For a collar
weight `Φ = φ(u)` (`u = −s`) supported in `|u| < ε` and a function `F` whose values at `c(y, s)`,
`s ∈ (−ε, 0]`, are `D(−s, y)`:
`∫_K Φ F dvol_g = ∫_{(0,∞) × Y} φ(u) D(u, y)`. -/
theorem setIntegral_collar_eq (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
    (g : SmoothRiemannianMetric (𝓡 4) M) (h : SmoothRiemannianMetric (𝓡 3) Y) {K : Set M}
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w)
    (φ : ℝ → ℝ) (hφ : ∀ u, φ u ≠ 0 → |u| < ε) (F : M → ℝ) (D : ℝ × Y → ℝ)
    (hF : ∀ p ∈ (univ ×ˢ Ioc (-ε) 0 : Set (Y × ℝ)), F (c p) = D (-p.2, p.1)) :
    ∫ x in K, neckWeight c φ x * F x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ q, φ q.1 * D q ∂halfCylinderMeasure (I := 𝓡 3) h := by
  set A : Set (Y × ℝ) := univ ×ˢ Ioc (-ε) 0 with hA
  have hAV : A ⊆ univ ×ˢ Ioo (-ε) ε := fun p hp => ⟨trivial, hp.2.1, hp.2.2.trans_lt hε⟩
  have hAK : c '' A ⊆ K := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hside p.1 p.2 (hAV hp).2).mpr hp.2.2
  have hzero : ∀ x ∈ K \ c '' A, neckWeight c φ x * F x = 0 := by
    rintro x ⟨hxK, hxA⟩
    by_cases hx : x ∈ c.target
    · have hw : neckWeight c φ x = φ (-(c.symm x).2) := by simp [neckWeight, hx]
      rw [hw]
      by_cases h0 : φ (-(c.symm x).2) = 0
      · rw [h0, zero_mul]
      · exfalso
        have hb := hφ _ h0
        rw [abs_neg, abs_lt] at hb
        have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hx
        have hs : (c.symm x).2 ∈ Ioo (-ε) ε := hb
        have hle : (c.symm x).2 ≤ 0 := by
          have := (hside (c.symm x).1 (c.symm x).2 hs).mp (by
            rw [show ((c.symm x).1, (c.symm x).2) = c.symm x from rfl, hcx]; exact hxK)
          exact this
        exact hxA ⟨c.symm x, ⟨trivial, hs.1, hle⟩, hcx⟩
    · simp [neckWeight, hx]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hAK hzero]
  let V : TopologicalSpace.Opens (Y × ℝ) := ⟨univ ×ˢ Ioo (-ε) ε, isOpen_univ.prod isOpen_Ioo⟩
  rw [setIntegral_neck_image c h g V hsrc hiso hAV]
  have hAm : MeasurableSet A := by
    have : A = (univ ×ˢ Ioi (-ε)) ∩ (univ ×ˢ Iic 0) := by
      rw [hA, prod_inter_prod, univ_inter, Ioi_inter_Iic]
    rw [this]
    exact (isOpen_univ.prod isOpen_Ioi).measurableSet.inter
      (isClosed_univ.prod isClosed_Iic).measurableSet
  rw [setIntegral_congr_fun hAm (g := fun p => φ (-p.2) * D (-p.2, p.1)) fun p hp => by
    simp only
    rw [neckWeight_apply_of_mem c φ (hsrc (hAV hp)), hF p hp]]
  have hprod :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_product_real_of_inner_eq
    h (productMetric h) (fun y s v' w' a c => productMetric_inner h (y, s) (v', a) (w', c))
  have hPB : (Prod.instMeasurableSpace : MeasurableSpace (Y × ℝ)) = borel (Y × ℝ) :=
    Prod.borelSpace.measurable_eq
  rw [hprod, cast_setIntegral hPB]
  have hφ' : ∀ u, ε ≤ u → φ u = 0 := fun u hu => by
    by_contra h0
    have := hφ u h0
    rw [abs_lt] at this
    linarith [this.2]
  exact setIntegral_slab_eq_halfCylinder h φ hφ' D


section Param

open IndexTheory.Analysis DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open SpectralEta

local instance finAltA (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite

local instance finFormA (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

local instance finEvenA (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.EvenFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)))

local instance finOddA (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.OddFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)))

/-- The per-degree interior kernels `G⁰, …, G⁴` (e.g. a Gaussian parametrix on `M`). -/
structure InteriorKernels (M : Type) [TopologicalSpace M] [ChartedSpace Euclidean4 M] where
  G₀ : ℝ → M → M → (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ)
  G₁ : ℝ → M → M → (Euclidean4 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 1]→L[ℝ] ℝ)
  G₂ : ℝ → M → M → (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)
  G₃ : ℝ → M → M → (Euclidean4 [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 3]→L[ℝ] ℝ)
  G₄ : ℝ → M → M → (Euclidean4 [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 4]→L[ℝ] ℝ)

variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)

/-- The block-diagonal Whitney kernel `G̃_t = diag(G̃⁰_t, …, G̃⁴_t)`. -/
def InteriorKernels.block (I : InteriorKernels M) (t : ℝ) (x y : M) :
    Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  WM.blockTransfer (I.G₀ t) (I.G₁ t) (I.G₂ t) (I.G₃ t) (I.G₄ t) x y

/-- The Whitney projection `π_x = ι_x ρ_x` (degreewise) onto the tangent image. -/
def projFibre (x : M) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  Whitney.FormFibre4.blockDiag ((WM.ι 0 x).comp (WM.ρ 0 x)) ((WM.ι 1 x).comp (WM.ρ 1 x))
    ((WM.ι 2 x).comp (WM.ρ 2 x)) ((WM.ι 3 x).comp (WM.ρ 3 x)) ((WM.ι 4 x).comp (WM.ρ 4 x))

/-- The Whitney form `ι P⁺ ρ = (π + τ̃)/2` of the projection onto `Ω⁺`. -/
def projPlusW (x : M) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (1 / 2 : ℝ) • (projFibre WM x + WM.tauFibre g o x)

/-- The Whitney form `ι P⁻ ρ = (π − τ̃)/2` of the projection onto `Ω⁻`. -/
def projMinusW (x : M) : Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (1 / 2 : ℝ) • (projFibre WM x - WM.tauFibre g o x)

omit [CompactSpace M] [T2Space M] in
theorem projPlusW_sub_projMinusW (x : M) :
    projPlusW WM g o x - projMinusW WM g o x = WM.tauFibre g o x := by
  rw [projPlusW, projMinusW, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ (WM.tauFibre g o x),
    smul_smul]
  norm_num

/-- **The parametrix** `Q_t(x, y) = (Ψ(x)Φ(y) K_t(x, y) + ψ₂(x)φ₂(y) G̃_t(x, y)) ∘ Π_y`, with the
collar weights `Ψ = ψ(u)`, `Φ = φ(u)`, a collar kernel `K` (`cylKernel4` for `Ω⁺`, its `Ω⁻`
analogue for `Ω⁻`) and a `y`-side projection `Π` (e.g. `projPlusW`/`projMinusW`, the Whitney forms
of `ι P^± ρ`), applied to both pieces. -/
def param (Kc : ℝ → M → M → (Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n))
    (P : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n) (I : InteriorKernels M)
    (ψ φ : ℝ → ℝ) (ψ₂ φ₂ : M → ℝ) (t : ℝ) (x y : M) :
    Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n :=
  (neckWeight c ψ x * neckWeight c φ y) • (Kc t x y).comp (P y) +
    (ψ₂ x * φ₂ y) • (I.block WM t x y).comp (P y)

/-- The diagonal star trace `tr(⋆_x G²_t(x, x))` of the interior two-form kernel. -/
def starTr (I : InteriorKernels M) (t : ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
    ((metricHodgeStarTwoFormEndomorphism g o x).comp (I.G₂ t x x)).toLinearMap

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- **Pointwise supertrace of the parametrix**: for `y`-side projections with `Π⁺ − Π⁻ = τ̃`,
`tr Q⁺_t(x, x) − tr Q⁻_t(x, x) = ΨΦ (tr K⁺Π⁺ − tr K⁻Π⁻) + ψ₂φ₂ tr(⋆G²_t(x, x))`. -/
theorem trace_param_sub (Kp Km : ℝ → M → M → (Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n))
    (Pp Pm : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (hP : ∀ x, Pp x - Pm x = WM.tauFibre g o x)
    (I : InteriorKernels M) (ψ φ : ℝ → ℝ) (ψ₂ φ₂ : M → ℝ) (t : ℝ) (x : M) :
    LinearMap.trace ℝ _ (param WM c Kp Pp I ψ φ ψ₂ φ₂ t x x).toLinearMap -
      LinearMap.trace ℝ _ (param WM c Km Pm I ψ φ ψ₂ φ₂ t x x).toLinearMap =
      neckWeight c ψ x * neckWeight c φ x *
          (LinearMap.trace ℝ _ ((Kp t x x).comp (Pp x)).toLinearMap -
            LinearMap.trace ℝ _ ((Km t x x).comp (Pm x)).toLinearMap) +
        ψ₂ x * φ₂ x * starTr g o I t x := by
  have hstar := WM.trace_tauFibre_comp_blockTransfer g o (I.G₀ t) (I.G₁ t) (I.G₂ t) (I.G₃ t)
    (I.G₄ t) x
  have hG : LinearMap.trace ℝ _ ((I.block WM t x x).comp (Pp x)).toLinearMap -
      LinearMap.trace ℝ _ ((I.block WM t x x).comp (Pm x)).toLinearMap =
      LinearMap.trace ℝ _ ((WM.tauFibre g o x).comp (I.block WM t x x)).toLinearMap := by
    rw [← map_sub, ← ContinuousLinearMap.toLinearMap_sub, ← ContinuousLinearMap.comp_sub, hP x]
    exact LinearMap.trace_comp_comm' _ _
  simp only [param, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul]
  rw [starTr, ← hstar]
  change _ = _ + ψ₂ x * φ₂ x * LinearMap.trace ℝ _ ((WM.tauFibre g o x).comp (I.block WM t x x)).toLinearMap
  linear_combination (ψ₂ x * φ₂ x) * hG

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- **The interior limit**: `∫_K φ₂ tr(⋆G²_t(x, x)) → ∫_K L₁` as `t → 0⁺`, when `G²` is within
`C t` of the true two-form heat kernel on the diagonal, `φ₂ = 1` on `K` off the collar weight `Φ`
and `L₁ = 0` where `Φ ≠ 0`. -/
theorem tendsto_interior (I : InteriorKernels M) {K : Set M} (hK : IsClosed K) (φ : ℝ → ℝ)
    {φ₂ : M → ℝ} (hφ₂c : Continuous φ₂) (hpart : ∀ x ∈ K, neckWeight c φ x + φ₂ x = 1)
    (hL₁ : ∀ x ∈ K, neckWeight c φ x ≠ 0 → metricSignatureDensity4 g o x = 0)
    (hP1 : ContinuousOn (fun q : ℝ × M × M => WM.transfer 2 (I.G₂ q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (C : ℝ)
    (hC : ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x : M)
      (β : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g x).inner
        (@HSub.hSub (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) _
          (twoFormHeatKernel g o t ht.1 x x (WM.ρ 2 x β)) (I.G₂ t x x (WM.ρ 2 x β)))
        (@HSub.hSub (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
          (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) _
          (twoFormHeatKernel g o t ht.1 x x (WM.ρ 2 x β)) (I.G₂ t x x (WM.ρ 2 x β))) ≤
        (C * t * ‖β‖) ^ 2) :
    Tendsto (fun t => ∫ x in K, φ₂ x * starTr g o I t x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)
      (𝓝[>] 0) (𝓝 (∫ x in K, metricSignatureDensity4 g o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)) := by
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 4) g
  have hφi : Integrable φ₂ ((riemannianVolumeMeasure (I := 𝓡 4) (M := M) g).restrict K) :=
    hφ₂c.continuousOn.integrableOn_compact hK.isCompact
  have h := tendsto_integral_mul_starTrace_of_heatKernel_bound g o WM I.G₂ hP1 C hC
    ((riemannianVolumeMeasure (I := 𝓡 4) (M := M) g).restrict K) φ₂ hφi
  have e : ∫ x in K, φ₂ x * metricSignatureDensity4 g o x
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ x in K, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
    refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
    by_cases h0 : neckWeight c φ x = 0
    · have : φ₂ x = 1 := by linarith [hpart x hx]
      simp only [this, one_mul]
    · simp only [hL₁ x hx h0, mul_zero]
  rw [← e]
  exact h

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- **The A4 split.** For `0 < t`, with integrable diagonal traces of `Q^±` on `K`:
`∫_K tr Q⁺_t − ∫_K tr Q⁻_t = ∫_K φ₂ tr(⋆G²_t) + ∫_K Φ (tr K⁺_t − tr K⁻_t)`. -/
theorem integral_param_sub
    (Kp Km : ℝ → M → M → (Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n))
    (Pp Pm : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (hP : ∀ x, Pp x - Pm x = WM.tauFibre g o x)
    (I : InteriorKernels M) {K : Set M} (hK : IsClosed K) {ψ φ : ℝ → ℝ}
    (hψφ : ∀ u, ψ u * φ u = φ u) {ψ₂ φ₂ : M → ℝ} (hφ₂c : Continuous φ₂)
    (hψ₂ : ∀ x ∈ K, ψ₂ x * φ₂ x = φ₂ x)
    (hP1 : ContinuousOn (fun q : ℝ × M × M => WM.transfer 2 (I.G₂ q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t)
    (hip : IntegrableOn (fun x => LinearMap.trace ℝ _
      (param WM c Kp Pp I ψ φ ψ₂ φ₂ t x x).toLinearMap) K
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g))
    (him : IntegrableOn (fun x => LinearMap.trace ℝ _
      (param WM c Km Pm I ψ φ ψ₂ φ₂ t x x).toLinearMap) K
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)) :
    (∫ x in K, LinearMap.trace ℝ _ (param WM c Kp Pp I ψ φ ψ₂ φ₂ t x x).toLinearMap
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) -
      (∫ x in K, LinearMap.trace ℝ _ (param WM c Km Pm I ψ φ ψ₂ φ₂ t x x).toLinearMap
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) =
      (∫ x in K, φ₂ x * starTr g o I t x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) +
        ∫ x in K, neckWeight c φ x *
          (LinearMap.trace ℝ _ ((Kp t x x).comp (Pp x)).toLinearMap -
            LinearMap.trace ℝ _ ((Km t x x).comp (Pm x)).toLinearMap)
          ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 4) g
  have hstr : Continuous (starTr g o I t) := by
    refine continuous_starTrace_of_transfer g o WM (I.G₂ t) ?_
    have hmap : Continuous fun x : M => ((t, x, x) : ℝ × M × M) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_id)
    exact hP1.comp_continuous hmap (fun x => ⟨ht, mem_univ _⟩)
  have hii : IntegrableOn (fun x => φ₂ x * starTr g o I t x) K
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) :=
    (hφ₂c.mul hstr).continuousOn.integrableOn_compact hK.isCompact
  have hNW : ∀ x, neckWeight c ψ x * neckWeight c φ x = neckWeight c φ x := fun x => by
    unfold neckWeight
    split_ifs
    · exact hψφ _
    · simp
  have hpt : ∀ x ∈ K, LinearMap.trace ℝ _
        (param WM c Kp Pp I ψ φ ψ₂ φ₂ t x x).toLinearMap -
      LinearMap.trace ℝ _ (param WM c Km Pm I ψ φ ψ₂ φ₂ t x x).toLinearMap =
      φ₂ x * starTr g o I t x + neckWeight c φ x *
        (LinearMap.trace ℝ _ ((Kp t x x).comp (Pp x)).toLinearMap -
            LinearMap.trace ℝ _ ((Km t x x).comp (Pm x)).toLinearMap) :=
    fun x hx => by
      rw [trace_param_sub WM g o c Kp Km Pp Pm hP, hNW, hψ₂ x hx]
      ring
  have hic : IntegrableOn (fun x => neckWeight c φ x *
      (LinearMap.trace ℝ _ ((Kp t x x).comp (Pp x)).toLinearMap -
            LinearMap.trace ℝ _ ((Km t x x).comp (Pm x)).toLinearMap)) K
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) := by
    refine ((hip.sub him).sub hii).congr_fun (fun x hx => ?_) hK.measurableSet
    simp only [Pi.sub_apply]
    rw [hpt x hx]
    ring
  rw [← integral_sub hip him, ← integral_add hii hic]
  exact setIntegral_congr_fun hK.measurableSet hpt

/-- **The collar piece is the half-cylinder integral of the collar density.** For the transported
cylinder kernel `K⁺ = cylKernel4` and an `Ω⁻` collar kernel `K⁻` whose diagonal trace at `c(y, s)`
is `tr K^{ev,adj} + tr K^{odd,adj}` at `(−s, y)` (OSO's `Ω⁻` copy):
`∫_K Φ (tr K⁺_t − tr K⁻_t) = ∫_{(0,∞) × Y} φ(u) collarDensity_t(u, y)`. -/
theorem setIntegral_collar_trace
    (Km : ℝ → M → M → (Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n))
    (Pp Pm : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (hKp : ∀ t, ∀ p ∈ c.source,
      LinearMap.trace ℝ _ ((cylKernel4 WY WM h oY c c.symm t (c p) (c p)).comp (Pp (c p))).toLinearMap =
        LinearMap.trace ℝ _ (cylKernel4 WY WM h oY c c.symm t (c p) (c p)).toLinearMap)
    (hKm : ∀ t, ∀ p ∈ c.source, LinearMap.trace ℝ _ ((Km t (c p) (c p)).comp (Pm (c p))).toLinearMap =
      LinearMap.trace ℝ _ (apsCylinderKernelAdj WY h oY t (-p.2, p.1) (-p.2, p.1)).toLinearMap +
        LinearMap.trace ℝ _ (apsCylinderKernelOddAdj WY h oY t (-p.2, p.1) (-p.2, p.1)).toLinearMap)
    {K : Set M} {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w)
    (φ : ℝ → ℝ) (hφ : ∀ u, φ u ≠ 0 → |u| < ε) (t : ℝ) :
    ∫ x in K, neckWeight c φ x *
        (LinearMap.trace ℝ _ ((cylKernel4 WY WM h oY c c.symm t x x).comp (Pp x)).toLinearMap -
          LinearMap.trace ℝ _ ((Km t x x).comp (Pm x)).toLinearMap)
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ q, φ q.1 * CollarLimit.collarDensity WY h oY t q ∂halfCylinderMeasure (I := 𝓡 3) h := by
  refine setIntegral_collar_eq c g h hε hsrc hK hside hiso φ hφ _ _ fun p hp => ?_
  have hpS : p ∈ c.source := hsrc ⟨trivial, hp.2.1, hp.2.2.trans_lt hε⟩
  obtain ⟨hS, hc, hT, hσ, hσc, hcT, hσS, hcσ⟩ := neckHypotheses_of_partialDiffeomorph c
  have hσp : c.symm (c p) = p := hσc p hpS
  have hcyl := trace_cylKernel4 WY WM h oY c c.symm hS hc hT hσ hσc hcT
    (x := c p) (by rw [hσp]; exact hpS) (by rw [hσp]) t
  have hcp : cylPoint c.symm (c p) = (-p.2, p.1) := by simp only [cylPoint, hσp]
  rw [hcp] at hcyl
  rw [hKp t p hpS, hcyl, hKm t p hpS, CollarLimit.collarDensity, map_sub, map_sub,
    CollarLimit.trCLM_apply, CollarLimit.trCLM_apply, CollarLimit.trCLM_apply, CollarLimit.trCLM_apply]
  ring

end Param

end Neck

end A4Geom

end IndexTheory
