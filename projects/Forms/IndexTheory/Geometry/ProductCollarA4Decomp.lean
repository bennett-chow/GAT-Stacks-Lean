import IndexTheory.Geometry.CompactProductCollarAssembly
import IndexTheory.Geometry.ProductCollarA4Split
import IndexTheory.Analysis.SignaturePontryaginInvariance
import IndexTheory.Geometry.ProductNeckSignatureDensity

/-!
# `B08.A4Decomp` for the product-collar parametrix

The A4 split of `B08` for heat data whose parametrix is
`Q^± = Ψ(x)Φ(y) K^±_t(x, y) + ψ₂(x)φ₂(y) G̃_t(x, y) P̃^±_y` (`A4Geom.param`), with `K⁺ = cylKernel4`
and `K⁻` an `Ω⁻` collar kernel with the adjoint cylinder trace. The interior limit is `∫_K L₁`; for
the opposite orientation it is `−∫_K L₁`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace IndexTheory

namespace B08

open A4Geom Collar IndexTheory.Analysis DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Curvature SpectralEta

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

local instance instMeasM' : MeasurableSpace M := borel M
local instance instBorelM' : BorelSpace M := ⟨rfl⟩

/-- Changing the interior limit of an A4 split along an equality. -/
def A4Decomp.congrI {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} {Hs : HeatSide X μ} {I I' : ℝ}
    {W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y} {h : SmoothRiemannianMetric (𝓡 3) Y}
    {oY : ManifoldOrientation (𝓡 3) Y 3} (A : A4Decomp Hs I W h oY) (hI : I = I') :
    A4Decomp Hs I' W h oY :=
  hI ▸ A

/-- `∫_K L₁(g, −o) = −∫_K L₁(g, o)`. -/
theorem setIntegral_signatureDensity_opposite (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4) (K : Set M) :
    ∫ x in K, metricSignatureDensity4 g o.opposite x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      -∫ x in K, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x => metricSignatureDensity4_opposite g o x)

omit [CompactSpace M] [CompactSpace Y] in
/-- `L₁ = 0` wherever the collar weight `Φ = φ(u)` (support in `|u| < ε`) is nonzero. -/
theorem signatureDensity_eq_zero_of_neckWeight_ne_zero
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y)
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ}
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w)
    {φ : ℝ → ℝ} (hφε : ∀ u, φ u ≠ 0 → |u| < ε) {x : M} (hx : neckWeight c φ x ≠ 0) :
    metricSignatureDensity4 g o x = 0 := by
  by_cases hxt : x ∈ c.target
  · have hw : neckWeight c φ x = φ (-(c.symm x).2) := by simp [neckWeight, hxt]
    rw [hw] at hx
    have hb := hφε _ hx
    rw [abs_neg, abs_lt] at hb
    have hcx : c (c.symm x) = x := c.toPartialEquiv.right_inv hxt
    let V : TopologicalSpace.Opens (Y × ℝ) := ⟨univ ×ˢ Ioo (-ε) ε, isOpen_univ.prod isOpen_Ioo⟩
    have hmem : c.symm x ∈ (V : Set (Y × ℝ)) := ⟨trivial, hb⟩
    rw [← hcx]
    exact metricSignatureDensity4_neck_eq_zero c g o h V hsrc hiso hmem
  · exact absurd (by simp [neckWeight, hxt]) hx

/-- **`A4Decomp` for the product-collar parametrix.** Heat data `Hs` whose parametrix trace
difference is that of `Q^± = A4Geom.param` (collar kernels `cylKernel4` and an `Ω⁻` kernel `Km`
with the adjoint cylinder trace `hKm`; interior kernels `I` whose two-form block is within `C t` of
the heat kernel), on a domain `K` bounded by the isometric product neck `c`, with cutoffs
the `y`-side projections `Π^±` (with `Π⁺ − Π⁻ = τ̃`, e.g. `projPlusW`/`projMinusW`) on both
pieces, which leave the diagonal collar traces unchanged (`hKp`, and `hKm` for the `Ω⁻` kernel),
`Ψ = ψ(u) ≡ 1` on `supp Φ`, `Φ = φ(u)` (`|φ| ≤ 1`, `φ = 1` on `(0, δ]`, support in `|u| < ε`),
`ψ₂ ≡ 1` on `supp φ₂` and `Φ + φ₂ = 1` on `K`. (`L₁ = 0` on the collar comes from the neck
isometry, `signatureDensity_eq_zero_of_neckWeight_ne_zero`.) -/
def A4Decomp.ofProductCollar {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} (Hs : HeatSide X μ)
    (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {K : Set M} {ε : ℝ}
    (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w)
    (Km : ℝ → M → M → (Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n))
    (Pp Pm : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (hP : ∀ x, Pp x - Pm x = WM.tauFibre g o x)
    (hKp : ∀ t, ∀ p ∈ c.source,
      LinearMap.trace ℝ _ ((cylKernel4 WY WM h oY c c.symm t (c p) (c p)).comp (Pp (c p))).toLinearMap =
        LinearMap.trace ℝ _ (cylKernel4 WY WM h oY c c.symm t (c p) (c p)).toLinearMap)
    (hKm : ∀ t, ∀ p ∈ c.source, LinearMap.trace ℝ _ ((Km t (c p) (c p)).comp (Pm (c p))).toLinearMap =
      LinearMap.trace ℝ _ (apsCylinderKernelAdj WY h oY t (-p.2, p.1) (-p.2, p.1)).toLinearMap +
        LinearMap.trace ℝ _ (apsCylinderKernelOddAdj WY h oY t (-p.2, p.1) (-p.2, p.1)).toLinearMap)
    (I : InteriorKernels M)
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
        (C * t * ‖β‖) ^ 2)
    {ψ φ : ℝ → ℝ} (hψφ : ∀ u, ψ u * φ u = φ u) (hφc : Continuous φ) (hφ1 : ∀ u, |φ u| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hφδ : ∀ u, 0 < u → u ≤ δ → φ u = 1) (hφε : ∀ u, φ u ≠ 0 → |u| < ε)
    {ψ₂ φ₂ : M → ℝ} (hφ₂c : Continuous φ₂) (hψ₂ : ∀ x ∈ K, ψ₂ x * φ₂ x = φ₂ x)
    (hpart : ∀ x ∈ K, neckWeight c φ x + φ₂ x = 1)
    (hip : ∀ t ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun x => LinearMap.trace ℝ _
      (param WM c (cylKernel4 WY WM h oY c c.symm) Pp I ψ φ ψ₂ φ₂ t x x).toLinearMap)
      K (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g))
    (him : ∀ t ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun x => LinearMap.trace ℝ _
      (param WM c Km Pm I ψ φ ψ₂ φ₂ t x x).toLinearMap) K
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g))
    (hHs : ∀ t ∈ Ioo (0 : ℝ) 1, Hs.parametrixTraceDiff t =
      (∫ x in K, LinearMap.trace ℝ _ (param WM c (cylKernel4 WY WM h oY c c.symm) Pp
          I ψ φ ψ₂ φ₂ t x x).toLinearMap ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) -
        ∫ x in K, LinearMap.trace ℝ _ (param WM c Km Pm I ψ φ ψ₂ φ₂ t x x).toLinearMap
          ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) :
    A4Decomp Hs (∫ x in K, metricSignatureDensity4 g o x
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) WY h oY where
  t₀ := 1
  ht₀ := one_pos
  Iint t := ∫ x in K, φ₂ x * starTr g o I t x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
  Icoll t := ∫ x in K, neckWeight c φ x *
    (LinearMap.trace ℝ _ ((cylKernel4 WY WM h oY c c.symm t x x).comp (Pp x)).toLinearMap -
      LinearMap.trace ℝ _ ((Km t x x).comp (Pm x)).toLinearMap)
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
  w := φ
  δ := δ
  hδ := hδ
  hwm := hφc.measurable
  hw1 := hφ1
  hwδ := hφδ
  split t ht := by
    rw [hHs t ht]
    exact integral_param_sub WM g o c _ Km Pp Pm hP I hK hψφ hφ₂c hψ₂ hP1 ht.1 (hip t ht) (him t ht)
  interior := tendsto_interior WM g o c I hK φ hφ₂c hpart
    (fun _ _ hx => signatureDensity_eq_zero_of_neckWeight_ne_zero g o h c hsrc hiso hφε hx) hP1 C hC
  collar t _ := setIntegral_collar_trace WY WM g h oY c Km Pp Pm hKp hKm hε hsrc hK hside hiso φ hφε t

end B08

end IndexTheory
