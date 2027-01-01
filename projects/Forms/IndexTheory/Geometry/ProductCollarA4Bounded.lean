import IndexTheory.Geometry.ProductCollarA4Decomp

/-! # Product-collar trace decomposition on its actual time and spatial domains

The parametrix need only agree with the geometric heat kernels on a positive
initial time interval. Projection trace identities are used only on the
support of the collar weight inside the physical half-neck.
-/
noncomputable section
open Set Filter Topology MeasureTheory
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory
open A4Geom Collar IndexTheory.Analysis DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Curvature SpectralEta
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

private local instance boundedFinAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite

private local instance boundedFinEven (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.EvenFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)))

private local instance boundedFinOdd (n : ℕ) : FiniteDimensional ℝ (Whitney.Data.OddFibre n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)))

private theorem setIntegral_collar_eq_on_support (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
    (g : SmoothRiemannianMetric (𝓡 4) M) (h : SmoothRiemannianMetric (𝓡 3) Y) {K : Set M}
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w)
    (φ : ℝ → ℝ) (hφ : ∀ u, φ u ≠ 0 → |u| < ε) (F : M → ℝ) (D : ℝ × Y → ℝ)
    (hF : ∀ p ∈ (univ ×ˢ Ioc (-ε) 0 : Set (Y × ℝ)), φ (-p.2) ≠ 0 → F (c p) = D (-p.2, p.1)) :
    ∫ x in K, neckWeight c φ x * F x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ q, φ q.1 * D q ∂halfCylinderMeasure (I := 𝓡 3) h := by
  classical
  let F' : M → ℝ := fun x => if neckWeight c φ x = 0 then D (cylPoint c.symm x) else F x
  have heq : ∀ x, neckWeight c φ x * F x = neckWeight c φ x * F' x := by
    intro x
    by_cases hx : neckWeight c φ x = 0
    · simp only [hx, zero_mul]
    · simp only [F', hx, ↓reduceIte]
  have hF' : ∀ p ∈ (univ ×ˢ Ioc (-ε) 0 : Set (Y × ℝ)), F' (c p) = D (-p.2, p.1) := by
    intro p hp
    have hpS : p ∈ c.source := hsrc ⟨trivial, hp.2.1, hp.2.2.trans_lt hε⟩
    have hσp : c.symm (c p) = p := c.toPartialEquiv.left_inv hpS
    by_cases h0 : φ (-p.2) = 0
    · simp only [F', neckWeight_apply_of_mem c φ hpS, h0, ↓reduceIte, cylPoint, hσp]
    · simp only [F', neckWeight_apply_of_mem c φ hpS, h0, ↓reduceIte]
      exact hF p hp h0
  calc
    _ = ∫ x in K, neckWeight c φ x * F' x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g :=
      integral_congr_ae (Eventually.of_forall heq)
    _ = _ := setIntegral_collar_eq c g h hε hsrc hK hside hiso φ hφ F' D hF'

private theorem setIntegral_collar_trace_on_support
    (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
    (g : SmoothRiemannianMetric (𝓡 4) M) (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
    {ε : ℝ} (φ : ℝ → ℝ) (t : ℝ)
    (Km : ℝ → M → M → (Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n))
    (Pp Pm : M → Whitney.FormFibre4 WM.n →L[ℝ] Whitney.FormFibre4 WM.n)
    (hKp : ∀ p ∈ (univ ×ˢ Ioc (-ε) 0 : Set (Y × ℝ)), φ (-p.2) ≠ 0 →
      LinearMap.trace ℝ _ ((cylKernel4 WY WM h oY c c.symm t (c p) (c p)).comp (Pp (c p))).toLinearMap =
        LinearMap.trace ℝ _ (cylKernel4 WY WM h oY c c.symm t (c p) (c p)).toLinearMap)
    (hKm : ∀ p ∈ (univ ×ˢ Ioc (-ε) 0 : Set (Y × ℝ)), φ (-p.2) ≠ 0 → LinearMap.trace ℝ _ ((Km t (c p) (c p)).comp (Pm (c p))).toLinearMap =
      LinearMap.trace ℝ _ (apsCylinderKernelAdj WY h oY t (-p.2, p.1) (-p.2, p.1)).toLinearMap +
        LinearMap.trace ℝ _ (apsCylinderKernelOddAdj WY h oY t (-p.2, p.1) (-p.2, p.1)).toLinearMap)
    {K : Set M} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w)
    (hφ : ∀ u, φ u ≠ 0 → |u| < ε) :
    ∫ x in K, neckWeight c φ x *
        (LinearMap.trace ℝ _ ((cylKernel4 WY WM h oY c c.symm t x x).comp (Pp x)).toLinearMap -
          LinearMap.trace ℝ _ ((Km t x x).comp (Pm x)).toLinearMap)
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      ∫ q, φ q.1 * CollarLimit.collarDensity WY h oY t q ∂halfCylinderMeasure (I := 𝓡 3) h := by
  refine setIntegral_collar_eq_on_support c g h hε hsrc hK hside hiso φ hφ _ _ fun p hp hφp => ?_
  have hpS : p ∈ c.source := hsrc ⟨trivial, hp.2.1, hp.2.2.trans_lt hε⟩
  obtain ⟨hS, hc, hT, hσ, hσc, hcT, hσS, hcσ⟩ := neckHypotheses_of_partialDiffeomorph c
  have hσp : c.symm (c p) = p := hσc p hpS
  have hcyl := trace_cylKernel4 WY WM h oY c c.symm hS hc hT hσ hσc hcT
    (x := c p) (by rw [hσp]; exact hpS) (by rw [hσp]) t
  have hcp : cylPoint c.symm (c p) = (-p.2, p.1) := by simp only [cylPoint, hσp]
  rw [hcp] at hcyl
  rw [hKp p hp hφp, hcyl, hKm p hp hφp, CollarLimit.collarDensity, map_sub, map_sub,
    CollarLimit.trCLM_apply, CollarLimit.trCLM_apply, CollarLimit.trCLM_apply, CollarLimit.trCLM_apply]
  ring

namespace B08

/-- The product-collar local index decomposition needs kernel identification only
on one positive initial interval and projection trace laws only where the collar
weight is nonzero. This permits a common constant continuation after that interval. -/
def A4Decomp.ofProductCollarOnInterval {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} (Hs : HeatSide X μ) {T : ℝ} (hT : 0 < T)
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
    {ψ φ : ℝ → ℝ}
    (hKp : ∀ t ∈ Ioo 0 T, ∀ p ∈ (univ ×ˢ Ioc (-ε) 0 : Set (Y × ℝ)), φ (-p.2) ≠ 0 →
      LinearMap.trace ℝ _ ((cylKernel4 WY WM h oY c c.symm t (c p) (c p)).comp (Pp (c p))).toLinearMap =
        LinearMap.trace ℝ _ (cylKernel4 WY WM h oY c c.symm t (c p) (c p)).toLinearMap)
    (hKm : ∀ t ∈ Ioo 0 T, ∀ p ∈ (univ ×ˢ Ioc (-ε) 0 : Set (Y × ℝ)), φ (-p.2) ≠ 0 → LinearMap.trace ℝ _ ((Km t (c p) (c p)).comp (Pm (c p))).toLinearMap =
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
    (hψφ : ∀ u, ψ u * φ u = φ u) (hφc : Continuous φ) (hφ1 : ∀ u, |φ u| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hφδ : ∀ u, 0 < u → u ≤ δ → φ u = 1) (hφε : ∀ u, φ u ≠ 0 → |u| < ε)
    {ψ₂ φ₂ : M → ℝ} (hφ₂c : Continuous φ₂) (hψ₂ : ∀ x ∈ K, ψ₂ x * φ₂ x = φ₂ x)
    (hpart : ∀ x ∈ K, neckWeight c φ x + φ₂ x = 1)
    (hip : ∀ t ∈ Ioo (0 : ℝ) T, IntegrableOn (fun x => LinearMap.trace ℝ _
      (param WM c (cylKernel4 WY WM h oY c c.symm) Pp I ψ φ ψ₂ φ₂ t x x).toLinearMap)
      K (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g))
    (him : ∀ t ∈ Ioo (0 : ℝ) T, IntegrableOn (fun x => LinearMap.trace ℝ _
      (param WM c Km Pm I ψ φ ψ₂ φ₂ t x x).toLinearMap) K
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g))
    (hHs : ∀ t ∈ Ioo (0 : ℝ) T, Hs.parametrixTraceDiff t =
      (∫ x in K, LinearMap.trace ℝ _ (param WM c (cylKernel4 WY WM h oY c c.symm) Pp
          I ψ φ ψ₂ φ₂ t x x).toLinearMap ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) -
        ∫ x in K, LinearMap.trace ℝ _ (param WM c Km Pm I ψ φ ψ₂ φ₂ t x x).toLinearMap
          ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) :
    A4Decomp Hs (∫ x in K, metricSignatureDensity4 g o x
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) WY h oY where
  t₀ := T
  ht₀ := hT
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
  collar t ht := setIntegral_collar_trace_on_support WY WM g h oY c φ t Km Pp Pm
    (hKp t ht) (hKm t ht) hε hsrc hK hside hiso hφε

end B08
end IndexTheory
