import IndexTheory.Geometry.CompactProductCollarAssembly

/-!
# The compact product-collar APS signature theorem as a statement

`B08.ProductNeckAPS` is the conclusion of `B08.boundarySignature_productNeck`, quantified over the
same product-neck data: a compact four-manifold `M`, a closed domain `K ⊆ M` bounded by a two-sided
neck `c : Y × (−ε, ε) → M` that is an isometry from `h + dt²` and carries the time-first orientation
of `Y × ℝ` to `o`, and a smooth boundary atlas `C` of `K`:
`boundarySignature K = ∫_K L₁(g) − η_ev(Y)`.
Consumers (e.g. the ALE signature formula E06) take it as one hypothesis; B08 proves it once its
named interfaces are discharged.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace IndexTheory

namespace B08

open DeRham IndexTheory.Topology

/-- **The compact product-collar APS signature theorem** (statement). -/
def ProductNeckAPS : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {K : Set M}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (_hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (_hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (_hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (C : DifferentialGeometry.Topology.SmoothBoundaryAtlas (𝓡 4) 4 K)
    (_hC : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0)))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (_hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans _hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
    (_hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w),
    let _ : MeasurableSpace M := borel M
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    (boundarySignature (C.orientation o) : ℝ) =
      (∫ x in K, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) -
        etaEvenReal h oY

section Interfaces

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {K : Set M}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

attribute [local instance] DeRham.interiorOpens_sigmaCompactSig

local instance instMeasMI : MeasurableSpace M := borel M

/-- **The named B08 interfaces for one product-neck domain**: heat data, intertwiners and A4 splits
for `o` and `−o` (OSO + ZET), and Weyl's lemma plus the heat-index link for the isometric
elongation (QSP, LDU). -/
structure Interfaces (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) (ε : ℝ)
    (hK : IsClosed K) (C : DifferentialGeometry.Topology.SmoothBoundaryAtlas (𝓡 4) 4 K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3) where
  W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y
  X : Type
  [tX : TopologicalSpace X]
  [cX : CompactSpace X]
  [mX : TopologicalSpace.MetrizableSpace X]
  [sX : SecondCountableTopology X]
  [msX : MeasurableSpace X]
  [bX : BorelSpace X]
  μ : Measure X
  [fμ : IsFiniteMeasure μ]
  Hs : HeatSide X μ
  Hs' : HeatSide X μ
  τ : ℝ
  hτ : τ ∈ Ioo 0 (Hs.T / 2)
  hτT : τ ∈ Ioo 0 Hs.T
  hτ' : τ ∈ Ioo 0 (Hs'.T / 2)
  hτT' : τ ∈ Ioo 0 Hs'.T
  hint : Hs.Intertwined hτT
  hint' : Hs'.Intertwined hτT'
  A : A4Decomp Hs
    (∫ x in K, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) W h oY
  A' : A4Decomp Hs'
    (-∫ x in K, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) W h
      oY.opposite
  hIn :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∀ (ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
      (E : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ
        (interiorOrientation (C.orientation o)) h oY),
      (∀ p, (E.toFun p).val.val = c (p.1, neckReparam ε p.2)) →
      (∀ x, x ∉ E.toFun '' {p | ε / 8 ≤ p.2} → ∀ v w, ĝ.inner x v w =
          g.inner x.val.val
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
              (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w)) →
      WeakHarmonicTwoFormsSmooth ĝ (interiorOrientation (C.orientation o)) ∧
      WeakHarmonicTwoFormsSmooth ĝ (interiorOrientation (C.orientation o).opposite) ∧
      (Hs.indHeatAt hτT : ℤ) = E.apsIndexEnd ∧
      (Hs'.indHeatAt hτT' : ℤ) =
        (E.reverse (interiorOrientation (C.orientation o).opposite) (fun _ => rfl)).apsIndexEnd

end Interfaces

/-- **B08 proves `ProductNeckAPS` once its interfaces are supplied for every valid product-neck
domain.** The supplier receives the same geometric hypotheses as the signature theorem. -/
theorem productNeckAPS_of_interfaces
    (H : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {K : Set M}
      {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
      [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
      (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
      (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
      (_ : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
      (_ : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
      (C : DifferentialGeometry.Topology.SmoothBoundaryAtlas (𝓡 4) 4 K)
      (_ : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0)))
      (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
      (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
      (_ : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
        ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
          (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
            (by simp)).toLinearEquiv
          ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
      (_ : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)),
        ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
        g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
          (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w),
      Interfaces c ε hK C g o h oY) :
    ProductNeckAPS := by
  intro M _ _ _ _ _ K Y _ _ _ _ _ c ε hε hsrc hK hside hfr C hC g o h oY hor hiso
  let I := H c hε hsrc hK hside hfr C hC g o h oY hor hiso
  let _ := I.tX
  let _ := I.cX
  let _ := I.mX
  let _ := I.sX
  let _ := I.msX
  let _ := I.bX
  let _ := I.fμ
  exact boundarySignature_productNeck c hε hsrc hK hside hfr C hC g o h oY hor hiso I.W I.Hs I.Hs'
    I.hτ I.hτT I.hτ' I.hτT' I.hint I.hint' I.A I.A' I.hIn

end B08

end IndexTheory
