import IndexTheory.Analysis.LeviMcKeanSingerKernel
import IndexTheory.Geometry.CollarDiagonalLimit
import IndexTheory.Geometry.EtaEvenReal
import IndexTheory.Hodge.CylindricalEndSignatureAPS
import IndexTheory.Geometry.ProductNeckIsometricEnd

/-!
# The compact product-collar signature theorem (B08): assembly skeleton

`boundarySignature o = I − η_ev(∂K)` with `I = ∫_K L₁(g)`, proved from the gated pieces (McKean–Singer along
dyadic times, `LeviMSKer.indHeat_eq_limit`, the collar limit `CollarDiagonalLimit`, `EtaEvenReal`, LDU's
`boundarySig_eq_of_apsIndex`). Every input that is not proved yet is one named interface, one per owner:

* `HeatSide` (OSO; R1 = `LeviHeat.CoreHyp`): the Levi heat data of one orientation;
* `HeatSide.Intertwined` (S6: OSO's (I2)/(I3) + ZET): the eigenspace intertwiners at the dyadic times;
* `A4Decomp` (OSO): the small-time split of the parametrix trace difference into an interior piece
  (limit `±I`, from `ParametrixDiagonalStarTraceIntegral`) and a collar piece equal to the half-cylinder
  integral of `CollarLimit.collarDensity` (Ω⁻ collar trace + change of variables);
* the heat-index link `HeatSide.indHeatAt = apsIndexEnd` (LDU, K-series);
* `WeakHarmonicTwoFormsSmooth` for both orientations (QSP, ELLREG).
-/

noncomputable section

open Set Filter Topology MeasureTheory
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped BoundedContinuousFunction InnerProductSpace Manifold ContDiff

namespace IndexTheory

namespace B08

open FibreTransport LeviL2 LeviMcKeanSinger

section HeatSideDef

variable (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ]

/-- **The Levi heat data of one orientation** (OSO): fibres `V₁ = Ω⁺`, `V₂ = Ω⁻` with fibre
pairings, parametrices with their errors and `D²`-kernels, cores, `ParametrixHyp` and `CoreHyp` (R1/R2).

No `L²` density of the cores is needed, and the heat operators need not be injective
(`LeviMSKer.indHeat_eq_limit`). So the fibre may be the Whitney fibre with the augmented pairing
`P_x(u, v) = Σ ⟪ρ_x u, ρ_x v⟫_g + ⟪u − π_x u, v − π_x v⟫`, `π_x = ι_x ρ_x`, although every kernel
vanishes on `ker π_x`.

Requirement on the cores (the field `hsep` of `CoreHyp`, v3): with `N_x = 1 − π_x`, which
annihilates `Q` and `R` on the left (all kernels take values in `im ι_x`), the core tests separate
the continuous `im π`-valued `v`: `∫ P_x(v(x), h(x)) = 0` for all `(h, ·) ∈ S` forces `v = 0`. The
core consists of `im ι`-valued tests only; pairs `(v, 0)` with `v` in `ker π` are not weak heat
tests and are not needed. -/
structure HeatSide where
  V₁ : Type
  V₂ : Type
  [nV₁ : NormedAddCommGroup V₁]
  [sV₁ : NormedSpace ℝ V₁]
  [fV₁ : FiniteDimensional ℝ V₁]
  [nV₂ : NormedAddCommGroup V₂]
  [sV₂ : NormedSpace ℝ V₂]
  [fV₂ : FiniteDimensional ℝ V₂]
  P₁ : X → V₁ →L[ℝ] V₁ →L[ℝ] ℝ
  P₂ : X → V₂ →L[ℝ] V₂ →L[ℝ] ℝ
  Q₁ : ℝ → X → X → (V₁ →L[ℝ] V₁)
  R₁ : ℝ → X → X → (V₁ →L[ℝ] V₁)
  QL₁ : ℝ → X → X → (V₁ →L[ℝ] V₁)
  R'₁ : ℝ → X → X → (V₁ →L[ℝ] V₁)
  RL₁ : ℝ → X → X → (V₁ →L[ℝ] V₁)
  Q₂ : ℝ → X → X → (V₂ →L[ℝ] V₂)
  R₂ : ℝ → X → X → (V₂ →L[ℝ] V₂)
  QL₂ : ℝ → X → X → (V₂ →L[ℝ] V₂)
  R'₂ : ℝ → X → X → (V₂ →L[ℝ] V₂)
  RL₂ : ℝ → X → X → (V₂ →L[ℝ] V₂)
  S₁ : Set ((X →ᵇ V₁) × (X →ᵇ V₁))
  S₂ : Set ((X →ᵇ V₂) × (X →ᵇ V₂))
  T : ℝ
  A₁ : ℝ
  a₁ : ℝ
  β₁ : ℝ
  A'₁ : ℝ
  A₂ : ℝ
  a₂ : ℝ
  β₂ : ℝ
  A'₂ : ℝ
  hP₁ : PosPairing P₁
  hP₂ : PosPairing P₂
  H₁ : Volterra.ParametrixHyp μ Q₁ R₁ T A₁ a₁ β₁
  H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T A₂ a₂ β₂
  D₁ : LeviHeat.CoreHyp μ H₁ P₁ QL₁ R'₁ RL₁ S₁ A'₁
  D₂ : LeviHeat.CoreHyp μ H₂ P₂ QL₂ R'₂ RL₂ S₂ A'₂

attribute [instance] HeatSide.nV₁ HeatSide.sV₁ HeatSide.fV₁ HeatSide.nV₂ HeatSide.sV₂ HeatSide.fV₂

end HeatSideDef

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ]

namespace HeatSide

variable (Hs : HeatSide X μ)

/-- The heat index `dim {P⁺_τ f = f} − dim {P⁻_τ f = f}` at a time `0 < τ < T`. -/
def indHeatAt {τ : ℝ} (hτ : τ ∈ Ioo 0 Hs.T) : ℤ :=
  indHeat (heatOp μ Hs.hP₁ Hs.H₁ hτ) (heatOp μ Hs.hP₂ Hs.H₂ hτ)

/-- **S6 interface**: intertwiners between the eigenspaces of `P⁺` and `P⁻` at the times `τ/2ⁿ`. -/
def Intertwined {τ : ℝ} (hτ : τ ∈ Ioo 0 Hs.T) : Prop :=
  ∀ n : ℕ, Intertwiners (heatOp μ Hs.hP₁ Hs.H₁ (pow_mem hτ n))
    (heatOp μ Hs.hP₂ Hs.H₂ (pow_mem hτ n))

/-- The parametrix diagonal trace difference `∫ tr Q⁺_t(x, x) − ∫ tr Q⁻_t(x, x)`. -/
def parametrixTraceDiff (t : ℝ) : ℝ :=
  (∫ x, LinearMap.trace ℝ Hs.V₁ (Hs.Q₁ t x x).toLinearMap ∂μ) -
    ∫ x, LinearMap.trace ℝ Hs.V₂ (Hs.Q₂ t x x).toLinearMap ∂μ

/-- **The heat index is the small-time limit of the parametrix trace difference.** -/
theorem indHeatAt_eq {τ : ℝ} (hτ : τ ∈ Ioo 0 (Hs.T / 2)) (hτT : τ ∈ Ioo 0 Hs.T)
    (hint : Hs.Intertwined hτT) {L : ℝ}
    (hlim : Tendsto Hs.parametrixTraceDiff (𝓝[>] 0) (𝓝 L)) :
    (Hs.indHeatAt hτT : ℝ) = L :=
  LeviMSKer.indHeat_eq_limit μ Hs.hP₁ Hs.hP₂ Hs.H₁ Hs.D₁ Hs.H₂ Hs.D₂ hτ hτ hτT hτT hint hlim

end HeatSide

section A4

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

local instance instMeasY : MeasurableSpace Y := borel Y
local instance instBorelY : BorelSpace Y := ⟨rfl⟩

/-- **A4 interface** (OSO): the small-time split of the parametrix trace difference into an interior
piece with limit `I` and a collar piece equal to the half-cylinder integral of the collar supertrace
density (with a cutoff `w = 1` near the boundary). -/
structure A4Decomp (Hs : HeatSide X μ) (I : ℝ) (W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3) where
  t₀ : ℝ
  ht₀ : 0 < t₀
  Iint : ℝ → ℝ
  Icoll : ℝ → ℝ
  w : ℝ → ℝ
  δ : ℝ
  hδ : 0 < δ
  hwm : Measurable w
  hw1 : ∀ u, |w u| ≤ 1
  hwδ : ∀ u, 0 < u → u ≤ δ → w u = 1
  split : ∀ t ∈ Ioo 0 t₀, Hs.parametrixTraceDiff t = Iint t + Icoll t
  interior : Tendsto Iint (𝓝[>] 0) (𝓝 I)
  collar : ∀ t ∈ Ioo 0 t₀,
    Icoll t = ∫ p, w p.1 * CollarLimit.collarDensity W h oY t p ∂halfCylinderMeasure h

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
/-- **The small-time limit from the A4 split**: `I − 2 η̄_ev(Y)`. -/
theorem A4Decomp.tendsto {Hs : HeatSide X μ} {I : ℝ} {W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y}
    {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
    (A : A4Decomp Hs I W h oY) :
    Tendsto Hs.parametrixTraceDiff (𝓝[>] 0) (𝓝 (I - 2 * reducedEtaEvenReal h oY)) := by
  have hc := CollarLimit.tendsto_integral_collarDensity W h oY A.hwm A.hw1 A.hδ A.hwδ
  have hre := (Complex.continuous_re.tendsto _).comp hc
  have hre' : Complex.re (-2 * reducedEtaEven h oY) = -2 * reducedEtaEvenReal h oY := by
    rw [← reducedEtaEvenReal_coe]
    norm_num
  rw [hre'] at hre
  have hcoll : Tendsto A.Icoll (𝓝[>] 0) (𝓝 (-2 * reducedEtaEvenReal h oY)) := by
    refine hre.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT A.ht₀] with t ht
    simp only [Function.comp_apply, Complex.ofReal_re]
    exact (A.collar t ht).symm
  have hsum := A.interior.add hcoll
  rw [show I + -2 * reducedEtaEvenReal h oY = I - 2 * reducedEtaEvenReal h oY by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT A.ht₀] with t ht
  exact (A.split t ht).symm

/-- `I − 2 η̄_ev = I − h − η`. -/
theorem two_reduced (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (I : ℝ) :
    I - 2 * reducedEtaEvenReal h oY = I - kernelDimEven h oY - etaEvenReal h oY := by
  rw [reducedEtaEvenReal_eq]
  ring

theorem etaEvenReal_opposite (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) :
    etaEvenReal h oY.opposite = -etaEvenReal h oY := by
  have e : ((etaEvenReal h oY.opposite : ℝ) : ℂ) = ((-etaEvenReal h oY : ℝ) : ℂ) := by
    rw [etaEvenReal_coe, etaEven_opposite, Complex.ofReal_neg, etaEvenReal_coe]
  exact_mod_cast e

/-- For the opposite boundary orientation: `−I − 2 η̄_ev(−o_Y) = −I − h + η`. -/
theorem two_reduced_opposite (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (I : ℝ) :
    -I - 2 * reducedEtaEvenReal h oY.opposite = -I - kernelDimEven h oY + etaEvenReal h oY := by
  rw [reducedEtaEvenReal_eq, etaEvenReal_opposite, kernelDimEven_opposite]
  ring

end A4

section Assembly

open DeRham IndexTheory.Topology

attribute [local instance] interiorOpensChartedSpace DeRham.interiorOpens_isManifoldSig
  DeRham.interiorOpens_sigmaCompactSig

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K))}
  {o : ManifoldOrientation (𝓡∂ 4) K 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **The compact product-collar signature theorem (B08), from the named interfaces.**
For a cylindrical end `C` on `(int K, ĝ)` over `(Y, h, o_Y)` (LDU's isometric elongation), heat data
`Hs`/`Hs'` for the orientations `o`/`−o` with their intertwiners (S6) and A4 splits (interior limits
`I`/`−I`, collar pieces over `o_Y`/`−o_Y`), the heat-index links `ind_heat = apsIndexEnd` (LDU) and
Weyl's lemma for both orientations (QSP):
`boundarySignature o = I − η_ev(Y)`. With `I = ∫_K L₁(g)` this is B08. -/
theorem boundarySignature_eq
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ (interiorOrientation o) h oY)
    (W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (I : ℝ)
    -- QSP: ELLREG
    (hreg : WeakHarmonicTwoFormsSmooth ĝ (interiorOrientation o))
    (hreg' : WeakHarmonicTwoFormsSmooth ĝ (interiorOrientation o.opposite))
    -- OSO: heat data for `o` and `−o`
    {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (Hs Hs' : HeatSide X μ) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (Hs.T / 2)) (hτT : τ ∈ Ioo 0 Hs.T)
    (hτ' : τ ∈ Ioo 0 (Hs'.T / 2)) (hτT' : τ ∈ Ioo 0 Hs'.T)
    -- S6 (OSO (I2)/(I3) + ZET)
    (hint : Hs.Intertwined hτT) (hint' : Hs'.Intertwined hτT')
    -- OSO: A4
    (A : A4Decomp Hs I W h oY) (A' : A4Decomp Hs' (-I) W h oY.opposite)
    -- LDU: the heat-index link
    (link : (Hs.indHeatAt hτT : ℤ) = C.apsIndexEnd)
    (link' : (Hs'.indHeatAt hτT' : ℤ) =
      (C.reverse (interiorOrientation o.opposite) (fun _ => rfl)).apsIndexEnd) :
    (boundarySignature o : ℝ) = I - etaEvenReal h oY := by
  have hA : (C.apsIndexEnd : ℝ) = I - kernelDimEven h oY - etaEvenReal h oY := by
    rw [← link, Hs.indHeatAt_eq hτ hτT hint A.tendsto, two_reduced]
  have hA' : ((C.reverse (interiorOrientation o.opposite) (fun _ => rfl)).apsIndexEnd : ℝ) =
      -I - kernelDimEven h oY + etaEvenReal h oY := by
    rw [← link', Hs'.indHeatAt_eq hτ' hτT' hint' A'.tendsto, two_reduced_opposite]
  exact (C.boundarySig_eq_of_apsIndex hreg hreg' I (etaEvenReal h oY) hA hA').1

end Assembly

section ProductNeck

open DeRham IndexTheory.Topology

attribute [local instance] DeRham.interiorOpens_sigmaCompactSig

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {K : Set M}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

local instance instMeasM : MeasurableSpace M := borel M
local instance instBorelM : BorelSpace M := ⟨rfl⟩

/-- **B08, compact product-collar signature theorem** (product-neck form). `K ⊆ M` is bounded by a
two-sided neck `c : Y × (−ε, ε) → M` that is an isometry from `h + dt²` and carries the time-first
(outward-first) orientation of `Y × ℝ` to `o`. Given the named interfaces (heat data, intertwiners and
A4 splits for `o` and `−o`; Weyl's lemma and the heat-index link for the isometric elongation),
`boundarySignature K = ∫_K L₁(g) − η_ev(∂K)`. -/
theorem boundarySignature_productNeck
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source) (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
    (C : DifferentialGeometry.Topology.SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hC : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z, 0)))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)))
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c p w) = (Collar.productMetric h).inner p v w)
    (W : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (Hs Hs' : HeatSide X μ) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (Hs.T / 2)) (hτT : τ ∈ Ioo 0 Hs.T)
    (hτ' : τ ∈ Ioo 0 (Hs'.T / 2)) (hτT' : τ ∈ Ioo 0 Hs'.T)
    (hint : Hs.Intertwined hτT) (hint' : Hs'.Intertwined hτT')
    (A : A4Decomp Hs (∫ x in K, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)
      W h oY)
    (A' : A4Decomp Hs' (-∫ x in K, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)
      W h oY.opposite) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    -- QSP (ELLREG) and LDU (heat-index link), for the isometric elongation of `K`
    (∀ (ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)))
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
        (E.reverse (interiorOrientation (C.orientation o).opposite) (fun _ => rfl)).apsIndexEnd) →
    (boundarySignature (C.orientation o) : ℝ) =
      (∫ x in K, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) -
        etaEvenReal h oY := by
  intro _ _ _ _ _ hIn
  obtain ⟨ĝ, E, hE1, hE2⟩ := exists_cylindricalEnd_interior_iso c hε hsrc hK hside hfr C hC g o h oY
    hor hiso
  obtain ⟨hreg, hreg', link, link'⟩ := hIn ĝ E hE1 hE2
  exact boundarySignature_eq E W _ hreg hreg' Hs Hs' hτ hτT hτ' hτT' hint hint' A A' link link'

end ProductNeck

end B08

end IndexTheory
