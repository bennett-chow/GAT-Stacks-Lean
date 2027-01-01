module

public import GenericTypeI.Section06.CollarAndGauge

/-!
# Section 6: hypothesis-decoupled closures

This file is the `Section06Close` deliverable of packet
`w16-p11-sec06-collar-slice`.  It builds on
`GenericTypeI.Section06.CollarAndGauge`, which already contains the
unconditional algebraic cores and the five conditional reductions of
`paper/generic-type-i.tex`, lines 2131--2566.

The purpose of this file is to expose the analytic inputs of the five
Section 6 results as *small, named* `Prop`s, one for each step of the
manuscript's proof, and to assemble the five `...Statement`s from them.
The analytic inputs are never `axiom`s and never `sorry`s: they are
explicit hypotheses of the `..._of` theorems below.  The file also proves
the parts of the assembly that are pure logic, order or support, and
records the remaining encoding defects in `the project notes`.

The five targets are

* `LemKarcherSmoothingStatement` (manuscript lines 2131--2181),
* `PropOutwardDriftStatement` (lines 2182--2276),
* `LemLevelCollarMetricStatement` (lines 2277--2420),
* `PropNonlinearInteriorSliceStatement` (lines 2421--2506),
* `Sec06DivergenceGaugeFamilyStatement` (lines 2507--2566).

The inputs isolated here are:

* the Karcher-facing cores (`KarcherCenterMemBall`, `KarcherCenterCritical`,
  `KarcherIFTEstimate`, and the map/pullback halves of the bounded-geometry
  estimate), which are **assumed manuscript steps**, not a formalization of
  Karcher's theorem or of the IFT;
* the elliptic maximum principle and the Riccati/barrier construction of
  `prop:outward-drift`;
* the Colding--Minicozzi linear displacement estimate
  `CMGaugeDisplacementEstimate` together with the nonlinear Taylor/fixed-point
  assembly `NonlinearSliceTaylorAssembly`;
* the concrete collar error-function input `CollarErrorODE`, whose derivative
  estimate takes the pinning bound as an explicit premise;
* the statement-layer order bridge `Tensor02CkBetaSmallOrderMonotone`, used to
  derive the gauge-family input-metric conjunct instead of assuming it;
* the Banach fixed-point and implicit-function-theorem steps of the paper.

Morrey interior regularity is folded into `NonlinearSliceExistenceCore`, because
the target type already asks for a smooth diffeomorphism.  Each input is
documented at its definition, and `the project notes` records which are proved and
which are assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

/-! ## 1. Monotonicity and support lemmas for the statement-level norms -/

/-- `CkBetaSmall` is monotone in the size bound. -/
lemma CkBetaSmall_mono_bound {K : Set CylinderCover} {k : ℕ} {β : NNReal}
    {δ δ' : ℝ} {f : CylinderCover → ℝ} (h : CkBetaSmall K k β δ f)
    (hδ : δ ≤ δ') : CkBetaSmall K k β δ' f := by
  intro x hx
  exact (h x hx).trans (ENNReal.ofReal_le_ofReal hδ)

/-- `CkBetaSmall` is antitone in the set on which it is required. -/
lemma CkBetaSmall_mono_set {K K' : Set CylinderCover} {k : ℕ} {β : NNReal}
    {δ : ℝ} {f : CylinderCover → ℝ} (h : CkBetaSmall K k β δ f)
    (hK : K' ⊆ K) : CkBetaSmall K' k β δ f := by
  intro x hx
  exact h x (hK hx)

/-- `Tensor02CkBetaSmall` is monotone in the size bound. -/
lemma Tensor02CkBetaSmall_mono_bound {K : Set CylinderCover} {k : ℕ}
    {β : NNReal} {δ δ' : ℝ}
    {A : ∀ x : CylinderCover, Tensor0SBundle.Tensor0SSpace 2 CylinderI x}
    (h : Tensor02CkBetaSmall K k β δ A) (hδ : δ ≤ δ') :
    Tensor02CkBetaSmall K k β δ' A := by
  intro x hx i j
  exact CkBetaSmall_mono_bound (h x hx i j) hδ

/-- `Tensor02CkBetaSmall` is antitone in the set on which it is required. -/
lemma Tensor02CkBetaSmall_mono_set {K K' : Set CylinderCover} {k : ℕ}
    {β : NNReal} {δ : ℝ}
    {A : ∀ x : CylinderCover, Tensor0SBundle.Tensor0SSpace 2 CylinderI x}
    (h : Tensor02CkBetaSmall K k β δ A) (hK : K' ⊆ K) :
    Tensor02CkBetaSmall K' k β δ A := by
  intro x hx i j
  exact CkBetaSmall_mono_set (h x (hK hx) i j) hK

/-- The axial slice domains are monotone in the radius. -/
lemma sliceDomain_mono {c R R' : ℝ} (h : R ≤ R') :
    sliceDomain c R ⊆ sliceDomain c R' := by
  intro z hz
  exact hz.trans h

/-- Outside the slice `D_R`, the identity-off property puts the gauge at the identity. -/
lemma sliceDiffeomorph_eq_self_of_not_mem {c R : ℝ}
    {phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞}
    (hid : ∀ z : CylinderCover, ¬ sliceDomain c (R - 1 / 2) z → phi z = z)
    {z : CylinderCover} (hz : ¬ sliceDomain c R z) : phi z = z := by
  apply hid
  intro hz'
  exact hz (sliceDomain_mono (by linarith : R - 1 / 2 ≤ R) hz')

/-- Near a point outside `D_R`, a gauge that is the identity off `D_{R-1/2}` is
eventually equal to the identity. -/
lemma sliceDiffeomorph_eventuallyEq_id {c R : ℝ}
    {phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞}
    (hid : ∀ z : CylinderCover, ¬ sliceDomain c (R - 1 / 2) z → phi z = z)
    {z : CylinderCover} (hz : ¬ sliceDomain c R z) :
    (phi : CylinderCover → CylinderCover) =ᶠ[𝓝 z] id := by
  have hclosed : IsClosed (sliceDomain c (R - 1 / 2)) := by
    unfold sliceDomain
    exact isClosed_le
      (f := fun z : CylinderCover => 2 * Real.sqrt (z.2 ^ 2 / 4 + c))
      (g := fun _ : CylinderCover => R - 1 / 2) (by continuity) continuous_const
  have hzmem : z ∈ {y : CylinderCover | ¬ sliceDomain c (R - 1 / 2) y} := by
    intro hy
    exact hz (sliceDomain_mono (by linarith : R - 1 / 2 ≤ R) hy)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hzmem] with y hy
  exact hid y hy

/-- Outside `D_R`, the differential of the identity-off gauge is the identity. -/
lemma sliceDiffeomorph_mfderiv_eq_id {c R : ℝ}
    {phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞}
    (hid : ∀ z : CylinderCover, ¬ sliceDomain c (R - 1 / 2) z → phi z = z)
    {z : CylinderCover} (hz : ¬ sliceDomain c R z) :
    mfderiv CylinderI CylinderI phi z =
      ContinuousLinearMap.id ℝ (TangentSpace CylinderI z) := by
  have hev := sliceDiffeomorph_eventuallyEq_id hid hz
  have h : mfderiv CylinderI CylinderI (phi : CylinderCover → CylinderCover) z =
      mfderiv CylinderI CylinderI (id : CylinderCover → CylinderCover) z :=
    Filter.EventuallyEq.mfderiv_eq hev
  simpa using h

/-- The pulled-back metric defect of a gauge that is the identity off `D_R` and whose
input metric is the round metric there vanishes off `D_R`. -/
lemma sliceHStar_eq_zero_of_not_mem {c R : ℝ}
    (g : SmoothRiemannianMetric CylinderI CylinderCover) (chi : CylinderCover → ℝ)
    (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞)
    (hout : ∀ z : CylinderCover, R < 2 * Real.sqrt (z.2 ^ 2 / 4 + c) →
      g.inner z = cylinderCoverMetric.inner z ∧ chi z = 0)
    (hid : ∀ z : CylinderCover, ¬ sliceDomain c (R - 1 / 2) z → phi z = z)
    {z : CylinderCover} (hz : ¬ sliceDomain c R z) : sliceHStar g phi z = 0 := by
  have hz' : R < 2 * Real.sqrt (z.2 ^ 2 / 4 + c) := by
    have h : ¬ 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R := by
      intro hle
      exact hz (show z ∈ sliceDomain c R from hle)
    exact not_le.mp h
  have hphi : phi z = z := sliceDiffeomorph_eq_self_of_not_mem hid hz
  have hderiv : mfderiv CylinderI CylinderI phi z =
      ContinuousLinearMap.id ℝ (TangentSpace CylinderI z) :=
    sliceDiffeomorph_mfderiv_eq_id hid hz
  have hpull : Tensor0SBundle.metricTensorField (I := CylinderI)
      (Diffeomorph.pullbackMetric g phi) z =
      Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z := by
    ext v
    rw [Tensor0SBundle.metricTensorField_apply,
      Tensor0SBundle.metricTensorField_apply,
      Diffeomorph.pullbackMetric_inner, hphi, hderiv]
    simp only [ContinuousLinearMap.id_apply]
    exact congrArg (fun L => L (v 0) (v 1)) ((hout z hz').1)
  simp [sliceHStar, hpull]

/-- The pulled-back potential defect of the same gauge vanishes off `D_R`. -/
lemma sliceChiStar_eq_zero_of_not_mem {c R : ℝ}
    (g : SmoothRiemannianMetric CylinderI CylinderCover) (chi : CylinderCover → ℝ)
    (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞)
    (hout : ∀ z : CylinderCover, R < 2 * Real.sqrt (z.2 ^ 2 / 4 + c) →
      g.inner z = cylinderCoverMetric.inner z ∧ chi z = 0)
    (hid : ∀ z : CylinderCover, ¬ sliceDomain c (R - 1 / 2) z → phi z = z)
    {z : CylinderCover} (hz : ¬ sliceDomain c R z) : sliceChiStar c chi phi z = 0 := by
  have hz' : R < 2 * Real.sqrt (z.2 ^ 2 / 4 + c) := by
    have h : ¬ 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R := by
      intro hle
      exact hz (show z ∈ sliceDomain c R from hle)
    exact not_le.mp h
  have hphi : phi z = z := sliceDiffeomorph_eq_self_of_not_mem hid hz
  simp [sliceChiStar, hphi, (hout z hz').2]

/-! ## 2. Karcher smoothing: split of the bounded-geometry core -/

/-- The map/derivative half of part (c) of `lem:karcher-smoothing`: bounded geometry
through order `m'` bounds `P - id` and the metric derivatives through order `m`.
This is an **assumed manuscript step**, not a proved Karcher estimate. -/
def KarcherMapBoundedEstimate : Prop :=
  ∀ (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ), IsKarcherKernel k ρ →
    ∀ m : ℕ, ∃ m' : ℕ, BoundedGeometryThroughOrder G m' →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : CylinderCover → CylinderCover),
        ContMDiff CylinderI CylinderI ∞ P → KarcherCenterEquation G k P →
        (∀ x : CylinderCover, mapDiffJetNormOn (barBall x (ρ / 4)) m P ≤ C) ∧
        (∀ x : CylinderCover, ∀ a : ℕ, a ≤ m →
          CheegerGromovCompactness.metricDerivNorm (I := CylinderI) a G
            cylinderCoverMetric cylinderCoverMetric x ≤ C)

/-- The pulled-back-metric half of part (c) of `lem:karcher-smoothing`.  This is an
**assumed manuscript step**, not a proved Karcher estimate. -/
def KarcherPullbackBoundedEstimate : Prop :=
  ∀ (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ), IsKarcherKernel k ρ →
    ∀ m : ℕ, ∃ m' : ℕ, BoundedGeometryThroughOrder G m' →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : CylinderCover → CylinderCover),
        ContMDiff CylinderI CylinderI ∞ P → KarcherCenterEquation G k P →
        (∀ z : CylinderCover, ∀ v w : TangentSpace CylinderI z,
          G.inner z v v ≤ 1 → G.inner z w w ≤ 1 →
            |pullbackMetricDefect G P z v w| ≤ C) ∧
        (∀ (x0 : CylinderCover) (i j : Fin (Module.finrank ℝ
            (EuclideanSpace ℝ (Fin 2) × ℝ))),
          scalarCkNormOn (barBall x0 (ρ / 4)) m
            (fun z => pullbackMetricDefect G P z
              (frameVec (I := CylinderI) x0 i z)
              (frameVec (I := CylinderI) x0 j z)) ≤ C)

/-- Bounded geometry is monotone in the order. -/
lemma boundedGeometryThroughOrder_mono
    {G : SmoothRiemannianMetric CylinderI CylinderCover} {m m' : ℕ} (h : m ≤ m')
    (hBG : BoundedGeometryThroughOrder G m') : BoundedGeometryThroughOrder G m := by
  obtain ⟨C, r, hC, hr, hder, hgeo⟩ := hBG
  exact ⟨C, r, hC, hr, fun x a ha => hder x a (ha.trans h), hgeo⟩

/-- The two halves of the bounded-geometry estimate imply the bundled core. -/
theorem karcherBoundedEstimate_of_map_pullback
    (hmap : KarcherMapBoundedEstimate) (hpull : KarcherPullbackBoundedEstimate) :
    KarcherBoundedEstimate := by
  intro G k ρ hk m
  obtain ⟨m₁, hm₁⟩ := hmap G k ρ hk m
  obtain ⟨m₂, hm₂⟩ := hpull G k ρ hk m
  refine ⟨max m₁ m₂, ?_⟩
  intro hBG
  have hBG₁ : BoundedGeometryThroughOrder G m₁ :=
    boundedGeometryThroughOrder_mono (le_max_left _ _) hBG
  have hBG₂ : BoundedGeometryThroughOrder G m₂ :=
    boundedGeometryThroughOrder_mono (le_max_right _ _) hBG
  obtain ⟨C₁, hC₁, hb₁⟩ := hm₁ hBG₁
  obtain ⟨C₂, hC₂, hb₂⟩ := hm₂ hBG₂
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
  intro P hP hcrit
  obtain ⟨hmap₁, hmap₂⟩ := hb₁ P hP hcrit
  obtain ⟨hpull₁, hpull₂⟩ := hb₂ P hP hcrit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (hmap₁ x).trans (le_max_left _ _)
  · intro x a ha
    exact (hmap₂ x a ha).trans (le_max_left _ _)
  · intro z v w hv hw
    exact (hpull₁ z v w hv hw).trans (le_max_right _ _)
  · intro x0 i j
    exact (hpull₂ x0 i j).trans (le_max_right _ _)

/-- `lem:karcher-smoothing` from Karcher's centre theorem, its first variation, the
quantitative implicit-function estimate and the two halves of the bounded-geometry
estimate.  The six cores are **assumed manuscript steps**; this is a conditional
assembly, not a formalization of Karcher's theorem or of the IFT. -/
theorem lemKarcherSmoothing_of
    (hstrict : ∀ (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ),
      IsKarcherKernel k ρ → RoundCylinderEnergyStrict k ρ)
    (hball : KarcherCenterMemBall) (hcrit : KarcherCenterCritical)
    (hift : KarcherIFTEstimate) (hmap : KarcherMapBoundedEstimate)
    (hpull : KarcherPullbackBoundedEstimate) :
    LemKarcherSmoothingStatement :=
  lemKarcherSmoothing_of_localCores hstrict hball hcrit hift
    (karcherBoundedEstimate_of_map_pullback hmap hpull)

/-! ## 3. Outward drift: split of the barrier construction -/

/-- The gradient subsolution half of `prop:outward-drift`: the regularized
`|nabla Ric|` is a subsolution for `Delta_f + C1`.  This is the
Bochner/Riccati part of the manuscript's proof (lines 2210--2250). -/
def OutwardDriftGradientSubsolution (M : Type u) [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold Sec05RestI3 ∞ M] [T2Space M] : Prop :=
  ∀ (D K m : ℝ), 0 < D → 1 ≤ K → 0 < m → m < 1 →
    ∀ κ : ℝ, 0 < κ → κ < 1 / 4 →
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (c L : ℝ) (g : SmoothRiemannianMetric Sec05RestI3 M)
        (f b : M → ℝ),
        IsRiemannianBand (M := M) g b L D →
        (∀ x : M, b x = 2 * Real.sqrt (f x - c)) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          m ≤ normGrad g b x ∧ normGrad g b x ≤ m⁻¹) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          normRm g x + normNablaRic g x ≤ K) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤ ε) →
        ∃ C1 : ℝ, 0 ≤ C1 ∧ ∃ v : M → ℝ,
          ContMDiff Sec05RestI3 𝓘(ℝ, ℝ) ∞ v ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D → normNablaRic g x ≤ v x) ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D →
            0 ≤ driftLap g f v x + C1 * v x)

/-- The scalar barrier half of `prop:outward-drift`: given the subsolution `v`
and its constant `C1`, construct the positive supersolution `U`, compare `v`
and `U` on the boundary, and bound `U` by the outer Gaussian barrier.  This is
the ODE/barrier calculation of lines 2250--2275. -/
def OutwardDriftBarrierSupersolution (M : Type u) [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold Sec05RestI3 ∞ M] [T2Space M] : Prop :=
  ∀ (D K m : ℝ), 0 < D → 1 ≤ K → 0 < m → m < 1 →
    ∀ κ : ℝ, 0 < κ → κ < 1 / 4 →
      ∃ C L0 : ℝ, 0 ≤ C ∧ 0 < L0 ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (c L : ℝ) (g : SmoothRiemannianMetric Sec05RestI3 M)
        (f b : M → ℝ),
        IsRiemannianBand (M := M) g b L D →
        (∀ x : M, b x = 2 * Real.sqrt (f x - c)) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          m ≤ normGrad g b x ∧ normGrad g b x ≤ m⁻¹) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          normRm g x + normNablaRic g x ≤ K) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤ ε) →
        ∀ (C1 : ℝ), 0 ≤ C1 → ∀ (v : M → ℝ),
          ContMDiff Sec05RestI3 𝓘(ℝ, ℝ) ∞ v →
          (∀ x : M, L ≤ b x → b x ≤ L + D → normNablaRic g x ≤ v x) →
          (∀ x : M, L ≤ b x → b x ≤ L + D →
            0 ≤ driftLap g f v x + C1 * v x) →
        ∃ U : M → ℝ,
          ContMDiff Sec05RestI3 𝓘(ℝ, ℝ) ∞ U ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D → 0 < U x) ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D →
            driftLap g f U x + C1 * U x ≤ 0) ∧
          (∀ x : M, b x = L ∨ b x = L + D → v x ≤ U x) ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D →
            U x ≤ C * (boundaryNablaRic g b L + ε) +
              C * Real.exp (κ * (b x ^ 2 - (L + D) ^ 2)))

/-- The two halves assemble the barrier construction of `prop:outward-drift`. -/
theorem outwardDriftBarrierConstruction_of_split
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    (hgrad : OutwardDriftGradientSubsolution M)
    (hbar : OutwardDriftBarrierSupersolution M) :
    OutwardDriftBarrierConstruction M := by
  intro D K m hD hK hm hm1 κ hκ hκ1
  obtain ⟨C, L0, hC, hL0, hbar'⟩ := hbar D K m hD hK hm hm1 κ hκ hκ1
  refine ⟨C, L0, hC, hL0, ?_⟩
  intro ε hε hε1 c L g f b hband hbf hgradb hRm hPhi
  obtain ⟨C1, hC1, v, hv, hdom, hsub⟩ :=
    hgrad D K m hD hK hm hm1 κ hκ hκ1 ε hε hε1 c L g f b hband hbf hgradb hRm hPhi
  obtain ⟨U, hU, hUpos, hUsup, hbnd, hUbd⟩ :=
    hbar' ε hε hε1 c L g f b hband hbf hgradb hRm hPhi C1 hC1 v hv hdom hsub
  exact ⟨C1, hC1, v, U, hv, hU, hUpos, hdom, hsub, hUsup, hbnd, hUbd⟩

/-- `prop:outward-drift` from the drift maximum principle and the two halves of
the barrier construction. -/
theorem propOutwardDrift_of
    (hMP : DriftMaximumPrinciple.{u})
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    (hgrad : OutwardDriftGradientSubsolution.{u} M)
    (hbar : OutwardDriftBarrierSupersolution.{u} M) :
    PropOutwardDriftStatement (M := M) :=
  propOutwardDrift_of_localCores hMP
    (outwardDriftBarrierConstruction_of_split hgrad hbar)

/-! ## 4. Nonlinear interior slice: faithful linear-inverse core and assembly -/

/-- The Colding--Minicozzi linear inverse estimate, isolated at the level of
the **gauge displacement**.  The source estimate bounds `P^{-1}` in
`C^{q+2,α}_{2R}`; the statement layer has no `P = div_f div_f^*` operator, so the
displacement is encoded by the chart jet norm of the gauge `phi - id`.  This
core says only that the displacement is `O(R^A δ)`; it does **not** mention the
pulled-back metric, the potential, the centering, the divergence or the `H^1`
bound.  Those are supplied by `NonlinearSliceTaylorAssembly`. -/
def CMGaugeDisplacementEstimate : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal)
    (_hβ0 : 0 < β) (_hβ : β < 1),
    ∃ A C R0 : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (δ : ℝ), 0 ≤ δ → ∀ (R : ℝ), R0 ≤ R →
        δ ≤ C⁻¹ * R ^ (-A) →
        ∀ (g : SmoothRiemannianMetric CylinderI CylinderCover)
          (chi : CylinderCover → ℝ)
          (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞),
          (∀ z : CylinderCover, R < 2 * Real.sqrt (z.2 ^ 2 / 4 + c) →
            g.inner z = cylinderCoverMetric.inner z ∧ chi z = 0) →
          Tensor02CkBetaSmall (sliceDomain c R) (k + 3) β δ
            (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) g z -
              Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z) →
          CkBetaSmall (sliceDomain c R) (k + 3) β δ chi →
          SliceGaugeSetup c R g chi phi →
          mapDiffJetNormOn (sliceDomain c (R - 1 / 2)) (k + 1) phi ≤
            C * R ^ A * δ

/-- The metric and potential half of the nonlinear Taylor/fixed-point
assembly: from the linear displacement bound and the setup identities, derive
the two C^{k,β} bounds.  The residual `H^1` bound is kept separate in
`NonlinearSliceH1Estimate`. -/
structure SliceGaugeCK (c : ℝ) (k : ℕ) (β : NNReal) (A C R δ : ℝ)
    (g : SmoothRiemannianMetric CylinderI CylinderCover) (chi : CylinderCover → ℝ)
    (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞) : Prop where
  metricBound : Tensor02CkBetaSmall (sliceDomain c R) k β (C * R ^ A * δ)
    (fun z => sliceHStar g phi z)
  potentialBound : CkBetaSmall (sliceDomain c R) k β (C * R ^ A * δ)
    (sliceChiStar c chi phi)

/-- The nonlinear Taylor/fixed-point assembly for the metric and potential
bounds.  This is the manuscript's Taylor expansion and Banach fixed-point step
(lines 2460--2500), not the linear inverse estimate itself. -/
def NonlinearSliceTaylorAssembly : Prop :=
  ∀ (c : ℝ) (k : ℕ) (β : NNReal) (A C R δ : ℝ)
    (g : SmoothRiemannianMetric CylinderI CylinderCover)
    (chi : CylinderCover → ℝ)
    (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞),
    (hδ : 0 ≤ δ) → (hC : 0 < C) → (hA : 0 < A) →
    SliceGaugeSetup c R g chi phi →
    mapDiffJetNormOn (sliceDomain c (R - 1 / 2)) (k + 1) phi ≤ C * R ^ A * δ →
    SliceGaugeCK c k β A C R δ g chi phi

/-- The residual weighted `H^1` bound of `prop:nonlinear-interior-slice`,
isolated from the metric and potential bounds. -/
def NonlinearSliceH1Estimate : Prop :=
  ∀ (c : ℝ) (k : ℕ) (_β : NNReal) (A C R δ : ℝ)
    (g : SmoothRiemannianMetric CylinderI CylinderCover)
    (chi : CylinderCover → ℝ)
    (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞),
    (hδ : 0 ≤ δ) → (hC : 0 < C) → (hA : 0 < A) →
    SliceGaugeSetup c R g chi phi →
    mapDiffJetNormOn (sliceDomain c (R - 1 / 2)) (k + 1) phi ≤ C * R ^ A * δ →
    weightedH1Norm c (weightedDivergence02Cyl cylinderCoverMetric
      (cylinderPotentialWith c) (sliceHStar g phi)) ≤
      C * R ^ A * δ * Real.exp (-(R - 1) ^ 2 / 8)

/-- The polynomial inverse estimate (5.19) of Colding--Minicozzi, in the
downstream form used by the slice theorem: the displacement bound plus the
Taylor assembly give the C^{k,β}/H¹ estimates. -/
def WeightedDivergenceInverseCoreFixed : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal)
    (_hβ0 : 0 < β) (_hβ : β < 1),
    ∃ A C R0 : ℝ, 0 < C ∧ 0 < A ∧
      ∀ (δ : ℝ), 0 ≤ δ → ∀ (R : ℝ), R0 ≤ R →
        δ ≤ C⁻¹ * R ^ (-A) →
        ∀ (g : SmoothRiemannianMetric CylinderI CylinderCover)
          (chi : CylinderCover → ℝ)
          (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞),
          (∀ z : CylinderCover, R < 2 * Real.sqrt (z.2 ^ 2 / 4 + c) →
            g.inner z = cylinderCoverMetric.inner z ∧ chi z = 0) →
          Tensor02CkBetaSmall (sliceDomain c R) (k + 3) β δ
            (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) g z -
              Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z) →
          CkBetaSmall (sliceDomain c R) (k + 3) β δ chi →
          SliceGaugeSetup c R g chi phi →
          SliceGaugeEstimates c k β A C R δ g chi phi

/-- The linear displacement estimate, the Taylor assembly and the `H^1`
residual estimate imply the downstream inverse core. -/
theorem weightedDivergenceInverseCoreFixed_of_CM_Taylor_H1
    (hCM : CMGaugeDisplacementEstimate)
    (hTaylor : NonlinearSliceTaylorAssembly)
    (hH1 : NonlinearSliceH1Estimate) :
    WeightedDivergenceInverseCoreFixed := by
  intro c hc k hk β hβ0 hβ
  obtain ⟨A, C, R0, hC, hA, hCM'⟩ := hCM c hc k hk β hβ0 hβ
  refine ⟨A, C, R0, hC, hA, ?_⟩
  intro δ hδ R hR hsmall g chi phi hout hsmallG hsmallChi hsetup
  have hdisp := hCM' δ hδ R hR hsmall g chi phi hout hsmallG hsmallChi hsetup
  have hck := hTaylor c k β A C R δ g chi phi hδ hC hA hsetup hdisp
  have hh1 := hH1 c k β A C R δ g chi phi hδ hC hA hsetup hdisp
  exact ⟨hck.metricBound, hck.potentialBound, hsetup.centering,
    hsetup.divergence, hh1⟩

/-- `prop:nonlinear-interior-slice` from the fixed point and the downstream
inverse core.  This is the constant-combination proof; the public theorem below
uses the smaller CM displacement and Taylor inputs. -/
theorem propNonlinearInteriorSlice_of_fixed
    (hex : NonlinearSliceExistenceCore)
    (hinv : WeightedDivergenceInverseCoreFixed) :
    PropNonlinearInteriorSliceStatement := by
  intro c hc k hk β hβ0 hβ
  obtain ⟨Ae, Ce, R0e, hCe, hAe, hR0e, hex'⟩ := hex c hc k hk β hβ0 hβ
  obtain ⟨Ai, Ci, R0i, hCi, hAi, hinv'⟩ := hinv c hc k hk β hβ0 hβ
  refine ⟨max Ae Ai, max Ce Ci, max (max R0e R0i) 1, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hCe (le_max_left _ _)
  · exact lt_of_lt_of_le hAe (le_max_left _ _)
  · exact lt_of_lt_of_le hR0e
      (le_trans (le_max_left _ _) (le_max_left _ _))
  intro δ hδ R hR hsmall g chi hout hsmallG hsmallChi
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRe : R0e ≤ R :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRi : R0i ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hAe_le : Ae ≤ max Ae Ai := le_max_left _ _
  have hAi_le : Ai ≤ max Ae Ai := le_max_right _ _
  have hCe_le : Ce ≤ max Ce Ci := le_max_left _ _
  have hCi_le : Ci ≤ max Ce Ci := le_max_right _ _
  have hsmall_e : δ ≤ Ce⁻¹ * R ^ (-Ae) := by
    have hpow : R ^ (-(max Ae Ai)) ≤ R ^ (-Ae) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    have hinv : (max Ce Ci)⁻¹ ≤ Ce⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le hCe hCe_le) hCe).mpr hCe_le
    exact hsmall.trans (mul_le_mul hinv hpow
      (Real.rpow_nonneg hRpos.le _) (inv_nonneg.mpr hCe.le))
  have hsmall_i : δ ≤ Ci⁻¹ * R ^ (-Ai) := by
    have hpow : R ^ (-(max Ae Ai)) ≤ R ^ (-Ai) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    have hinv : (max Ce Ci)⁻¹ ≤ Ci⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le hCi hCi_le) hCi).mpr hCi_le
    exact hsmall.trans (mul_le_mul hinv hpow
      (Real.rpow_nonneg hRpos.le _) (inv_nonneg.mpr hCi.le))
  obtain ⟨phi, hsetup⟩ := hex' δ hδ R hRe hsmall_e g chi hout hsmallG hsmallChi
  obtain ⟨hm, hp, hc', hd, hh1⟩ :=
    hinv' δ hδ R hRi hsmall_i g chi phi hout hsmallG hsmallChi hsetup
  have hCR : Ci * R ^ Ai ≤ (max Ce Ci) * R ^ (max Ae Ai) :=
    mul_le_mul hCi_le
      (Real.rpow_le_rpow_of_exponent_le hR1 hAi_le)
      (Real.rpow_nonneg hRpos.le _)
      (le_trans hCi.le hCi_le)
  have hCRδ : Ci * R ^ Ai * δ ≤ (max Ce Ci) * R ^ (max Ae Ai) * δ :=
    mul_le_mul_of_nonneg_right hCR hδ
  have hm' : Tensor02CkBetaSmall (sliceDomain c R) k β
      ((max Ce Ci) * R ^ (max Ae Ai) * δ) (fun z => sliceHStar g phi z) :=
    Tensor02CkBetaSmall_mono_bound hm hCRδ
  have hp' : CkBetaSmall (sliceDomain c R) k β
      ((max Ce Ci) * R ^ (max Ae Ai) * δ) (sliceChiStar c chi phi) :=
    CkBetaSmall_mono_bound hp hCRδ
  have hh1' : weightedH1Norm c (weightedDivergence02Cyl cylinderCoverMetric
      (cylinderPotentialWith c) (sliceHStar g phi)) ≤
      (max Ce Ci) * R ^ (max Ae Ai) * δ * Real.exp (-(R - 1) ^ 2 / 8) := by
    refine hh1.trans (mul_le_mul_of_nonneg_right hCRδ (Real.exp_pos _).le)
  exact ⟨phi, hsetup.idOff, hsetup.maps, hm', hp', hsetup.centering,
    hsetup.divergence, hh1', hsetup.equivariant⟩

/-- `prop:nonlinear-interior-slice` from the Banach fixed point, the linear CM
displacement estimate, the nonlinear Taylor assembly and the residual `H^1`
estimate. -/
theorem propNonlinearInteriorSlice_of
    (hex : NonlinearSliceExistenceCore)
    (hCM : CMGaugeDisplacementEstimate)
    (hTaylor : NonlinearSliceTaylorAssembly)
    (hH1 : NonlinearSliceH1Estimate) :
    PropNonlinearInteriorSliceStatement :=
  propNonlinearInteriorSlice_of_fixed hex
    (weightedDivergenceInverseCoreFixed_of_CM_Taylor_H1 hCM hTaylor hH1)

/-- The parallel-transport/pinning step of `lem:level-collar-metric`
(manuscript lines 2301--2320): the outward-drift estimate makes the soliton
defect exponentially small on the band, and the traced commutation identity
gives `||nabla b|^2 - 1| = O(e^{-a' L})`.  The upstream
`prop:outward-drift` is an explicit argument, so this bridge can be checked
against the manuscript step that uses it. -/
def CollarSolitonPinning (M : Type u) [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M] : Prop :=
  PropOutwardDriftStatement (M := M) →
  ∀ (g : SmoothRiemannianMetric Sec05RestI3 M) (f b : M → ℝ)
    (c D d a C : ℝ) (_ha : 0 < d) (_hd : d < D)
    (_haPos : 0 < a) (_hCPos : 0 < C) (k : ℕ),
    ∀ L : ℝ, 0 < L →
    IsRiemannianBand (M := M) g b L D →
    (∀ x : M, b x = 2 * Real.sqrt (f x - c)) →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤
        C * Real.exp (-a * L)) →
    InnerLevelTensorSmall (M := M) g b L C a →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      ∀ j : ℕ, j ≤ k + 3 → normRm g x + normSolitonDefectJet g f j x ≤ C) →
    ∀ (Phi : PartialDiffeomorph CylinderI Sec05RestI3 CylinderCover M ∞),
      (∀ p : SphereTwo, ∀ x : ℝ, L ≤ x → x ≤ L + D - d →
        mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 (fun t : ℝ => Phi (p, t)) x
          (1 : TangentSpace 𝓘(ℝ, ℝ) x) =
          (1 / normGrad g b (Phi (p, x)) ^ 2) •
            DifferentialGeometry.Geometry.Operator.gradFun
              (I := Sec05RestI3) g b (Phi (p, x))) →
      (∀ k' : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧
        metricChartError (M := M) g Phi 1 (k' + 2)
          {z : CylinderCover | z.2 = L} ≤ Ck) →
      (∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        z ∈ Phi.source ∧ b (Phi z) = z.2) →
      (∀ z w : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        L ≤ w.2 → w.2 ≤ L + D - d → Phi z = Phi w → z = w) →
      (∀ p : SphereTwo,
        metricChartError (M := M) g Phi 1 0 ({(p, L)} : Set CylinderCover) ≤
          C * Real.exp (-a * L)) →
      ∃ Cpin apin : ℝ, 0 ≤ Cpin ∧ 0 < apin ∧
        ∀ x : M, L ≤ b x → b x ≤ L + D - d →
          |normGrad g b x ^ 2 - 1| ≤ Cpin * Real.exp (-apin * L)

/-- The chart error of the gauge on the axial sub-band `{L ≤ z₂ ≤ t}`. -/
noncomputable def collarErrorFunction {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric Sec05RestI3 M)
    (Phi : PartialDiffeomorph CylinderI Sec05RestI3 CylinderCover M ∞)
    (k : ℕ) (L t : ℝ) : ℝ :=
  metricChartError (M := M) g Phi 1 k {z : CylinderCover | L ≤ z.2 ∧ z.2 ≤ t}

/-- The analytic Gauss/ODE input: the chart error is differentiable on the
axial interval, has the derivative bound `C e^{-aL}`, and has the initial
bound `C e^{-aL}`.  The pinning bound is an explicit premise from which the
derivative estimate is derived; it is not part of the final bound because the
constant of `lemLevelCollarMetric_of` must be uniform in `L` and `Phi`. -/
def CollarErrorODE (M : Type u) [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    [CompactSpace M] : Prop :=
  ∀ (g : SmoothRiemannianMetric Sec05RestI3 M) (f b : M → ℝ)
    (c D d a C : ℝ) (_ha : 0 < d) (_hd : d < D)
    (_haPos : 0 < a) (_hCPos : 0 < C) (k : ℕ),
    ∀ L : ℝ, 0 < L →
    IsRiemannianBand (M := M) g b L D →
    (∀ x : M, b x = 2 * Real.sqrt (f x - c)) →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤
        C * Real.exp (-a * L)) →
    InnerLevelTensorSmall (M := M) g b L C a →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      ∀ j : ℕ, j ≤ k + 3 → normRm g x + normSolitonDefectJet g f j x ≤ C) →
    ∀ (Phi : PartialDiffeomorph CylinderI Sec05RestI3 CylinderCover M ∞),
      (∀ p : SphereTwo, ∀ x : ℝ, L ≤ x → x ≤ L + D - d →
        mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 (fun t : ℝ => Phi (p, t)) x
          (1 : TangentSpace 𝓘(ℝ, ℝ) x) =
          (1 / normGrad g b (Phi (p, x)) ^ 2) •
            DifferentialGeometry.Geometry.Operator.gradFun
              (I := Sec05RestI3) g b (Phi (p, x))) →
      (∀ k' : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧
        metricChartError (M := M) g Phi 1 (k' + 2)
          {z : CylinderCover | z.2 = L} ≤ Ck) →
      (∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        z ∈ Phi.source ∧ b (Phi z) = z.2) →
      (∀ z w : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        L ≤ w.2 → w.2 ≤ L + D - d → Phi z = Phi w → z = w) →
      (∀ p : SphereTwo,
        metricChartError (M := M) g Phi 1 0 ({(p, L)} : Set CylinderCover) ≤
          C * Real.exp (-a * L)) →
      ∀ (Cpin apin : ℝ), 0 ≤ Cpin → 0 < apin →
      (∀ x : M, L ≤ b x → b x ≤ L + D - d →
        |normGrad g b x ^ 2 - 1| ≤ Cpin * Real.exp (-apin * L)) →
      let err : ℝ → ℝ := fun t => collarErrorFunction g Phi k L t
      DifferentiableOn ℝ err (Icc L (L + D - d)) ∧
      (∀ x : ℝ, x ∈ Ico L (L + D - d) →
        ‖derivWithin err (Icc L (L + D - d)) x‖ ≤ C * Real.exp (-a * L)) ∧
      |err L| ≤ C * Real.exp (-a * L)

/-- `lem:level-collar-metric` directly from the upstream outward-drift
proposition, the pinning step and the concrete Gauss/ODE bounds.  The scalar
Gronwall comparison and the potential half are the unconditional lemmas of
`CollarAndGauge`.  There is no intermediate existential `err` core and no
separate domination hypothesis: `err` is `collarErrorFunction g Phi k L`, and
the final estimate is obtained by applying `collarGronwallComparison` at the
outer endpoint `t = L + D - d`, where `collarErrorFunction` is definitionally
the full-band `metricChartError`. -/
theorem lemLevelCollarMetric_of
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M]
    (hout : PropOutwardDriftStatement (M := M))
    (hpin : CollarSolitonPinning.{u} M)
    (hode : CollarErrorODE.{u} M) :
    LemLevelCollarMetricStatement (M := M) := by
  intro g f b c D d a C ha hd haPos hCPos k
  obtain ⟨C', hC', a', ha', hbound⟩ :=
    collarGronwallComparison D d C a ha hd haPos hCPos
  refine ⟨C', hC', a', ha', 1, by norm_num, ?_⟩
  intro L hL hband hbf hInner hInnerSmall hRm Phi hflow hInitial hsource hb hinj
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  obtain ⟨Cpin, apin, hCpin, hapin, hpinb⟩ :=
    hpin hout g f b c D d a C ha hd haPos hCPos k L hLpos hband hbf hInner
      hInnerSmall hRm Phi hflow hInitial hsource hb hinj
  obtain ⟨hdiff, hderiv, hinit⟩ :=
    hode g f b c D d a C ha hd haPos hCPos k L hLpos hband hbf hInner
      hInnerSmall hRm Phi hflow hInitial hsource hb hinj Cpin apin hCpin hapin hpinb
  have hDL : L ≤ L + D - d := by linarith
  refine ⟨?_, ?_⟩
  · exact levelCollar_potential hbf Phi
      (fun z hz1 hz2 => (hsource z hz1 hz2).2) hLpos
  · have herr_bound : collarErrorFunction g Phi k L (L + D - d) ≤
        C' * Real.exp (-a' * L) := by
      have h := hbound (collarErrorFunction g Phi k L) L hLpos hdiff hderiv hinit
        (L + D - d) (by linarith) le_rfl
      exact (abs_le.mp h).2
    simpa [collarErrorFunction] using herr_bound

/-! ## 6. Divergence-gauge family: motion and input-metric halves -/

/-- The implicit-function-theorem motion half of the family theorem: the graph
field and its parameter derivative satisfy the polynomial bounds. -/
def GaugeFamilyMotionCore : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal)
    (_hβ0 : 0 < β) (_hβ : β < 1) (Rstar : ℝ) (_hR : 0 < Rstar)
    (R : ℝ → ℝ) (_hR1 : ∀ s, |R s - Rstar| ≤ 1 / 4)
    (_hRdiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 R)
    (A C : ℝ) (_hC : 0 < C) (_hA : 0 < A)
    (g : ℝ → SmoothRiemannianMetric CylinderI CylinderCover)
    (chi : ℝ → CylinderCover → ℝ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (_hsmall : δ ≤ C⁻¹ * Rstar ^ (-A))
    (_hsmallG : ∀ s, Tensor02CkBetaSmall
      (sliceDomain c (R s)) (k + 4) β δ
      (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) (g s) z -
        Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z))
    (_hsmallChi : ∀ s, CkBetaSmall (sliceDomain c (R s)) (k + 4) β δ
      (fun z => chi s z))
    (_hdata : ∀ s, ContMDiff CylinderI 𝓘(ℝ, ℝ) ∞ (chi s))
    (_hC1chi : ∀ s z, DifferentiableAt ℝ (fun t => chi t z) s)
    (_hC1g : ∀ s z (v w : TangentSpace CylinderI z),
      DifferentiableAt ℝ (fun t => (g t).inner z v w) s)
    (w : ℝ → CylinderCover → CylinderCover)
    (φ : ℝ → Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞),
    GaugeFamilySetup c R g w φ →
      ∃ C' : ℝ, 0 ≤ C' ∧
        (∀ s : ℝ,
          CkBetaSmall (sliceDomain c (R s)) (k + 2) β
            (C' * Rstar ^ A * (1 + |deriv R s|) * δ)
            (fun z => (riemannianEDistOf (I := CylinderI) cylinderCoverMetric
              (w s z) z).toReal)) ∧
        (∀ s : ℝ,
          CkBetaSmall (sliceDomain c (R s)) (k + 2) β
            (C' * Rstar ^ A * (1 + |deriv R s|) * δ)
            (fun z => deriv (fun t => (riemannianEDistOf (I := CylinderI)
              cylinderCoverMetric (w t z) z).toReal) s))

/-- Order-monotonicity of the statement-level tensor smallness.  This is the
missing analytic comparison between the chart jets at different centres: at
order `k'` the pointwise jet at every point of `K` bounds all derivatives up to
`k'`, and the Hölder seminorm of a lower derivative is controlled by the global
sup of the next derivative through the chart transition.  On the cylinder the
sphere factor is compact and the axial factor is affine, so a constant uniform
in `K` is expected.  This is an explicit isolation of the `CkBetaSmall`
statement-layer defect; it is **not** the final metric bound of the family
theorem. -/
def Tensor02CkBetaSmallOrderMonotone : Prop :=
  ∀ (k k' : ℕ) (β : NNReal), k ≤ k' →
    ∃ Cmono : ℝ, 0 ≤ Cmono ∧
      ∀ (K : Set CylinderCover) (δ : ℝ)
        (A : ∀ x : CylinderCover, Tensor0SBundle.Tensor0SSpace 2 CylinderI x),
        0 ≤ δ → Tensor02CkBetaSmall K k' β δ A →
          Tensor02CkBetaSmall K k β (Cmono * δ) A

/-- The input-metric half of the family theorem.  This is the manuscript's
assumption that the data are small on a fixed support; in the statement layer
it appears again at order `k+2`, which is why it is isolated here rather than
derived from `_hsmallG` (the statement-level `CkBetaSmall` is not monotone in
the differentiability order; see `the project notes`). -/
def GaugeFamilyInputMetricCore : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal)
    (_hβ0 : 0 < β) (_hβ : β < 1) (Rstar : ℝ) (_hR : 0 < Rstar)
    (R : ℝ → ℝ) (_hR1 : ∀ s, |R s - Rstar| ≤ 1 / 4)
    (_hRdiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 R)
    (A C : ℝ) (_hC : 0 < C) (_hA : 0 < A)
    (g : ℝ → SmoothRiemannianMetric CylinderI CylinderCover)
    (chi : ℝ → CylinderCover → ℝ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (_hsmall : δ ≤ C⁻¹ * Rstar ^ (-A))
    (_hsmallG : ∀ s, Tensor02CkBetaSmall
      (sliceDomain c (R s)) (k + 4) β δ
      (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) (g s) z -
        Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z))
    (_hsmallChi : ∀ s, CkBetaSmall (sliceDomain c (R s)) (k + 4) β δ
      (fun z => chi s z))
    (_hdata : ∀ s, ContMDiff CylinderI 𝓘(ℝ, ℝ) ∞ (chi s))
    (_hC1chi : ∀ s z, DifferentiableAt ℝ (fun t => chi t z) s)
    (_hC1g : ∀ s z (v w : TangentSpace CylinderI z),
      DifferentiableAt ℝ (fun t => (g t).inner z v w) s)
    (w : ℝ → CylinderCover → CylinderCover)
    (φ : ℝ → Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞),
    GaugeFamilySetup c R g w φ →
      ∃ C' : ℝ, 0 ≤ C' ∧
        ∀ s : ℝ, Tensor02CkBetaSmall
          (sliceDomain c (R s)) (k + 2) β
          (C' * Rstar ^ A * (1 + |deriv R s|) * δ)
          (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) (g s) z -
            Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z)

/-- The order-monotonicity bridge derives the input-metric half of the family
statement from the `k+4` smallness; the polynomial factor is absorbed in `C'`. -/
theorem gaugeFamilyInputMetricCore_of_order
    (hmono : Tensor02CkBetaSmallOrderMonotone) :
    GaugeFamilyInputMetricCore := by
  intro c hc k hk β hβ0 hβ Rstar hRstar R hR1 hRdiff A C hC hA g chi δ hδ
    hsmall hsmallG hsmallChi hdata hC1chi hC1g w φ hsetup
  obtain ⟨Cmono, hCmono, hmono'⟩ := hmono (k + 2) (k + 4) β (by omega)
  refine ⟨Cmono / Rstar ^ A, ?_, ?_⟩
  · exact div_nonneg hCmono (Real.rpow_pos_of_pos hRstar A).le
  · intro s
    have hRpow : 0 < Rstar ^ A := Real.rpow_pos_of_pos hRstar A
    have hfactor : 1 ≤ 1 + |deriv R s| := by
      have h := abs_nonneg (deriv R s)
      linarith
    have hCmono_eq : Cmono = (Cmono / Rstar ^ A) * Rstar ^ A := by
      field_simp [hRpow.ne']
    have hCnonneg : 0 ≤ (Cmono / Rstar ^ A) * Rstar ^ A :=
      mul_nonneg (div_nonneg hCmono hRpow.le) hRpow.le
    have hbound : Cmono * δ ≤
        (Cmono / Rstar ^ A) * Rstar ^ A * (1 + |deriv R s|) * δ := by
      have h1 : Cmono ≤ (Cmono / Rstar ^ A) * Rstar ^ A * (1 + |deriv R s|) := by
        calc Cmono = (Cmono / Rstar ^ A) * Rstar ^ A := hCmono_eq
          _ = (Cmono / Rstar ^ A) * Rstar ^ A * 1 := by ring
          _ ≤ (Cmono / Rstar ^ A) * Rstar ^ A * (1 + |deriv R s|) :=
              mul_le_mul_of_nonneg_left hfactor hCnonneg
      exact mul_le_mul_of_nonneg_right h1 hδ
    exact Tensor02CkBetaSmall_mono_bound
      (hmono' (sliceDomain c (R s)) δ
        (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) (g s) z -
          Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z)
        hδ (hsmallG s)) hbound

/-- The two halves assemble the implicit-function-theorem core. -/
theorem gaugeFamilyIFTCore_of_split
    (hmotion : GaugeFamilyMotionCore) (hmono : Tensor02CkBetaSmallOrderMonotone) :
    GaugeFamilyIFTCore := by
  have hinput : GaugeFamilyInputMetricCore :=
    gaugeFamilyInputMetricCore_of_order hmono
  intro c hc k hk β hβ0 hβ Rstar hRstar R hR1 hRdiff A C hC hA g chi δ hδ
    hsmall hsmallG hsmallChi hdata hC1chi hC1g w φ hsetup
  obtain ⟨C₁, hC₁, hdist, hderiv⟩ :=
    hmotion c hc k hk β hβ0 hβ Rstar hRstar R hR1 hRdiff A C hC hA g chi δ hδ
      hsmall hsmallG hsmallChi hdata hC1chi hC1g w φ hsetup
  obtain ⟨C₂, hC₂, hmetric⟩ :=
    hinput c hc k hk β hβ0 hβ Rstar hRstar R hR1 hRdiff A C hC hA g chi δ hδ
      hsmall hsmallG hsmallChi hdata hC1chi hC1g w φ hsetup
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_, ?_, ?_⟩
  · intro s
    apply CkBetaSmall_mono_bound (hdist s)
    have h1 : C₁ * Rstar ^ A * (1 + |deriv R s|) ≤
        max C₁ C₂ * Rstar ^ A * (1 + |deriv R s|) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_pos_of_pos hRstar A).le) (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hδ
  · intro s
    apply CkBetaSmall_mono_bound (hderiv s)
    have h1 : C₁ * Rstar ^ A * (1 + |deriv R s|) ≤
        max C₁ C₂ * Rstar ^ A * (1 + |deriv R s|) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_pos_of_pos hRstar A).le) (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hδ
  · intro s
    apply Tensor02CkBetaSmall_mono_bound (hmetric s)
    have h1 : C₂ * Rstar ^ A * (1 + |deriv R s|) ≤
        max C₁ C₂ * Rstar ^ A * (1 + |deriv R s|) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_pos_of_pos hRstar A).le) (by positivity)
    exact mul_le_mul_of_nonneg_right h1 hδ

/-- The differentiable family of divergence gauges from slice-by-slice
existence and the split implicit-function-theorem data. -/
theorem sec06DivergenceGaugeFamily_of
    (hex : GaugeFamilyExistenceCore)
    (hmotion : GaugeFamilyMotionCore) (hmono : Tensor02CkBetaSmallOrderMonotone) :
    Sec06DivergenceGaugeFamilyStatement := by
  intro c hc k hk β hβ0 hβ Rstar hRstar R hR1 hRdiff A C hC hA g chi δ hδ
    hsmall hsmallG hsmallChi hdata hC1chi hC1g
  obtain ⟨w, φ, hsetup⟩ := hex c hc k hk β hβ0 hβ Rstar hRstar R hR1 hRdiff
    A C hC hA g chi δ hδ hsmall hsmallG hsmallChi hdata hC1chi hC1g
  obtain ⟨C', hC', hdist, hderiv, hmetric⟩ :=
    gaugeFamilyIFTCore_of_split hmotion hmono c hc k hk β hβ0 hβ
      Rstar hRstar R hR1 hRdiff A C hC hA g chi δ hδ hsmall hsmallG hsmallChi
      hdata hC1chi hC1g w φ hsetup
  have hidOff : ∀ (s : ℝ) (z : CylinderCover),
      ¬ sliceDomain c (R s - 1 / 2) z → w s z = z := by
    intro s z h
    rw [hsetup.graph s z]
    exact hsetup.idOff s z h
  exact ⟨C', hC', w, ⟨φ, hsetup.graph, hsetup.idOff, hsetup.divergence⟩,
    hsetup.pointwiseSmooth, hidOff, hsetup.maps, hdist, hderiv, hmetric⟩

/-! ## 7. Non-vacuity of the nonlinear-slice gauge setup -/

lemma sliceHStar_refl :
    sliceHStar cylinderCoverMetric (Diffeomorph.refl CylinderI CylinderCover ∞) = 0 :=
  model_hStar_zero

lemma sliceChiStar_zero_refl (c : ℝ) :
    sliceChiStar c (fun _ : CylinderCover => 0)
      (Diffeomorph.refl CylinderI CylinderCover ∞) = 0 :=
  model_chiStar_zero c

/-- The round model with zero data satisfies the gauge setup used in
`prop:nonlinear-interior-slice`: the identity gauge has the required
identity-off, containment, centering, divergence and deck-equivariance
properties.  This is a sanity check that `SliceGaugeSetup` is inhabited; it is
not the proposition itself. -/
theorem nonlinearSlice_modelSetup (c R : ℝ) :
    SliceGaugeSetup c R cylinderCoverMetric (fun _ : CylinderCover => 0)
      (Diffeomorph.refl CylinderI CylinderCover ∞) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    rfl
  · intro z hz
    simpa using hz
  · intro kind _ _ z
    rfl
  · have htrace : (fun z : CylinderCover =>
        traceAtBase (fun y : CylinderCover =>
          (0 : Tensor0SBundle.Tensor0SSpace 2 CylinderI y)) z) =
        (fun _ : CylinderCover => 0) := by
      funext z
      simp [traceAtBase]
    rw [sliceHStar_refl, sliceChiStar_zero_refl]
    change axialCentering c (fun z => traceAtBase (fun y =>
      (0 : Tensor0SBundle.Tensor0SSpace 2 CylinderI y)) z) 0 = 0
    rw [htrace]
    exact axialCentering_zero c
  · intro z _
    rw [sliceHStar_refl]
    exact congrFun (weightedDivergence02Cyl_zero cylinderCoverMetric
      (cylinderPotentialWith c)) z

/-- The unrestricted inverse core of `CollarAndGauge` is stronger than the
faithful thresholded core: it gives the estimate for every `A, C > 0`, every
`R` and every `δ ≥ 0`, in particular for the constants and threshold used in
`WeightedDivergenceInverseCoreFixed`. -/
theorem weightedDivergenceInverseCoreFixed_of_unrestricted
    (h : WeightedDivergenceInverseCore) : WeightedDivergenceInverseCoreFixed := by
  intro c hc k hk β hβ0 hβ
  refine ⟨1, 1, 0, by norm_num, by norm_num, ?_⟩
  intro δ hδ R _hR _hsmall g chi phi hout hsmallG hsmallChi hsetup
  exact h c hc k hk β hβ0 hβ 1 1 (by norm_num) (by norm_num) δ hδ R
    g chi phi hout hsmallG hsmallChi hsetup

/-- The level-collar theorem with the upstream outward-drift proposition
discharged by `propOutwardDrift_of`, so the only remaining inputs are the
drift maximum principle and the two halves of the barrier construction. -/
theorem lemLevelCollarMetric_of_outwardCores
    (hMP : DriftMaximumPrinciple.{u})
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M]
    (hgrad : OutwardDriftGradientSubsolution.{u} M)
    (hbar : OutwardDriftBarrierSupersolution.{u} M)
    (hpin : CollarSolitonPinning.{u} M)
    (hode : CollarErrorODE.{u} M) :
    LemLevelCollarMetricStatement (M := M) :=
  lemLevelCollarMetric_of (propOutwardDrift_of hMP hgrad hbar) hpin hode

end GenericTypeI
