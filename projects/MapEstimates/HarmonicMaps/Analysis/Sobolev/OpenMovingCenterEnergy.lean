/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.OpenIntrinsicEnergy
import HarmonicMaps.Geometry.Riemannian.MovingCenterTestWindow

/-! # Two-center spatial energy on the original open source

Source: Chow--Jiang--Naber, Chapter4,
`e:regularized_energy:spatial_direction_energy`, V162.
The actual ambient chart and radial gradients are restricted to the original
map domain. Only scalar densities are extended by zero; metric volume and
the retained weak-gradient representatives are unchanged.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual normal-chart direction has a squared curvature error in weak
energy on every original measurable subset of the smaller closed ball. -/
theorem intrinsic_movingCenter_error_energy_bound_restrictOpen
    (g : SmoothRiemannianMetric I M) (x y : M) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g y R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hinjy : InjOn (framedExpMap g y) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecy : ∀ z ∈ riemannianBallOf g y R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Φ.source = Metric.ball (0 : E) R)
    (htgt : Φ.target = riemannianBallOf g x R) (hΦ : Φ.toFun = framedExpMap g x)
    (U : TopologicalSpace.Opens M)
    {r : ℝ} (hwindow : 2 * r < R) (hxy : (riemannianEDistOf g x y).toReal ≤ r)
    (hBU : riemannianClosedBallOf g x r ⊆ U)
    {S : Set M} (hS : MeasurableSet S) (hSr : S ⊆ riemannianClosedBallOf g x r) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
    let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
    let Yx := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2)
    let Yy := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2)
    let Z := fun q => Yx q - Yy q - D q
    IntegrableOn ((Subtype.val : U → M).extend
      (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U Z)) 0) S
      (riemannianVolumeMeasure I M g) ∧
    (∫ q in S, ((Subtype.val : U → M).extend
        (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U Z)) 0) q
          ∂riemannianVolumeMeasure I M g) ≤
      (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 6 *
        ∫ q in S, ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu
  let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
  let Yx := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2)
  let Yy := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2)
  let Z := fun q => Yx q - Yy q - D q
  obtain ⟨hbc, hBO, hZ, hbound⟩ := framed_inverse_direction_squaredDistance_error_test_window
    g x y hR hcompactx hcompacty hsmall hinjy hsecx hsecy Φ hsrc htgt hΦ hwindow hxy
  have hO : IsOpen (riemannianBallOf g x R ∩ riemannianBallOf g y R) :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).inter
      (isOpen_lt (continuous_riemannianEDist g y) continuous_const)
  refine ⟨integrableOn_directional_energy_restrictOpen g U Z hbc hBU
    hO hBO hZ hS hSr hu, ?_⟩
  have hh := integral_directional_energy_restrictOpen_le g U Z hbc hBU
    hO hBO hZ hS hSr (fun q hq => hbound q (hSr hq)) hu
  convert hh using 1
  ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual normal-coordinate direction is controlled by two radial
energies and a squared curvature error on the original measurable support. -/
theorem intrinsic_movingCenter_directional_energy_bound_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (x y : U) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g y R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hinjy : InjOn (framedExpMap g y) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecy : ∀ z ∈ riemannianBallOf g y R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Φ.source = Metric.ball (0 : E) R)
    (htgt : Φ.target = riemannianBallOf g x R) (hΦ : Φ.toFun = framedExpMap g x)
    (hballx : riemannianBallOf g x.val R ⊆ U)
    (hbally : riemannianBallOf g y.val R ⊆ U)
    {r : ℝ} (hwindow : 2 * r < R) (hxy : (riemannianEDistOf g x y).toReal ≤ r)
    {S : Set M} (hS : MeasurableSet S) (hSr : S ⊆ riemannianBallOf g x r) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
    let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
    IntegrableOn ((Subtype.val : U → M).extend
      (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U D)) 0) S
      (riemannianVolumeMeasure I M g) ∧
    (∫ q in S, ((Subtype.val : U → M).extend
      (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U D)) 0) q
        ∂riemannianVolumeMeasure I M g) ≤
      4 * intrinsicRadialEnergy hu x r + 4 * intrinsicRadialEnergy hu y (2 * r) +
      2 * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 6 *
        ∫ q in S, ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu
  let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
  let fx := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2
  let fy := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2
  let Yx := gradFun g fx
  let Yy := gradFun g fy
  let Z := fun q => Yx q - Yy q - D q
  have hr : 0 ≤ r := ENNReal.toReal_nonneg.trans hxy
  have hrR : r < R := lt_of_le_of_lt (by linarith : r ≤ 2 * r) hwindow
  have hSc : S ⊆ riemannianClosedBallOf g x r :=
    fun q hq => (show riemannianEDistOf g x q ≤ ENNReal.ofReal r from (hSr hq).le)
  have hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R) := by
    rw [← hsrc, ← hΦ]
    exact Φ.injOn
  have hs : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hfx := contMDiffOn_squaredDistance_of_isCompact_closedBall g x hR hcompactx
    hs ((injOn_framedExpMap_iff g x R).mp hinjx) hsecx
  have hfy := contMDiffOn_squaredDistance_of_isCompact_closedBall g y hR hcompacty
    hs ((injOn_framedExpMap_iff g y R).mp hinjy) hsecy
  have ho (z : M) : IsOpen (riemannianBallOf g z R) :=
    isOpen_lt (continuous_riemannianEDist g z) continuous_const
  have hc (z : M) (hz : IsCompact (riemannianClosedBallOf g z R)) {s : ℝ}
      (hsR : s < R) : IsCompact (riemannianClosedBallOf g z s) :=
    hz.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g z s)
      (riemannianClosedBallOf_mono g z hsR.le)
  have hsub (z : M) {s : ℝ} (hsR : s < R) :
      riemannianClosedBallOf g z s ⊆ riemannianBallOf g z R :=
    fun _ hq => hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hsR)
  let edensity (X : (q : M) → TangentSpace I q) :=
    (Subtype.val : U → M).extend
      (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U X)) 0
  have hnonneg (X : (q : M) → TangentSpace I q) (q : M) : 0 ≤ edensity X q := by
    by_cases hq : ∃ z : U, z.val = q
    · obtain ⟨z, rfl⟩ := hq
      simpa only [edensity, Subtype.val_injective.extend_apply] using
        weakIntrinsicDirectionalEnergyDensity_nonneg hu (restrictOpenTangentField U X) z
    · simp only [edensity, Function.extend_apply' _ _ _ hq, Pi.zero_apply, le_refl]
  have hi (z : U) (hz : IsCompact (riemannianClosedBallOf g z.val R))
      (hUz : riemannianBallOf g z.val R ⊆ U)
      (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g z.val q).toReal ^ 2)
        (riemannianBallOf g z.val R)) {s : ℝ} (hsR : s < R) :
      IntegrableOn (edensity (gradFun g
        (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g z.val q).toReal ^ 2)))
        (riemannianBallOf g z.val s) (riemannianVolumeMeasure I M g) := by
    have hg : ContMDiffOn I I.tangent ∞ (fun q =>
        (⟨q, gradFun g (fun a => (1 / 2 : ℝ) *
          (riemannianEDistOf g z.val a).toReal ^ 2) q⟩ : TangentBundle I M))
        (riemannianBallOf g z.val R) := by
      intro q hq
      exact (gradientFun_contMDiffAt g (hf.contMDiffAt ((ho z.val).mem_nhds hq))).contMDiffWithinAt
    exact integrableOn_directional_energy_restrictOpen g U _ (hc z.val hz hsR)
      ((hsub z.val hsR).trans hUz) (ho z.val) (hsub z.val hsR) hg
      (isOpen_lt (continuous_riemannianEDist g z.val) continuous_const).measurableSet
      (fun q hq => (show riemannianEDistOf g z.val q ≤ ENNReal.ofReal s from hq.le)) hu
  have hix := hi x hcompactx hballx hfx hrR
  have hiy := hi y hcompacty hbally hfy hwindow
  have hSy : S ⊆ riemannianBallOf g y (2 * r) := by
    intro q hq
    have hxy' : riemannianEDistOf g x y ≤ ENNReal.ofReal r :=
      (ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top g x y) ENNReal.ofReal_ne_top).mp
        (by simpa only [ENNReal.toReal_ofReal hr] using hxy)
    calc riemannianEDistOf g y q
        ≤ riemannianEDistOf g x y + riemannianEDistOf g x q := by
          simpa only [riemannianEDistOf_comm g y x] using riemannianEDistOf_triangle g y x q
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add_of_le_of_lt (riemannianEDistOf_ne_top g x y) hxy' (hSr hq)
      _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr hr]; congr 1; ring
  obtain ⟨hD, _⟩ := framed_inverse_direction_squaredDistance_comparison
    g x y hR hcompactx hcompacty hsmall hinjy hsecx hsecy Φ hsrc htgt hΦ hwindow hxy
  have hid := integrableOn_directional_energy_restrictOpen g U D
    (hc x.val hcompactx hrR) ((hsub x.val hrR).trans hballx)
    (ho x.val) (hsub x.val hrR) hD hS hSc hu
  obtain ⟨hiz, hb⟩ := intrinsic_movingCenter_error_energy_bound_restrictOpen
    g x.val y.val hR hcompactx hcompacty hsmall hinjy hsecx hsecy
      Φ hsrc htgt hΦ U hwindow hxy ((hsub x.val hrR).trans hballx) hS hSc hu
  have hixS := hix.mono_set hSr
  have hiyS := hiy.mono_set hSy
  have hbx : (∫ q in S, edensity Yx q ∂riemannianVolumeMeasure I M g) ≤
      intrinsicRadialEnergy hu x r := by
    have hh := setIntegral_mono_set hix (Eventually.of_forall (hnonneg Yx))
      (Eventually.of_forall fun _ hq => hSr hq)
    exact hh.trans_eq (integral_gradient_direction_restrictOpen_eq_intrinsicRadialEnergy
      g U x hrR.le hballx hfx hu)
  have hby : (∫ q in S, edensity Yy q ∂riemannianVolumeMeasure I M g) ≤
      intrinsicRadialEnergy hu y (2 * r) := by
    have hh := setIntegral_mono_set hiy (Eventually.of_forall (hnonneg Yy))
      (Eventually.of_forall fun _ hq => hSy hq)
    exact hh.trans_eq (integral_gradient_direction_restrictOpen_eq_intrinsicRadialEnergy
      g U y hwindow.le hbally hfy hu)
  have hSU : S ⊆ U := hSr.trans ((riemannianBallOf_mono g x.val hrR.le).trans hballx)
  have h3 : ∀ q ∈ S, edensity D q ≤ 4 * edensity Yx q +
      4 * edensity Yy q + 2 * edensity Z q := by
    intro q hq
    let z : U := ⟨q, hSU hq⟩
    change edensity D z.val ≤ 4 * edensity Yx z.val +
      4 * edensity Yy z.val + 2 * edensity Z z.val
    dsimp only [edensity]
    simp only [Subtype.val_injective.extend_apply]
    have hh := weakIntrinsicDirectionalEnergyDensity_le_four_add_two hu
      (restrictOpenTangentField U D) (restrictOpenTangentField U Yx)
      (restrictOpenTangentField U Yy) z
    simpa only [weakIntrinsicDirectionalEnergyDensity, restrictOpenTangentField_apply, Z] using! hh
  refine ⟨hid, ?_⟩
  have hsum := setIntegral_mono_on hid
    (((hixS.const_mul 4).add (hiyS.const_mul 4)).add (hiz.const_mul 2)) hS h3
  change (∫ q in S, edensity D q ∂riemannianVolumeMeasure I M g) ≤
    ∫ q in S, (4 * edensity Yx q + 4 * edensity Yy q + 2 * edensity Z q)
      ∂riemannianVolumeMeasure I M g at hsum
  erw [integral_add ((hixS.const_mul 4).add (hiyS.const_mul 4)) (hiz.const_mul 2),
    integral_add (hixS.const_mul 4) (hiyS.const_mul 4), integral_const_mul,
    integral_const_mul, integral_const_mul] at hsum
  dsimp only [edensity, D, Yx, Yy, fx, fy, Z] at *
  nlinarith


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
