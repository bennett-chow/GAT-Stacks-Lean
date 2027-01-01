/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageGraphLipschitz
import HarmonicMaps.Geometry.Riemannian.SphericalImage
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageGraphTangentVolume
import HarmonicMaps.Geometry.NormalGraphTangent
import DifferentialGeometry.Geometry.Metric.SmoothMapLipschitz
import HarmonicMaps.MeasureTheory.SphericalImage
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance

/-! # Sharp spherical image bound for the actual intrinsic graph update

One coarse transport family and the literal full update work for every
later parameter subset. The original-distance Lipschitz producer and
sharp geodesic-ball image bound are reused without an area-formula premise.
The conclusion concerns parameter mass, not recursive old-image mass.

Source: Chow--Jiang--Naber, Chapter6, c:reifenberg:intrinsic_graph_spherical_image,
working revision V198.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric EuclideanGeometry MeasureTheory
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every subset of the actual intrinsic graph's convex parameter patch has
its sharp Haar-normalized spherical image bound for the original metric. The
same coarse transports and literal full update work for every later subset. -/
theorem exists_retained_intrinsic_average_graph_spherical_image_bound
    {α : Type*} (J : Finset α)
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
        Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} →
      Φ.target = {c | c.1 ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g c.1 c.2 < ENNReal.ofReal (4 * ρ)} →
      (∀ v ∈ Φ.source, Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ c ∈ Φ.target,
        (⟨c.1, L c.1 c.2⟩ : TangentBundle I M) = Φ.symm c) →
      ∀ b ∈ riemannianBallOf g p (3 / 4), ∀ xi : α → M,
      (∀ i ∈ J, xi i ∈ riemannianClosedBallOf g b (ρ / 4)) →
      ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      ∀ Fi : α → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        Fb.source = ball (0 : E) (2 * ρ) →
        Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
        (∀ i ∈ J, (Fi i).source = ball (0 : E) (2 * ρ) ∧
          (Fi i).target = riemannianBallOf g (xi i) (2 * ρ) ∧
          (Fi i).toFun = framedExpMap g (xi i)) →
        let a : α → E := fun i => Fb.symm (xi i)
        let T := fun i => Fb.trans (Fi i).symm
        ∃ A : α → E ≃ₗᵢ[ℝ] E,
          (∀ i, i ∉ J → A i = LinearIsometryEquiv.refl ℝ E) ∧
          (∀ i ∈ J,
            (∀ w : E,
              ∃ W : ∀ t : ℝ, TangentSpace I
                  (radialCurve (I := I) g b (normalFrame g b (a i)) t),
                (W 0 : E) = normalFrame g b w ∧
                (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
                  (chartRepAt (I := I)
                    (radialCurve (I := I) g b (normalFrame g b (a i))) W t) t) ∧
                (∀ t ∈ Icc (0 : ℝ) 1,
                  covDerivAlong (I := I) g
                    (radialCurve (I := I) g b (normalFrame g b (a i))) W t = 0) ∧
                (W 1 : E) = normalFrame g (xi i) (A i w)) ∧
            ‖a i‖ = (riemannianEDistOf g b (xi i)).toReal ∧
            a i ∈ (T i).source ∧ T i (a i) = 0) ∧
          ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
          ∀ (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)],
          ∀ (φ : α → M → ℝ) (M₀ : ℝ),
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ J, φ i x • L x (P i x)
          let Q : M → M := fun x => expMap (I := I) g x (V x)
          let ell : α → E → E :=
            fun i w => a i + (A i).symm (piL i (A i (w - a i)))
          ∀ (Horz : Submodule ℝ E) [MeasurableSpace Horz] [BorelSpace Horz]
            (μ : Measure Horz) [Measure.IsAddHaarMeasure μ]
            (q₀ : E) (u : Horz → Horzᗮ) (U : Set Horz) (γ ε : ℝ),
          let R : Horz → E := fun v => q₀ + (v : E) + (u v : E)
          IsOpen U → Convex ℝ U → ContDiffOn ℝ 1 u U → 0 ≤ γ → 0 ≤ ε →
          (∀ h ∈ U, R h ∈ closedBall (0 : E) s) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb (R h))) →
          (∀ h ∈ U, ∀ i ∈ J, 0 ≤ φ i (Fb (R h))) →
          (∀ h ∈ U, ∑ i ∈ J, φ i (Fb (R h)) ≤ 1) →
          (∀ h ∈ U, s * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (Fb w)) (R h)‖) ≤ M₀) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) →
            let F := (A i).symm.toAffineIsometryEquiv.trans
              (AffineIsometryEquiv.constVAdd ℝ E (a i))
            ‖Horz.starProjection -
              ((planes i).map F.toAffineIsometry.toAffineMap).direction.starProjection‖ ≤ γ) →
          (∀ h ∈ U, ∀ i ∈ J, Fb (R h) ∈ tsupport (φ i) → ‖ell i q₀ - q₀‖ ≤ γ * s) →
          (∀ h ∈ U, ‖h‖ ≤ s) → (∀ h ∈ U, ‖u h‖ ≤ ε * s) →
          (∀ h ∈ U, ‖fderiv ℝ u h‖ ≤ ε) →
          let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
          let η := ε + γ + γ ^ 2 * ε +
            M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
          let omega : ℝ := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
            300000 * (1 + M₀) * K ^ 2 * s ^ 2
          omega ≤ 1 →
          let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
          let Lip := (1 + δ) * (1 + omega) * Real.sqrt (1 + ε ^ 2)
          ContMDiffOn 𝓘(ℝ, Horz) I 1 (fun h => Q (Fb (R h))) U ∧
            (∀ h ∈ U, Q (Fb (R h)) ∈ Fb.target ∧
              riemannianEDistOf g (Fb (R h)) (Q (Fb (R h))) ≤ ENNReal.ofReal (10 * s)) ∧
            (∀ h ∈ U, ∀ k ∈ U,
              riemannianEDistOf g (Q (Fb (R h))) (Q (Fb (R k))) ≤
                ENNReal.ofReal (Lip * dist h k)) ∧
            ∀ S ⊆ U,
              (⨆ (d : ℝ) (_ : 0 < d),
                ⨅ (Jc : Set ℕ) (x : Jc → M) (r : Jc → ℝ) (_ : ∀ i, 0 < r i)
                  (_ : ∀ i, r i ≤ d)
                  (_ : (fun h => Q (Fb (R h))) '' S ⊆
                    ⋃ i, riemannianBallOf g (x i) (r i)),
                      ∑' i, ENNReal.ofReal (r i) ^ Module.finrank ℝ Horz) ≤
                ENNReal.ofReal Lip ^ Module.finrank ℝ Horz *
                  (μ S / μ (ball (0 : Horz) 1)) := by
  classical
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hsrc htgt hFb hFi
  obtain ⟨A, hAoutside, hprovenance, hpoint⟩ :=
    exists_retained_intrinsic_average_graph_riemannian_lipschitz
      J g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb xi hnear Fb Fi hsrc htgt hFb hFi
  refine ⟨A, hAoutside, hprovenance, ?_⟩
  intro s hs hsρ planes hplanes φ M₀ Horz instMeas instBorel μ hμ q₀ u U γ ε
  let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
  let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let R : Horz → E := fun v => q₀ + (v : E) + (u v : E)
  intro hU hconv hu hγ hε hz hclose hoff hφ ha hsum hcut hgap hres hh hheight hslope
  let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
  let η := ε + γ + γ ^ 2 * ε + M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
  let omega : ℝ := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 + 300000 * (1 + M₀) * K ^ 2 * s ^ 2
  let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
  let Lip := (1 + δ) * (1 + omega) * Real.sqrt (1 + ε ^ 2)
  intro hsmall
  obtain ⟨hF, hout, hlip⟩ :=
    hpoint s hs hsρ planes φ M₀ Horz q₀ u U γ ε hU hconv hu hγ hε hz
      hclose hoff hφ ha hsum hcut hgap hres hh hheight hslope hsmall
  refine ⟨hF, hout, hlip, ?_⟩
  intro S hS
  apply riemannian_spherical_image_le_of_edist_le g μ
    (S := S) (f := fun h => Q (Fb (R h))) (K := Real.toNNReal Lip)
  intro h hhS k hkS
  exact (hlip h (hS hhS) k (hS hkS)).trans
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Lip) dist_nonneg))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
