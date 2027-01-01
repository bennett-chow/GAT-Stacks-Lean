/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.GraphTangentComparison
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageGraphTangentVolume
import HarmonicMaps.Geometry.Riemannian.FramedExponentialNormBounds

/-! # Physical differential control of the same retained intrinsic update

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric EuclideanGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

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
/-- One coarse family supplies actual physical C1 and immersion data and the
exact original-metric tangent ratio for every admissible fine graph query.
The same primary retains all earlier domain, displacement and local chord
outputs, so its local-distance compatibility theorem is a pure projection. -/
theorem exists_retained_intrinsic_average_graph_physical_tangent_bounds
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
          ∀ (Horz : Submodule ℝ E) (q₀ : E) (u : Horz → Horzᗮ) (h : Horz) (γ ε : ℝ),
          let R : Horz → E := fun v => q₀ + (v : E) + (u v : E)
          let z := R h
          ContDiffAt ℝ 1 u h → 0 ≤ γ → 0 ≤ ε → z ∈ closedBall (0 : E) s →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb z)) →
          (∀ i ∈ J, 0 ≤ φ i (Fb z)) →
          (∑ i ∈ J, φ i (Fb z) ≤ 1) →
          s * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖) ≤ M₀ →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            let F := (A i).symm.toAffineIsometryEquiv.trans
              (AffineIsometryEquiv.constVAdd ℝ E (a i))
            ‖Horz.starProjection -
              ((planes i).map F.toAffineIsometry.toAffineMap).direction.starProjection‖ ≤ γ) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) → ‖ell i q₀ - q₀‖ ≤ γ * s) →
          ‖h‖ ≤ s → ‖u h‖ ≤ ε * s → ‖fderiv ℝ u h‖ ≤ ε →
          let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
          let η := ε + γ + γ ^ 2 * ε +
            M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
          let omega := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
            300000 * (1 + M₀) * K ^ 2 * s ^ 2
          omega ≤ 1 →
          let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
          let F : Horz → M := fun x => Fb (R x)
          let G : Horz → M := fun x => Q (Fb (R x))
          let Λ := (1 + δ) * (1 + omega) / (1 - δ)
          0 ≤ δ ∧ δ ≤ 1 / 10240 ∧ 0 ≤ omega ∧
            z ∈ Fb.source ∧ ContMDiffAt I I 1 Q (Fb z) ∧ Q (Fb z) ∈ Fb.target ∧
            riemannianEDistOf g (Fb z) (Q (Fb z)) ≤ ENNReal.ofReal (10 * s) ∧
            ContMDiffAt 𝓘(ℝ, Horz) I 1 F h ∧
            ContMDiffAt 𝓘(ℝ, Horz) I 1 G h ∧
            Function.Injective (mfderiv 𝓘(ℝ, Horz) I F h) ∧
            (∀ v : Horz,
              Real.sqrt (g.inner (G h) (mfderiv 𝓘(ℝ, Horz) I G h v)
                (mfderiv 𝓘(ℝ, Horz) I G h v)) ≤
              Λ * Real.sqrt (g.inner (F h) (mfderiv 𝓘(ℝ, Horz) I F h v)
                (mfderiv 𝓘(ℝ, Horz) I F h v))) ∧
            ∀ (κ : ℝ≥0), (1 + δ) * (1 + omega) / (1 - δ) < (κ : ℝ) →
            ∀ W : Set Horz, W ∈ 𝓝 h →
            ∃ U : Set Horz, IsOpen U ∧ h ∈ U ∧ U ⊆ W ∧
              (∀ x ∈ U, R x ∈ Fb.source ∧ Q (Fb (R x)) ∈ Fb.target) ∧
              ∀ x ∈ U, ∀ y ∈ U,
                riemannianEDistOf g (Q (Fb (R x))) (Q (Fb (R y))) ≤
                  (κ : ℝ≥0∞) * riemannianEDistOf g (Fb (R x)) (Fb (R y)) := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hsrc htgt hFb hFi
  let a : α → E := fun i => Fb.symm (xi i)
  obtain ⟨A, hAoutside, hprovenance, hpoint⟩ :=
    exists_retained_intrinsic_average_graph_tangent_normDet_bounds
      J g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb xi hnear Fb Fi hsrc htgt hFb hFi
  refine ⟨A, hAoutside, hprovenance, ?_⟩
  intro s hs hsρ planes hplanes φ M₀
  let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
  let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  intro Horz q₀ u h γ ε
  let R : Horz → E := fun v => q₀ + (v : E) + (u v : E)
  let z := R h
  intro hu hγ hε hz hclose hoff hφ ha hsum hcut hgap hres hh hheight hslope
  let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
  let η := ε + γ + γ ^ 2 * ε + M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
  let omega := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
    300000 * (1 + M₀) * K ^ 2 * s ^ 2
  let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
  intro hsmall
  change omega ≤ 1 at hsmall
  obtain ⟨_, hzFb, hQ, hmove, _, _, htargetQ, _, _, hz12, hS12, _, hchain, hlength, _⟩ :=
    hpoint s hs hsρ planes φ M₀ Horz q₀ u h γ ε
      (hu.differentiableAt one_ne_zero) hγ hε hz hclose hoff hφ ha hsum hcut
      hgap hres hh hheight hslope hsmall
  have hM : 0 ≤ M₀ :=
    (mul_nonneg hs.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans hcut
  have homega : 0 ≤ omega := by dsimp only [omega, c, η]; positivity
  obtain ⟨hδ, hδbound, hmetric⟩ :=
    retained_normal_chart_metric_bounds_on_twelve_ball
      g p hK hs hsρ hsec b hb Fb hsrc hFb
  change 0 ≤ δ at hδ
  change δ ≤ 1 / 10240 at hδbound
  have hδone : δ < 1 := lt_of_le_of_lt hδbound (by norm_num)
  obtain ⟨hF, hG, hFinj, hphysical⟩ :=
    Geometry.Metric.graph_immersion_and_physical_tangent_bound
      g Fb Q Horz q₀ u h hu hzFb hQ htargetQ hchain δ omega hδ hδone homega hlength
      (fun v => (hmetric z hz12 v).1) (fun v => (hmetric (Sb z) hS12 v).2)
  refine ⟨hδ, hδbound, homega, hzFb, hQ, htargetQ, hmove,
    hF, hG, hFinj, hphysical, ?_⟩
  intro κ hκ W hW
  let Λ : ℝ := (1 + δ) * (1 + omega) / (1 - δ)
  have hΛ : 0 ≤ Λ := div_nonneg (by positivity) (sub_pos.mpr hδone).le
  let Λn : ℝ≥0 := ⟨Λ, hΛ⟩
  have hΛκ : Λn < κ := hκ
  obtain ⟨U₀, hU₀, hhU₀, hdist⟩ :=
    Geometry.Metric.exists_open_riemannianEDistOf_le_of_tangent_bound
      g hF hG hFinj hΛκ hphysical
  let G : Horz → M := fun x => Q (Fb (R x))
  have hR : ContDiffAt ℝ 1 R h :=
    (contDiffAt_const.add Horz.subtypeL.contDiff.contDiffAt).add
      (Horzᗮ.subtypeL.contDiff.contDiffAt.comp h hu)
  have hnear : U₀ ∩ (W ∩ (R ⁻¹' Fb.source ∩ G ⁻¹' Fb.target)) ∈ 𝓝 h :=
    inter_mem (hU₀.mem_nhds hhU₀) (inter_mem hW
      (inter_mem (hR.continuousAt.preimage_mem_nhds (Fb.open_source.mem_nhds hzFb))
        (hG.continuousAt.preimage_mem_nhds (Fb.open_target.mem_nhds htargetQ))))
  obtain ⟨U, hUsub, hUopen, hhU⟩ := _root_.mem_nhds_iff.mp hnear
  refine ⟨U, hUopen, hhU, fun x hx => (hUsub hx).2.1,
    fun x hx => (hUsub hx).2.2, ?_⟩
  intro x hx y hy
  exact hdist x (hUsub hx).1 y (hUsub hy).1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Compatibility projection retaining the exact former local-distance
interface and the same coarse transport family and full intrinsic update. -/
theorem exists_retained_intrinsic_average_graph_local_distance_comparison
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
          ∀ (Horz : Submodule ℝ E) (q₀ : E) (u : Horz → Horzᗮ) (h : Horz) (γ ε : ℝ),
          let R : Horz → E := fun v => q₀ + (v : E) + (u v : E)
          let z := R h
          ContDiffAt ℝ 1 u h → 0 ≤ γ → 0 ≤ ε → z ∈ closedBall (0 : E) s →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb z)) →
          (∀ i ∈ J, 0 ≤ φ i (Fb z)) →
          (∑ i ∈ J, φ i (Fb z) ≤ 1) →
          s * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖) ≤ M₀ →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            let F := (A i).symm.toAffineIsometryEquiv.trans
              (AffineIsometryEquiv.constVAdd ℝ E (a i))
            ‖Horz.starProjection -
              ((planes i).map F.toAffineIsometry.toAffineMap).direction.starProjection‖ ≤ γ) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) → ‖ell i q₀ - q₀‖ ≤ γ * s) →
          ‖h‖ ≤ s → ‖u h‖ ≤ ε * s → ‖fderiv ℝ u h‖ ≤ ε →
          let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
          let η := ε + γ + γ ^ 2 * ε +
            M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
          let omega := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
            300000 * (1 + M₀) * K ^ 2 * s ^ 2
          omega ≤ 1 →
          let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
          0 ≤ δ ∧ δ ≤ 1 / 10240 ∧ 0 ≤ omega ∧
            z ∈ Fb.source ∧ ContMDiffAt I I 1 Q (Fb z) ∧ Q (Fb z) ∈ Fb.target ∧
            riemannianEDistOf g (Fb z) (Q (Fb z)) ≤ ENNReal.ofReal (10 * s) ∧
            ∀ (κ : ℝ≥0), (1 + δ) * (1 + omega) / (1 - δ) < (κ : ℝ) →
            ∀ W : Set Horz, W ∈ 𝓝 h →
            ∃ U : Set Horz, IsOpen U ∧ h ∈ U ∧ U ⊆ W ∧
              (∀ x ∈ U, R x ∈ Fb.source ∧ Q (Fb (R x)) ∈ Fb.target) ∧
              ∀ x ∈ U, ∀ y ∈ U,
                riemannianEDistOf g (Q (Fb (R x))) (Q (Fb (R y))) ≤
                  (κ : ℝ≥0∞) * riemannianEDistOf g (Fb (R x)) (Fb (R y)) := by
  classical
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hsrc htgt hFb hFi
  obtain ⟨A, hAoutside, hprovenance, hpoint⟩ :=
    exists_retained_intrinsic_average_graph_physical_tangent_bounds
      J g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb xi hnear Fb Fi hsrc htgt hFb hFi
  refine ⟨A, hAoutside, hprovenance, ?_⟩
  intro s hs hsρ planes hplanes φ M₀ Horz q₀ u h γ ε hu hγ hε hz hclose hoff hφ ha hsum
    hcut hgap hres hh hheight hslope hsmall
  obtain ⟨hδ, hδbound, homega, hzFb, hQ, htargetQ, hmove,
      _hF, _hG, _hFinj, _hphysical, hdist⟩ :=
    hpoint s hs hsρ planes φ M₀ Horz q₀ u h γ ε hu hγ hε hz hclose hoff hφ ha hsum
      hcut hgap hres hh hheight hslope hsmall
  exact ⟨hδ, hδbound, homega, hzFb, hQ, htargetQ, hmove, hdist⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
