/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageGraphTangentVolume
import HarmonicMaps.Geometry.NormalGraphTangent
import DifferentialGeometry.Geometry.Metric.SmoothMapLipschitz

/-! # Original-distance Lipschitz bound for the actual intrinsic graph update

The actual tangent-vector estimate, orthogonality and one output-chart
metric bound control speed on a convex parameter patch. Segment length
gives the original-distance bound, preserving one coarse transport family
before all fine data and the same full intrinsic update.

Source: Chow--Jiang--Naber, Chapter6, c:reifenberg:intrinsic_graph_spherical_image,
working revision V198.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric EuclideanGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature

private theorem norm_fderiv_normalGraph_le_sqrt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Submodule ℝ E) (q : E) {u : P → Pᗮ} {h : P} {ε : ℝ}
    (hu : DifferentiableAt ℝ u h) (hε : 0 ≤ ε) (hslope : ‖fderiv ℝ u h‖ ≤ ε)
    (v : P) :
    ‖fderiv ℝ (fun x : P => q + (x : E) + (u x : E)) h v‖ ≤
      Real.sqrt (1 + ε ^ 2) * ‖v‖ := by
  rw [(P.hasFDerivAt_normalGraph q hu).fderiv]
  change ‖(v : E) + (fderiv ℝ u h v : E)‖ ≤ _
  have hi : inner ℝ (v : E) (fderiv ℝ u h v : E) = 0 :=
    P.inner_right_of_mem_orthogonal v.property (fderiv ℝ u h v).property
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real hi
  simp only [Submodule.norm_coe] at hpy
  have hn : ‖fderiv ℝ u h v‖ ≤ ε * ‖v‖ :=
    ((fderiv ℝ u h).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hslope (norm_nonneg v))
  have hsq : ‖fderiv ℝ u h v‖ ^ 2 ≤ ε ^ 2 * ‖v‖ ^ 2 := by
    calc
      _ ≤ (ε * ‖v‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mpr hn
      _ = _ := mul_pow _ _ _
  have hroot : (Real.sqrt (1 + ε ^ 2) * ‖v‖) ^ 2 =
      (1 + ε ^ 2) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + ε ^ 2)]
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem retained_normal_chart_sqrt_mfderiv_upper
    (g : SmoothRiemannianMetric I M) (p : M) {K ι s : ℝ}
    (hK : 0 ≤ K) (hs : 0 < s)
    (hsρ : 48 * s ≤ min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K))))
    (hsec : ∀ x ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I x,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K ^ 2)
    (b : M) (hb : b ∈ riemannianBallOf g p (3 / 4))
    (Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Fb.source = ball (0 : E)
      (2 * min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))))
    (hFb : Fb.toFun = framedExpMap g b) :
    ∀ w ∈ ball (0 : E) (12 * s), ∀ v : E,
      Real.sqrt (g.inner (Fb w) (mfderiv 𝓘(ℝ, E) I Fb w v)
        (mfderiv 𝓘(ℝ, E) I Fb w v)) ≤
        (1 + (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)) * ‖v‖ := by
  intro w hw v
  exact ((retained_normal_chart_metric_bounds_on_twelve_ball
    g p hK hs hsρ hsec b hb Fb hsrc hFb).2.2 w hw v).2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The literal intrinsic update of a C¹ normal graph is Lipschitz for the
original Riemannian extended distance. The same coarse transports precede all
fine data; the speed is derived from the actual tangent-vector bound. -/
theorem exists_retained_intrinsic_average_graph_riemannian_lipschitz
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
          ∀ (Horz : Submodule ℝ E) (q₀ : E) (u : Horz → Horzᗮ)
            (U : Set Horz) (γ ε : ℝ),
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
            ∀ h ∈ U, ∀ k ∈ U,
              riemannianEDistOf g (Q (Fb (R h))) (Q (Fb (R k))) ≤
                ENNReal.ofReal (Lip * dist h k) := by
  classical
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
  intro Horz q₀ u U γ ε
  let R : Horz → E := fun v => q₀ + (v : E) + (u v : E)
  intro hU hconv hu hγ hε hz hclose hoff hφ ha hsum hcut hgap hres hh hheight hslope
  let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
  let η := ε + γ + γ ^ 2 * ε + M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
  let omega : ℝ := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 + 300000 * (1 + M₀) * K ^ 2 * s ^ 2
  let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
  let Lip := (1 + δ) * (1 + omega) * Real.sqrt (1 + ε ^ 2)
  intro hsmall
  change omega ≤ 1 at hsmall
  let F : Horz → M := fun h => Q (Fb (R h))
  have huAt (h : Horz) (hhU : h ∈ U) : ContDiffAt ℝ 1 u h :=
    hu.contDiffAt (hU.mem_nhds hhU)
  have hR (h : Horz) (hhU : h ∈ U) : ContDiffAt ℝ 1 R h :=
    (contDiffAt_const.add Horz.subtypeL.contDiff.contDiffAt).add
      (Horzᗮ.subtypeL.contDiff.contDiffAt.comp h (huAt h hhU))
  have hdata (h : Horz) (hhU : h ∈ U) :=
    hpoint s hs hsρ planes φ M₀ Horz q₀ u h γ ε
      ((huAt h hhU).differentiableAt (by norm_num)) hγ hε (hz h hhU)
      (hclose h hhU) (hoff h hhU) (hφ h hhU) (ha h hhU) (hsum h hhU)
      (hcut h hhU) (hgap h hhU) (hres h hhU) (hh h hhU)
      (hheight h hhU) (hslope h hhU) hsmall
  have hFAt (h : Horz) (hhU : h ∈ U) : ContMDiffAt 𝓘(ℝ, Horz) I 1 F h := by
    obtain ⟨_, hzFb, hQ, _⟩ := hdata h hhU
    have hchart : ContMDiffAt 𝓘(ℝ, E) I 1 Fb (R h) :=
      (Fb.contMDiffOn.contMDiffAt (Fb.open_source.mem_nhds hzFb)).of_le (by norm_num)
    exact (hQ.comp (R h) hchart).comp h (hR h hhU).contMDiffAt
  have hF : ContMDiffOn 𝓘(ℝ, Horz) I 1 F U :=
    fun h hhU => (hFAt h hhU).contMDiffWithinAt
  have hout (h : Horz) (hhU : h ∈ U) : Q (Fb (R h)) ∈ Fb.target ∧
      riemannianEDistOf g (Fb (R h)) (Q (Fb (R h))) ≤ ENNReal.ofReal (10 * s) := by
    obtain ⟨_, _, _, hmove, _, _, htargetQ, _⟩ := hdata h hhU
    exact ⟨htargetQ, hmove⟩
  have hmetric := retained_normal_chart_sqrt_mfderiv_upper
    g p hK hs hsρ hsec b hb Fb hsrc hFb
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hphysical (h : Horz) (hhU : h ∈ U) (v : Horz) :
      Real.sqrt (g.inner (F h) (mfderiv 𝓘(ℝ, Horz) I F h v)
        (mfderiv 𝓘(ℝ, Horz) I F h v)) ≤ Lip * ‖v‖ := by
    obtain ⟨_, hzFb, hQ, _, _, _, _, houtput, _, _, hS12, _, hchain, hlength, _⟩ :=
      hdata h hhU
    have hM : 0 ≤ M₀ :=
      (mul_nonneg hs.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (hcut h hhU)
    have hω : 0 ≤ omega := by dsimp only [omega, c, η]; positivity
    have hchart : ContMDiffAt 𝓘(ℝ, E) I 1 Fb (R h) :=
      (Fb.contMDiffOn.contMDiffAt (Fb.open_source.mem_nhds hzFb)).of_le (by norm_num)
    have hQFb : ContMDiffAt 𝓘(ℝ, E) I 1 (fun w => Q (Fb w)) (R h) :=
      hQ.comp (R h) hchart
    have hc₁ := mfderiv_comp_apply h
      (hQFb.mdifferentiableAt (by norm_num))
      ((hR h hhU).contMDiffAt.mdifferentiableAt (by norm_num)) v
    rw [mfderiv_eq_fderiv] at hc₁
    have hc₂ := mfderiv_comp_apply (R h)
      (hQ.mdifferentiableAt (by norm_num))
      (hchart.mdifferentiableAt (by norm_num)) (fderiv ℝ R h v)
    have hactual : (mfderiv 𝓘(ℝ, Horz) I F h v : E) =
        mfderiv 𝓘(ℝ, E) I Fb (Sb (R h))
          (fderiv ℝ Sb (R h) (fderiv ℝ R h v)) :=
      hc₁.trans (hc₂.trans (hchain (fderiv ℝ R h v)).symm)
    let Tang := LinearMap.range (fderiv ℝ R h).toLinearMap
    let tv : Tang := ⟨fderiv ℝ R h v, ⟨v, rfl⟩⟩
    have hcoord : ‖fderiv ℝ Sb (R h) (fderiv ℝ R h v)‖ ≤
        (1 + omega) * ‖fderiv ℝ R h v‖ := by
      have hbnd := (abs_le.mp (hlength tv)).2
      change ‖fderiv ℝ Sb (R h) (fderiv ℝ R h v)‖ - ‖fderiv ℝ R h v‖ ≤
        omega * ‖fderiv ℝ R h v‖ at hbnd
      linarith
    have hgraph : ‖fderiv ℝ R h v‖ ≤ Real.sqrt (1 + ε ^ 2) * ‖v‖ :=
      norm_fderiv_normalGraph_le_sqrt Horz q₀
        ((huAt h hhU).differentiableAt (by norm_num)) hε (hslope h hhU) v
    have hm := hmetric (Sb (R h)) hS12 (fderiv ℝ Sb (R h) (fderiv ℝ R h v))
    let G : M → E → E → ℝ := fun x v w => g.inner x v w
    change Real.sqrt (G (Fb (Sb (R h)))
      (mfderiv 𝓘(ℝ, E) I Fb (Sb (R h)) (fderiv ℝ Sb (R h) (fderiv ℝ R h v)))
      (mfderiv 𝓘(ℝ, E) I Fb (Sb (R h)) (fderiv ℝ Sb (R h) (fderiv ℝ R h v)))) ≤
        (1 + δ) * ‖fderiv ℝ Sb (R h) (fderiv ℝ R h v)‖ at hm
    change Real.sqrt (G (F h) (mfderiv 𝓘(ℝ, Horz) I F h v)
      (mfderiv 𝓘(ℝ, Horz) I F h v)) ≤ _
    change Fb (Sb (R h)) = F h at houtput
    have hinner : G (Fb (Sb (R h)))
        (mfderiv 𝓘(ℝ, E) I Fb (Sb (R h)) (fderiv ℝ Sb (R h) (fderiv ℝ R h v)))
        (mfderiv 𝓘(ℝ, E) I Fb (Sb (R h)) (fderiv ℝ Sb (R h) (fderiv ℝ R h v))) =
        G (F h) (mfderiv 𝓘(ℝ, Horz) I F h v) (mfderiv 𝓘(ℝ, Horz) I F h v) := by
      calc
        _ = G (Fb (Sb (R h)))
            (mfderiv 𝓘(ℝ, Horz) I F h v) (mfderiv 𝓘(ℝ, Horz) I F h v) :=
          congrArg (fun w : E => G (Fb (Sb (R h))) w w) hactual.symm
        _ = _ := congrArg (fun x : M => G x
          (mfderiv 𝓘(ℝ, Horz) I F h v) (mfderiv 𝓘(ℝ, Horz) I F h v)) houtput
    calc
      _ = Real.sqrt (G (Fb (Sb (R h)))
          (mfderiv 𝓘(ℝ, E) I Fb (Sb (R h)) (fderiv ℝ Sb (R h) (fderiv ℝ R h v)))
          (mfderiv 𝓘(ℝ, E) I Fb (Sb (R h)) (fderiv ℝ Sb (R h) (fderiv ℝ R h v)))) :=
        (congrArg Real.sqrt hinner).symm
      _ ≤ (1 + δ) * ‖fderiv ℝ Sb (R h) (fderiv ℝ R h v)‖ := hm
      _ ≤ (1 + δ) * ((1 + omega) * ‖fderiv ℝ R h v‖) :=
        mul_le_mul_of_nonneg_left hcoord (by positivity)
      _ ≤ (1 + δ) * ((1 + omega) * (Real.sqrt (1 + ε ^ 2) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgraph (by positivity)) (by positivity)
      _ = Lip * ‖v‖ := by dsimp only [Lip]; ring
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hspeed : ∀ h ∈ U, ∀ v : Horz,
      ‖mfderivWithin 𝓘(ℝ, Horz) I F U h v‖ₑ ≤ ENNReal.ofReal (Lip * ‖v‖) := by
    intro h hhU v
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hhU),
      ← ofReal_norm, norm_eq_sqrt_real_inner]
    exact ENNReal.ofReal_le_ofReal (hphysical h hhU v)
  refine ⟨hF, hout, ?_⟩
  intro h hhU k hkU
  exact DifferentialGeometry.riemannianEDist_le_of_mfderivWithin_le
    hF (Subset.refl U) hspeed (hconv.segment_subset hhU hkU)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
